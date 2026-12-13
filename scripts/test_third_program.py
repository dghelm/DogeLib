"""Self-test of the third-program mode of the comparison drivers (scripts/third_program.py).

Usage: python3 -I scripts/test_third_program.py [--jobs N] [<dogelib-oracle>]

Without the oracle, the test checks the helper alone: the operation list against docs/oracle.md,
the arguments, the projection of optional metadata, the accounting of unsupported results and of
declined requests of any operation, the process faults of a third program, the exit status and the
atomic summary.

With the oracle, it also runs scripts/compare_core.py --quick with a stand-in harness and a
stand-in third program. Both are the wrapper of scripts/test_compare_core.py: the stand-in third
program answers the Core projection of the oracle's responses under the format
dogelib-oracle/1-third-stub, and fails on any request of an operation that it does not declare.
This tests the comparator, not an independent implementation. Each case changes one response or
the behaviour of the third program, and the comparison must give the expected result. Some cases
decline requests of operations that are not Script operations: the run is partial, and a declined
request of another form fails. The
adapter-limit and issuance paths, which --quick does not reach, run in this process on the same
programs. One case runs the full stream with one request dropped: the request count of the
references must fail with a third program that declares one operation.
"""

import concurrent.futures
import contextlib
import io
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import children  # noqa: E402
import third_program as tp  # noqa: E402

COMPARE = ROOT / "scripts" / "compare_core.py"
WRAPPER = ROOT / "scripts" / "test_compare_core.py"
LABEL = "dogelib-oracle/1-third-stub"
# The operations that the stand-in third program declares in most cases.
DECLARED = ["block.check", "block.header_sequence", "block.subsidy", "block.validate", "compactsize.read",
            "merkle.partial_tree_extract", "script.eval", "script.verify_legacy", "sighash.legacy"]

FAILURES = []


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)
        print(f"FAIL {message}", file=sys.__stdout__, flush=True)


# ---------------------------------------------------------------------------
# The helper alone


def documented_operations() -> set[str]:
    text = (ROOT / "docs/oracle.md").read_text()
    table = text[text.index("## Operations"):]
    table = table[:table.index("\n\n", table.index("| `op` |"))]
    return {line.split("`")[1] for line in table.splitlines() if line.startswith("| `") and "`op`" not in line}


def program(directory: pathlib.Path, name: str, body: str) -> str:
    """A small executable Python program."""
    path = directory / name
    path.write_text(f"#!{sys.executable}\nimport json, os, subprocess, sys, time\n{body}\n")
    path.chmod(0o755)
    return str(path)


# A third program that answers each request with `ok: {}` or a fault that its first argument names.
STUB = r'''
mode = os.environ.get("STUB_MODE", "")
if "--version" in sys.argv:
    print(json.dumps({"format": "other" if mode == "identity" else "label/1"}))
    sys.exit(0)
lines = [json.loads(line) for line in sys.stdin if line.strip()]
if [r["op"] for r in lines] == ["oracle.version"]:
    mode = ""
if mode == "hang":
    child = subprocess.Popen(["sleep", "1000"])
    open(os.environ["STUB_PIDFILE"], "w").write(str(child.pid))
    time.sleep(1000)
if mode == "exit":
    sys.exit(4)
out = []
for request in lines:
    if request["op"] == "oracle.version":
        out.append(json.dumps({"id": request["id"], "ok": {"format": "label/1"}}))
    else:
        out.append(json.dumps({"id": request["id"], "ok": {}}))
if mode == "id":
    out[-1] = json.dumps({"id": "wrong", "ok": {}})
if mode == "count":
    out = out[:-1]
if mode == "json":
    out[-1] = "{"
print("\n".join(out))
'''


def gone(pid: int) -> bool:
    """Whether the process has ended within two seconds. A zombie that waits for its reaper has ended."""
    deadline = time.monotonic() + 2
    while True:
        try:
            state = pathlib.Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
        except (FileNotFoundError, ProcessLookupError):
            return True
        if state == "Z":
            return True
        if time.monotonic() > deadline:
            os.kill(pid, signal.SIGKILL)
            return False
        time.sleep(0.1)


def helper_tests(tmp: pathlib.Path) -> None:
    check(tp.OPERATIONS == documented_operations(),
          f"OPERATIONS differs from docs/oracle.md: {sorted(tp.OPERATIONS ^ documented_operations())}")

    # Arguments: each invalid invocation ends with status 2 before any program runs.
    stub = program(tmp, "stub", STUB)
    plain = tmp / "not-executable"
    plain.write_text("")
    summary = str(tmp / "summary.json")
    base = ["--third", stub, "--third-format", "label/1", "--third-ops", "compactsize.read", "--third-summary", summary]
    invalid = {
        "partial": base[:6],
        "empty name": base[:5] + ["compactsize.read,", *base[6:]],
        "repeated name": base[:5] + ["compactsize.read,compactsize.read", *base[6:]],
        "unknown name": base[:5] + ["compactsize.peek", *base[6:]],
        "empty list": base[:5] + ["", *base[6:]],
        "not executable": ["--third", str(plain), *base[2:]],
        "empty format": base[:3] + ["", *base[4:]],
        "missing directory": base[:7] + [str(tmp / "absent" / "summary.json")],
        "legacy flag": base + ["--rust-compactsize", stub],
    }
    for label, arguments in invalid.items():
        result = subprocess.run([sys.executable, "-I", str(COMPARE), *arguments, "oracle", "harness"],
                                capture_output=True, text=True, timeout=60)
        check(result.returncode == 2, f"arguments {label}: exit {result.returncode}, expected 2: {result.stderr[-300:]}")
    check(not pathlib.Path(summary).exists(), "an invalid invocation wrote a summary")

    # Projection: omission passes, a supplied field gets its check, a malformed one fails.
    def proj(req, ok):
        return tp.project(req, {"id": 1, "ok": ok})

    check(proj({"op": "block.check"}, {"valid": True})[1] is None, "omitted diagnostic must pass")
    check(proj({"op": "block.check"}, {"valid": True, "diagnostic": None})[0]["ok"] == {"valid": True},
          "a null diagnostic of an accepted check must be removed")
    check(proj({"op": "block.check"}, {"valid": True, "diagnostic": "x"})[1] is not None,
          "a diagnostic string on an accepted check must fail")
    check(proj({"op": "block.check"}, {"valid": False, "diagnostic": None})[1] is not None,
          "a null diagnostic on a rejected check must fail")
    check(proj({"op": "auxpow.check"}, {"valid": True, "diagnostic": 5})[1] is not None,
          "a diagnostic that is not a string or null must fail")
    check(proj({"op": "merkle.partial_tree_extract"}, {"extracted": True, "diagnostic": "x"})[1] is not None,
          "a diagnostic of a successful extraction must fail")
    check(proj({"op": "merkle.partial_tree_extract"}, {"extracted": False, "diagnostic": "bad"})[1] is None,
          "a diagnostic of a failed extraction must pass")
    check(proj({"op": "compactsize.read"}, {"value": "1", "diagnostic": None})[0]["ok"].get("diagnostic", 0) is None,
          "a diagnostic of an operation without one must stay, so that the comparison fails")
    validate = {"op": "block.validate"}
    projected, fault, notes = proj(validate, {"blocks": [{"valid": False, "diagnostic": "lean"}, {"valid": True}]})
    check(fault is None and all("diagnostic" not in r for r in projected["ok"]["blocks"]) and notes["diagnostics"] == 1,
          "a nested diagnostic must be checked and removed")
    check(proj(validate, {"blocks": [{"valid": False, "diagnostic": None}]})[1] is not None,
          "a null nested diagnostic of a rejected block must fail")
    subsidy = {"op": "block.subsidy", "cases": [{"height": 1, "prev_hash_hex": "00" * 32},
                                                {"height": 145000, "prev_hash_hex": "00" * 32}]}
    check(proj(subsidy, {"subsidies": ["1", "2"]})[1] is None, "omitted subsidy metadata must pass")
    check(proj(subsidy, {"subsidies": ["1", "2"], "redraws": [0, None], "boost_version": "1.70.0"})[0]["ok"]
          == {"subsidies": ["1", "2"]}, "valid subsidy metadata must be removed")
    for bad in ([0], [None, None], [-1, None], [0, 0], [True, None]):
        check(proj(subsidy, {"subsidies": ["1", "2"], "redraws": bad})[1] is not None, f"redraws {bad} must fail")
    check(proj(subsidy, {"subsidies": ["1", "2"], "boost_version": 1})[1] is not None, "a Boost label must be a string")
    preimage = "01" * 20
    digest = tp.sha256d(bytes.fromhex(preimage)).hex()
    sighash = {"op": "sighash.legacy"}
    check(proj(sighash, {"plan": "hash_bytes", "digest_hex": digest})[1] is None, "an omitted preimage must pass")
    check(proj(sighash, {"plan": "hash_bytes", "digest_hex": digest, "preimage_hex": preimage})[1] is None,
          "a preimage that hashes to the digest must pass")
    check(proj(sighash, {"plan": "hash_bytes", "digest_hex": digest, "preimage_hex": "02" * 20})[1] is not None,
          "a preimage that does not hash to the digest must fail")
    check(proj(sighash, {"plan": "hash_bytes", "digest_hex": digest, "preimage_hex": "zz"})[1] is not None,
          "a malformed preimage must fail")
    check(proj(sighash, {"plan": "fixed_digest", "digest_hex": digest, "preimage_hex": preimage})[1] is not None,
          "a preimage of plan fixed_digest must fail")

    # Unsupported accounting on made responses.
    import compare_core
    from oracle_script import refused_set
    eval_req = {"op": "script.eval", "bytes_hex": "ac", "flags": 0, "stack_hex": []}
    lean_unsupported = {"id": 1, "ok": {"result": "unsupported", "reason": "signature_opcode", "opcode": 172}}
    accepted = {"id": 1, "ok": {"result": "accepted", "script_error": "OK", "stack_hex": []}}
    rejected = {"id": 1, "ok": {"result": "rejected", "script_error": "EVAL_FALSE"}}
    j = tp.judge(eval_req, accepted, accepted, lean_unsupported, compare_core.compare)
    check(j.outcome == "unsupported_capability" and not j.pairs and j.failure is None,
          "a validated third unsupported result must count as unsupported_capability with no pair")
    j = tp.judge(eval_req, accepted, accepted, {"id": 1, "ok": {"result": "unsupported", "reason": "nonsense"}},
                 compare_core.compare)
    check(j.failure is not None, "a malformed third unsupported result must fail")
    j = tp.judge(eval_req, lean_unsupported, accepted, accepted, compare_core.compare)
    check(j.outcome == "compared" and j.pairs == {"core_third": True} and j.notes.get("lean_no_verdict") == 1,
          "a Lean-only unsupported result must compare Core and the third program alone")
    j = tp.judge(eval_req, lean_unsupported, accepted, rejected, compare_core.compare)
    check(j.pairs == {"core_third": False} and j.failure is not None, "a third verdict unlike Core's must fail")
    # A Script unsupported answer in the generic form, without the reasons of the Script adapter, fails.
    d = tp.judge(eval_req, accepted, accepted, {"id": 1, "ok": {"result": "unsupported"}}, compare_core.compare)
    check(d.failure is not None and d.failure[0] == "SCRIPT_RESULT",
          "a Script unsupported result without a reason of the Script adapter must fail")
    # Any other declared operation: a third program may decline one request.
    read_req = {"op": "compactsize.read", "bytes_hex": "fd"}
    read_ok = {"id": 1, "ok": {"value": "1", "consumed": 1, "rest_hex": ""}}
    for answer in ({"result": "unsupported"}, {"result": "unsupported", "reason": "outside its input domain"}):
        d = tp.judge(read_req, read_ok, read_ok, {"id": 1, "ok": answer}, compare_core.compare)
        check(d.outcome == "unsupported_capability" and not d.pairs and d.failure is None,
              f"a declined request {answer} must count as unsupported_capability with no pair")
    check_req = {"op": "block.check", "block_hex": "00"}
    check_ok = {"id": 1, "ok": {"valid": True, "diagnostic": None}}
    for answer, what in (({"id": 1, "ok": {"result": "unsupported", "reason": 5}}, "a reason that is not a string"),
                         ({"id": 1, "ok": {"result": "unsupported", "consumed": 1}}, "another field in ok"),
                         ({"id": 1, "ok": {"result": "unsupported", "diagnostic": None}}, "a diagnostic"),
                         ({"id": 1, "ok": {"result": "unsupported"}, "note": "x"}, "another field beside ok")):
        d = tp.judge(check_req, check_ok, check_ok, answer, compare_core.compare)
        check(d.outcome == "compared" and d.failure is not None and d.failure[0] == "UNSUPPORTED"
              and d.pairs == {"lean_third": False, "core_third": False},
              f"a declined request with {what} must fail")
    check(tp.declined(read_req, read_ok) == (False, None), "a verdict is not a declined request")
    check(compare_core.reference_excluded(refused_set()[0]), "a harness refusal must be reference_excluded")
    coverage = tp.Coverage(["script.eval", "hash.sha1"])
    coverage.count("script.eval", "stream", "unsupported_capability")
    coverage.count("script.eval", "stream", "compared", j.pairs, True)
    coverage.count("script.eval", "stream", "reference_excluded")
    coverage.count("tx.check", "stream", "unsupported_operation", number=3)
    coverage.baseline("script.eval", "stream", True)
    rows = coverage.operations()
    row = rows["script.eval"]
    check(row["available"] == 3 and row["available"] == sum(row[k] for k in tp.OUTCOMES) and row["failed"] == 1
          and row["pairs"]["core_third"] == {"compared": 1, "passed": 0, "failed": 1}
          and row["pairs"]["lean_third"]["compared"] == 0 and row["pairs"]["lean_core"]["compared"] == 1,
          f"partition and pairs of script.eval: {row}")
    check(rows["hash.sha1"]["available"] == 0 and rows["hash.sha1"]["declared"] and rows["tx.check"]["unsupported_operation"] == 3,
          "a declared operation absent from the workload must have a zero row")

    # A shared wrong value of the references and the third program fails the independent expectation.
    from oracle_subsidy import subsidy_sets, EXPECTATIONS, key
    schedule = subsidy_sets()[1][1][1]
    expected = EXPECTATIONS[key(schedule)]
    from oracle_subsidy import in_range
    wrong = list(expected)
    # One coin more or less in a case of the random era, which stays in Core's range.
    index = next(i for i, c in enumerate(schedule["cases"]) if c["height"] < 145000 and c["height"] > 0)
    height = schedule["cases"][index]["height"]
    wrong[index] = next(str(int(expected[index]) + d) for d in (100000000, -100000000)
                        if in_range(height, str(int(expected[index]) + d)))
    lean = {"id": 1, "ok": {"subsidies": wrong, "redraws": [None if c["height"] >= 145000 else 0 for c in schedule["cases"]]}}
    core = {"id": 1, "ok": {"subsidies": wrong, "boost_version": "1.70.0"}}
    third = {"id": 1, "ok": {"subsidies": wrong}}
    check(wrong != expected and compare_core.compare(schedule, lean, core) is not None,
          "the references must fail the subsidy expectation")
    j = tp.judge(schedule, lean, core, third, compare_core.compare)
    check(j.failure is not None and "independent expectation" in j.failure[1],
          f"a third subsidy equal to both wrong references must fail the expectation: {j.failure}")

    # Process faults of the third program: each fails with its code, and no child remains.
    # The failure lines that the helper prints for these planted faults go to a buffer.
    # The runs of a third program start through children.py, so they run inside its guard.
    with contextlib.redirect_stdout(io.StringIO()), children.guard():
        planted_faults(tmp, stub)
        relative_path(tmp, stub)
        composition_without_lean(tmp)
    print("ok   helper: operations, arguments, projection, accounting, process faults, exit status and summary")


def relative_path(tmp: pathlib.Path, stub: str) -> None:
    """`--third ./peer` names the file in the working directory, not a program in PATH."""
    import argparse
    directory = tmp / "relative"
    directory.mkdir()
    (directory / "peer").write_text(pathlib.Path(stub).read_text())
    (directory / "peer").chmod(0o755)
    parser = argparse.ArgumentParser()
    tp.add_arguments(parser)
    before = os.getcwd()
    os.chdir(directory)
    try:
        args = parser.parse_args(["--third", "./peer", "--third-format", "label/1", "--third-ops", "compactsize.read",
                                  "--third-summary", "summary.json"])
        third = tp.from_arguments(parser, args, "test")
        os.environ.pop("STUB_MODE", None)
        ready = third.handshake(30)
    finally:
        os.chdir(before)
    check(third.program == str(directory / "peer") and ready,
          f"--third ./peer: program {third.program}, handshake {ready}, {third.failures}")


# A third program that answers script.eval from a table of the file in COMPOSE_TABLE, by bytes_hex.
COMPOSE = r'''
if "--version" in sys.argv:
    print(json.dumps({"format": "label/1"}))
    sys.exit(0)
table = json.load(open(os.environ["COMPOSE_TABLE"]))
with open(os.environ["COMPOSE_TABLE"] + ".log", "a") as log:
    for line in sys.stdin:
        request = json.loads(line)
        log.write(line)
        answer = {"format": "label/1"} if request["op"] == "oracle.version" else table[request["bytes_hex"]]
        print(json.dumps({"id": request["id"], "ok": answer}))
'''


def composition_without_lean(tmp: pathlib.Path) -> None:
    """The second composition call when Lean's first call is unsupported: Core and the third program
    are compared, and only the pair core_third counts."""
    import compare_core
    from oracle_script import evaluation
    peer = program(tmp, "compose", COMPOSE)
    record = {"source_index": 0, "scriptSig_hex": "ac", "scriptPubKey_hex": "51", "effective_flags_mask": 0}
    first = [{**evaluation(bytes.fromhex("ac")), "id": "composition-0"}]
    lean = {"id": "composition-0", "ok": {"result": "unsupported", "reason": "signature_opcode", "opcode": 172}}
    accepted = {"result": "accepted", "script_error": "OK", "stack_hex": ["01"]}
    core_first = {"id": "composition-0", "ok": accepted}
    core_final = {"id": "composition-0", "ok": {"result": "accepted", "script_error": "OK", "stack_hex": ["01", "01"]}}
    sides = [([lean], {}), ([core_first], {"composition-0": core_final})]
    for label, second, failing in (("agreeing", core_final["ok"], False),
                                   ("disagreeing", {"result": "rejected", "script_error": "EVAL_FALSE"}, True)):
        table = tmp / f"compose-{label}.json"
        table.write_text(json.dumps({"ac": accepted, "51": second}))
        os.environ["COMPOSE_TABLE"] = str(table)
        third = tp.Third(peer, "label/1", ["script.eval"], None, "test")
        third.handshake(30)
        compare_core.compose_third(third, [record], first, sides, [True], 30)
        row = third.coverage.operations()["script.eval"]["phases"]["composition"]
        calls = [json.loads(line)["bytes_hex"] for line in pathlib.Path(str(table) + ".log").read_text().splitlines()
                 if json.loads(line)["op"] == "script.eval"]
        check(calls == ["ac", "51"] and row["compared"] == 1 and row["failed"] == int(failing)
              and row["pairs"]["lean_third"]["compared"] == 0
              and row["pairs"]["core_third"] == {"compared": 1, "passed": int(not failing), "failed": int(failing)},
              f"composition without a Lean verdict, {label}: calls {calls}, {row}")
    os.environ.pop("COMPOSE_TABLE")


def planted_faults(tmp: pathlib.Path, stub: str) -> None:
    for mode, code in (("identity", "VERSION"), ("id", "ID"), ("count", "COUNT"), ("json", "MALFORMED"),
                       ("exit", "EXIT"), ("hang", "TIMEOUT")):
        os.environ["STUB_MODE"] = mode
        os.environ["STUB_PIDFILE"] = str(tmp / f"{mode}.pid")
        third = tp.Third(stub, "label/1", ["compactsize.read"], None, "test")
        ready = third.handshake(30)
        if mode == "identity":
            check(not ready and third.failures[0]["code"] == code, f"fault {mode}: {third.failures}")
            continue
        check(ready, f"fault {mode}: the handshake must pass: {third.failures}")
        started = time.monotonic()
        answers = third.run([{"id": i, "op": "compactsize.read", "bytes_hex": "00"} for i in range(3)],
                            2 if mode == "hang" else 30, "stream")
        check(answers is None and third.failures and third.failures[0]["code"] == code,
              f"fault {mode}: expected {code}, got {third.failures}")
        if mode == "hang":
            check(time.monotonic() - started < 30, "the timeout of a hanging third program must hold")
            check(gone(int((tmp / "hang.pid").read_text())), "the child of a timed-out third program still runs")
    os.environ.pop("STUB_MODE")

    # No comparable result: status 1 and THIRD_EMPTY, with the summary written.
    third = tp.Third(stub, "label/1", ["hash.sha1"], tmp / "empty.json", "test")
    third.coverage.count("compactsize.read", "stream", "unsupported_operation", number=5)
    status = tp.guarded(third, lambda: 0)
    document = json.loads((tmp / "empty.json").read_text())
    check(status == 1 and document["failures"][0]["code"] == "THIRD_EMPTY" and document["status"] == "failed",
          f"empty coverage: status {status}, summary {document['failures']}")

    # A run that ends early still writes its summary, with the status failed.
    third = tp.Third(stub, "label/1", ["hash.sha1"], tmp / "interrupted.json", "test")

    def interrupted():
        third.coverage.count("hash.sha1", "stream", "compared", {"lean_third": True, "core_third": True})
        raise KeyboardInterrupt("SIGTERM")

    status = tp.guarded(third, interrupted)
    document = json.loads((tmp / "interrupted.json").read_text())
    check(status == 1 and document["status"] == "failed" and document["failures"][-1]["code"] == "INTERRUPTED"
          and document["operations"]["hash.sha1"]["compared"] == 1,
          f"interrupted run: status {status}, summary {document.get('status')}")
    check(not list(tmp.glob(".third-summary-*")), "a temporary summary file remains")


# ---------------------------------------------------------------------------
# The driver with a stand-in third program


def wrapper(tmp: pathlib.Path, mode: str, role: str, oracle: str) -> str:
    path = tmp / f"{role}-{mode}"
    path.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I "{WRAPPER}" --wrap {mode} {role} "{oracle}" "$@"\n')
    path.chmod(0o755)
    return str(path)


def fail_lines(result) -> list[str]:
    return [line for line in result.stdout.splitlines() if line.startswith("FAIL ")]


def driver_cases(tmp: pathlib.Path, oracle: str) -> list:
    core = wrapper(tmp, "none", "core", oracle)
    cases = []

    def run(name: str, mode: str, ops: list[str], extra: list[str] | None = None, env: dict | None = None,
            timeout: str = "120", driver=COMPARE):
        third = wrapper(tmp, mode, "third", oracle)
        summary = tmp / f"{name}.json"
        environment = {**os.environ, "THIRD_STUB_OPS": ",".join(ops), **(env or {})}
        result = subprocess.run([sys.executable, "-I", str(driver), *(extra if extra is not None else ["--quick"]),
                                 "--timeout", timeout, "--third", third, "--third-format", LABEL,
                                 "--third-ops", ",".join(ops), "--third-summary", str(summary), oracle, core],
                                capture_output=True, text=True, env=environment, timeout=1800)
        document = json.loads(summary.read_text()) if summary.exists() else None
        return result, document

    def case(function):
        cases.append(function)
        return function

    def tail(result):
        return f"exit {result.returncode}\n{result.stdout[-1500:]}{result.stderr[-800:]}"

    @case
    def subset():
        third_log, core_log = tmp / "subset-third.jsonl", tmp / "subset-core.jsonl"
        result, doc = run("subset", "none", DECLARED, env={"THIRD_STUB_LOG": str(third_log), "CORE_STUB_LOG": str(core_log)})
        if result.returncode != 0 or doc is None:
            return f"subset: {tail(result)}"
        problems = []
        if doc["format"] != tp.SUMMARY_FORMAT or doc["status"] != "partial" or doc["third"]["operations"] != DECLARED:
            problems.append(f"summary header {doc['format']} {doc['status']} {doc['third']}")
        received = [json.loads(line) for line in third_log.read_text().splitlines()]
        sent = [r for r in received if r["op"] != "oracle.version"]
        if any(r["op"] not in DECLARED for r in sent):
            problems.append("the stand-in received an undeclared operation")
        counted = 0
        for op, row in doc["operations"].items():
            if row["available"] != sum(row[k] for k in tp.OUTCOMES) or row["compared"] != row["passed"] + row["failed"]:
                problems.append(f"{op}: the partition does not add up")
            if op in DECLARED:
                if row["unsupported_operation"] or row["not_run"] or row["failed"] or not row["compared"]:
                    problems.append(f"{op}: declared operation with {row}")
                counted += sum(p["compared"] + p["unsupported_capability"] for p in row["phases"].values())
            elif row["unsupported_operation"] != row["available"] or row["compared"]:
                problems.append(f"{op}: undeclared operation with compared results")
        # Each composition record is one count, from one or two calls of the third program.
        composition = doc["operations"]["script.eval"]["phases"]["composition"]["compared"]
        if not counted - composition <= len(sent) <= counted + composition:
            problems.append(f"{len(sent)} requests reached the stand-in, {counted} counted")
        legacy = doc["operations"]["script.verify_legacy"]["phases"]["stream"]
        evaluation = doc["operations"]["script.eval"]["phases"]["stream"]
        if legacy["reference_excluded"] == 0 or evaluation["unsupported_capability"] == 0:
            problems.append("harness refusals and validated unsupported results must have their own counts")
        validate = doc["operations"]["block.validate"]["phases"]["stream"]["work"]
        if validate["blocks_excluded"] == 0 or validate["blocks_sent"] + validate["blocks_excluded"] != validate["blocks_requested"]:
            problems.append(f"block.validate work: {validate}")
        # The third program gets the same shortened block.validate requests as Core.
        by_id = {}
        for line in core_log.read_text().splitlines():
            r = json.loads(line)
            if r["op"] == "block.validate":
                by_id[r["id"]] = r
        third_validate = [r for r in sent if r["op"] == "block.validate"]
        if not third_validate or any(not tp.json_equal(by_id.get(r["id"]), r) for r in third_validate):
            problems.append("the third program and Core got different block.validate requests")
        if "third program coverage by operation and phase:" not in result.stdout:
            problems.append("no coverage table")
        return "subset: " + "; ".join(problems) if problems else None

    def expect(name, mode, code, pair=None, ops=DECLARED, context=None, env=None):
        def function():
            # The driver's limit applies to the references too, so the hang case needs a limit that a
            # slow runner meets on the reference runs of the quick stream. The stand-in hangs for 1000 s.
            result, doc = run(name, mode, ops, env=env, timeout="60" if mode == "hang" else "120")
            lines = fail_lines(result)
            hits = [line for line in lines if line.startswith(f"FAIL {code} ") and (pair is None or f"] {pair}" in line)
                    and (context is None or context in line)]
            if result.returncode != 1 or not hits or doc is None or doc["status"] != "failed" or not doc["failures"]:
                return f"{name}: expected exit 1 with FAIL {code} {pair or ''} {context or ''}: {tail(result)}"
            if doc["baseline_failed"]:
                return f"{name}: a fault of the third program failed the references"
            if mode == "hang":
                pid = int((tmp / "hang.pid").read_text())
                time.sleep(0.2)
                if not gone(pid):
                    return f"{name}: the child of the third program still runs"
            return None
        cases.append(function)

    # Optional metadata: supplied valid metadata passes, malformed metadata fails.
    for mode in ("third_metadata", "third_boost"):
        def metadata(mode=mode):
            result, doc = run(mode, mode, DECLARED)
            if result.returncode != 0 or doc is None:
                return f"{mode}: {tail(result)}"
            meta = doc["operations"]
            if mode == "third_metadata" and not (meta["sighash.legacy"].get("metadata", {}).get("preimages")
                                                 and meta["block.check"].get("metadata", {}).get("diagnostics")
                                                 and meta["block.subsidy"].get("metadata", {}).get("redraw_cases")):
                return f"{mode}: supplied metadata not recorded"
            if mode == "third_boost" and meta["block.subsidy"].get("metadata", {}).get("boost_versions") != ["1.70.0"]:
                return f"{mode}: the Boost label not recorded"
            return None
        cases.append(metadata)
    for mode in ("third_bad_diagnostic", "third_bad_extract_diagnostic", "third_bad_preimage",
                 "third_bad_redraws", "third_bad_boost"):
        expect(mode, mode, "THIRD_PROJECTION")

    # A wrong third program: one compared field in each kind of response.
    for name, code in (("consumed", "MISMATCH"), ("rest_hex", "MISMATCH"), ("digest_hex", "PREIMAGE"),
                       ("plan", "MISMATCH"), ("third_extra_field", "MISMATCH"), ("subsidy_value", "SUBSIDY"),
                       ("check_block_reason", "BLOCK_CHECK"), ("check_block_hash", "BLOCK_CHECK"),
                       ("validate_set_value", "BLOCK_VALIDATE"), ("validate_reason", "BLOCK_VALIDATE"),
                       ("validate_changes_digest", "BLOCK_VALIDATE"), ("validate_out_of_domain", "BLOCK_VALIDATE"),
                       ("validate_records", "BLOCK_VALIDATE"), ("validate_error", "BLOCK_VALIDATE"),
                       ("sequence_dos", "HEADER_SEQUENCE"), ("merkle_partial_tree_extract_matches", "MISMATCH"),
                       ("script_eval_class", "MISMATCH"), ("legacy_rejection", "MISMATCH"),
                       ("request_error", "REQUEST_ERROR")):
        expect(name, name, code, "lean_third" if code != "REQUEST_ERROR" else None)
    # The composition path: a wrong second call.
    expect("composition", "composition_stack", "MISMATCH", "lean_third", context="Script corpus composition")
    # Process faults of the third program.
    for name, code in (("version", "VERSION"), ("id", "ID"), ("drop", "COUNT"), ("malformed", "MALFORMED"),
                       ("exit", "EXIT"), ("hang", "TIMEOUT")):
        expect(f"process {name}", name, code, env={"COMPARE_SELFTEST_PIDFILE": str(tmp / "hang.pid")})

    @case
    def lean_only_unsupported():
        # The stand-in gives Core's verdict where Lean is unsupported, as a program with that capability would.
        result, doc = run("lean_only", "third_core_unsupported", DECLARED)
        if result.returncode != 0 or doc is None:
            return f"lean only unsupported: {tail(result)}"
        row = doc["operations"]["script.eval"]["phases"]["stream"]
        meta = doc["operations"]["script.eval"].get("metadata", {})
        if (row["unsupported_capability"] != 0 or not meta.get("lean_no_verdict") or
                row["pairs"]["core_third"]["compared"] - row["pairs"]["lean_third"]["compared"] != meta["lean_no_verdict"]):
            return f"lean only unsupported: {row}, {meta}"
        return None

    @case
    def declines():
        # A third program narrower than the references declines every second request of three
        # operations that are not Script operations.
        result, doc = run("declines", "third_declines", DECLARED)
        if result.returncode != 0 or doc is None or doc["status"] != "partial" or doc["baseline_failed"] or doc["failures"]:
            return f"declines: {tail(result)}"
        for op in ("block.check", "block.subsidy", "compactsize.read"):
            row = doc["operations"][op]["phases"]["stream"]
            if (not row["unsupported_capability"] or not row["compared"] or row["failed"]
                    or row["pairs"]["lean_third"]["compared"] != row["compared"]
                    or row["pairs"]["core_third"]["compared"] != row["compared"]):
                return f"declines: {op} {row}"
        return None

    expect("declines_bad_reason", "third_declines_bad_reason", "UNSUPPORTED")
    expect("declines_extra", "third_declines_extra", "UNSUPPORTED")

    @case
    def declines_all():
        # Every request declined: no compared result, so the run fails.
        result, doc = run("declines_all", "third_declines_all", ["compactsize.read"])
        row = doc["operations"]["compactsize.read"] if doc else {}
        if (result.returncode != 1 or "FAIL THIRD_EMPTY" not in result.stdout or doc["status"] != "failed"
                or row.get("compared") or not row.get("unsupported_capability") or doc["baseline_failed"]):
            return f"declines all: {tail(result)} {row}"
        return None

    @case
    def all_unsupported():
        # Only operations that the workload holds no comparable request of: no third pass.
        result, doc = run("all_unsupported", "none", ["block.version_bits_state"])
        if result.returncode != 1 or "FAIL THIRD_EMPTY" not in result.stdout or doc["status"] != "failed":
            return f"all unsupported: {tail(result)}"
        return None

    @case
    def composition_unavailable():
        result, doc = run("composition_unavailable", "none", ["compactsize.read"])
        properties = [p for p in doc["properties"] if p["name"] == "Script corpus composition"] if doc else []
        if result.returncode != 0 or not properties or properties[0]["state"] != "unavailable" or doc["status"] != "partial":
            return f"composition unavailable: {tail(result)} {properties}"
        return None

    @case
    def count_gap():
        # The full stream with one request dropped: the reference count fails although the third
        # program declares only compactsize.read.
        result, doc = run("count_gap", "none", ["compactsize.read"], extra=["--compare-count-gap"], timeout="900",
                          driver=WRAPPER)
        if (result.returncode != 1 or "FAIL REQUEST_COUNT compactsize.encode: 25 requests, expected 26" not in result.stdout
                or doc is None or doc["baseline_failed"] != 1 or doc["status"] != "failed"):
            return f"count gap: {tail(result)}"
        return None

    @case
    def relative_third():
        # --third ./third-none from the directory of the wrapper: the file there, not a program in PATH.
        wrapper(tmp, "none", "third", oracle)
        summary = tmp / "relative.json"
        result = subprocess.run([sys.executable, "-I", str(COMPARE), "--quick", "--third", "./third-none",
                                 "--third-format", LABEL, "--third-ops", "compactsize.read", "--third-summary", str(summary),
                                 oracle, core], capture_output=True, text=True, cwd=tmp, timeout=600,
                                env={**os.environ, "THIRD_STUB_OPS": "compactsize.read"})
        doc = json.loads(summary.read_text()) if summary.exists() else None
        if (result.returncode != 0 or doc is None or doc["third"]["program"] != str(tmp / "third-none")
                or doc["operations"]["compactsize.read"]["compared"] != 404):
            return f"relative third: {tail(result)}"
        return None

    def interrupt(label, role):
        # SIGTERM while a program waits: the third program in its handshake, or the harness in its version call.
        third = wrapper(tmp, "hang" if role == "third" else "none", "third", oracle)
        harness = wrapper(tmp, "hang", "core", oracle) if role == "core" else core
        summary = tmp / f"sigterm-{label}.json"
        pidfile = tmp / f"sigterm-{label}.pid"
        env = {**os.environ, "THIRD_STUB_OPS": "compactsize.read", "COMPARE_SELFTEST_PIDFILE": str(pidfile)}
        proc = subprocess.Popen([sys.executable, "-I", str(COMPARE), "--quick", "--timeout", "300", "--third", third,
                                 "--third-format", LABEL, "--third-ops", "compactsize.read", "--third-summary", str(summary),
                                 oracle, harness], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
        deadline = time.monotonic() + 120
        while not pidfile.exists() and time.monotonic() < deadline:
            time.sleep(0.2)
        time.sleep(0.3)
        proc.send_signal(signal.SIGTERM)
        out, _ = proc.communicate(timeout=60)
        doc = json.loads(summary.read_text()) if summary.exists() else None
        if proc.returncode != 1 or doc is None or doc["status"] != "failed" or doc["failures"][-1]["code"] != "INTERRUPTED":
            return f"interrupted {label}: exit {proc.returncode}, {out[-800:]}"
        time.sleep(0.2)
        if not gone(int(pidfile.read_text())):
            return f"interrupted {label}: the child of the {role} program still runs"
        return None

    cases.append(lambda: interrupt("third", "third"))
    cases.append(lambda: interrupt("reference", "core"))
    return cases


def auxiliary_tests(tmp: pathlib.Path, oracle: str) -> None:
    """The adapter-limit and issuance paths, which --quick does not reach, in this process."""
    import compare_core
    core = wrapper(tmp, "none", "core", oracle)
    os.environ["THIRD_STUB_OPS"] = ",".join(DECLARED)

    def third(mode, ops=DECLARED):
        t = tp.Third(wrapper(tmp, mode, "third", oracle), LABEL, ops, None, "test")
        t.handshake(60)
        return t

    quiet = io.StringIO()
    for mode, failing in (("none", False), ("script_stack", True)):
        t = third(mode)
        with contextlib.redirect_stdout(quiet):
            baseline = compare_core.compare_adapter_limits(oracle, core, 300, t)
        row = t.coverage.operations()["script.eval"]["phases"]["adapter_limits"]
        check(not baseline and row["compared"] > 0 and (row["failed"] > 0) == failing and bool(t.failures) == failing,
              f"adapter limits {mode}: {row}, {t.failures[:1]}")
    # A declined adapter-limit request of script.read_op, an operation outside the Script rule.
    os.environ.update(THIRD_DECLINE_OPS="script.read_op", THIRD_STUB_OPS=",".join([*DECLARED, "script.read_op"]))
    try:
        t = third("third_declines_all", [*DECLARED, "script.read_op"])
        with contextlib.redirect_stdout(quiet):
            baseline = compare_core.compare_adapter_limits(oracle, core, 300, t)
    finally:
        del os.environ["THIRD_DECLINE_OPS"]
        os.environ["THIRD_STUB_OPS"] = ",".join(DECLARED)
    row = t.coverage.operations()["script.read_op"]["phases"]["adapter_limits"]
    check(not baseline and row["unsupported_capability"] == row["available"] > 0 and not row["compared"] and not t.failures,
          f"adapter limits: a declined request must count as unsupported_capability: {row}, {t.failures[:1]}")
    # An unsupported answer of a wrong form fails with the code that judge gives the operation.
    for op, code in (("script.eval", "SCRIPT_RESULT"), ("script.read_op", "UNSUPPORTED")):
        os.environ.update(THIRD_BAD_DECLINE_OP=op, THIRD_DECLINE_OPS=op, THIRD_STUB_OPS=",".join([*DECLARED, "script.read_op"]))
        try:
            t = third("third_declines_bad_reason", [*DECLARED, "script.read_op"])
            with contextlib.redirect_stdout(quiet):
                baseline = compare_core.compare_adapter_limits(oracle, core, 300, t)
        finally:
            del os.environ["THIRD_BAD_DECLINE_OP"], os.environ["THIRD_DECLINE_OPS"]
            os.environ["THIRD_STUB_OPS"] = ",".join(DECLARED)
        row = t.coverage.operations()[op]["phases"]["adapter_limits"]
        check(not baseline and row["failed"] == 1 and not row["unsupported_capability"]
              and [f["code"] for f in t.failures] == [code],
              f"adapter limits: a malformed unsupported answer of {op} must fail with {code}: {row}, {t.failures[:1]}")
    t = third("none", ["compactsize.read"])
    with contextlib.redirect_stdout(quiet):
        compare_core.compare_adapter_limits(oracle, core, 300, t)
    rows = t.coverage.operations()
    check(rows["script.eval"]["unsupported_operation"] > 0 and not rows["script.eval"]["compared"],
          "adapter limits of an undeclared operation must count as unsupported_operation")

    from oracle_block_validate import block_validate_sets
    requests = [{**r, "id": f"g{i}"} for i, r in enumerate(dict(block_validate_sets())["block.validate genesis chain"])]
    ours = tp.run_stream(oracle, requests, 300)
    for mode, ops, state in (("none", DECLARED, "passed"), ("third_subsidy", DECLARED, "failed"),
                             ("none", ["block.validate"], "unavailable"), ("none", ["block.subsidy"], "unavailable"),
                             ("third_declines_all", DECLARED, "unavailable")):
        t = third(mode, ops)
        for r, a in zip(requests, ours):
            if "block.validate" in ops:
                t.validated[r["id"]] = tp.project(r, a)[0]["ok"]
        with contextlib.redirect_stdout(quiet):
            baseline = compare_core.check_issuance(requests, ours, oracle, core, 300, t)
        states = {p["state"] for p in t.coverage.properties if p["name"] == "issuance bound"}
        row = t.coverage.operations()["block.subsidy"]["phases"]["issuance"]
        # The second request has the genesis block alone, whose bound holds with no subsidy request.
        check(not baseline and state in states and (state == "passed") == (states == {"passed"})
              and (row["failed"] > 0) == (mode == "third_subsidy")
              and (row["unsupported_capability"] > 0) == (mode == "third_declines_all"),
              f"issuance {mode} {ops}: {states} {row}")
    print("ok   adapter limits and issuance of a third program")


def main() -> int:
    arguments = sys.argv[1:]
    jobs = min(4, os.cpu_count() or 1)
    if len(arguments) >= 2 and arguments[0] == "--jobs" and arguments[1].isdecimal() and int(arguments[1]) > 0:
        jobs = int(arguments[1])
        arguments = arguments[2:]
    if len(arguments) > 1:
        print(__doc__, file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as directory:
        tmp = pathlib.Path(directory)
        helper_tests(tmp)
        if arguments:
            oracle = str(pathlib.Path(arguments[0]).resolve())
            with children.guard():
                auxiliary_tests(tmp, oracle)
            cases = driver_cases(tmp, oracle)
            started = time.monotonic()
            # The full-stream case runs first, beside the short cases.
            ordered = sorted(cases, key=lambda f: f.__name__ != "count_gap")
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
                for function, failure in zip(ordered, pool.map(lambda f: f(), ordered)):
                    check(failure is None, failure or "")
            print(f"ok   {len(cases)} driver cases, {time.monotonic() - started:.0f} s with {jobs} parallel cases"
                  if not FAILURES else f"{len(cases)} driver cases")
        else:
            print("driver cases not run: no oracle given")
    print(f"{len(FAILURES)} failures")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
