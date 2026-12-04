#!/usr/bin/env python3
"""Self-test of scripts/check_case_results.py and scripts/case_results.py on made groups.

Usage:
  python3 -I scripts/test_case_corpus.py

The test makes two small groups in the format `dogelib-block-cases/1`: a group of block cases and a
group of header cases. Their expected results are written by hand in this file, and no program
computes them. They are not cases of the corpus, and the bytes of their blocks are placeholders.

The checker runs as a separate program, as a user runs it. It must pass on the expected results
themselves, and on a copy with other key orders and white space. It must pass in both modes, and
name the mode in its output. Each planted fault of section 8.3 of design record 0013 must fail
with its status and its message:

- a case without a line, a line of no case, a case with two lines, and cases in another order,
- a case with another number of block objects than it has blocks,
- a wrong verdict, reject reason, digest or number of coins,
- a `group_sha256` that is not the SHA-256 of the group,
- a file that is not a results file.

A wrong reject reason, score or code must pass with `--verdict-only` and fail without it. A wrong
verdict or digest must fail in both modes. Results without `dos` and `reject_code` must pass, and
results with only one of them must fail. Expected results without them must fail with status 2.

Each malformed group must fail with status 2, also when both files carry its SHA-256: a value of
another type in the seed, the request, `replace`, `class` or `site`, a block or a header that is
not bytes in hexadecimal, an index entry with a failure flag and a nonempty `failed_blocks`. So
must a rejected header position that is not a position of the case's headers.

The runner `scripts/case_results.py` runs a made responder program on both groups. It must write
the expected results, and refuse a responder that leaves out a record, gives another `id`, gives
an `error`, exits with a nonzero status or runs past its timeout.

The runner's process cleanup must also hold when SIGTERM arrives right after the program starts,
before the wait: a trace sends the signal at the first line after `Popen` returns. The runner must
raise `Stopped`, and the program must be dead and reaped. The program itself must start with the
handled signals unblocked.
"""

import hashlib
import json
import os
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKER = ROOT / "scripts/check_case_results.py"
RUNNER = ROOT / "scripts/case_results.py"
FAILURES = []

H = [hashlib.sha256(bytes([i])).hexdigest() for i in range(16)]

BLOCK_GROUP = {
    "format": "dogelib-block-cases/1",
    "group": "made-test",
    "seed": {"source": "made-test", "height": 101, "hash_display": H[0]},
    "request": {"op": "block.validate", "mode": "allow_witness", "check_pow": False, "check_merkle_root": True,
                "adjusted_time": 4102444800, "chain": [{"height": 100, "time": 1, "bits": 1}],
                "bip34_ancestor_hex": None, "coins": []},
    "cases": [
        {"case": "control", "class": "Control", "site": None, "replace": {}, "blocks_hex": ["00"]},
        {"case": "cb-amount", "class": "Subsidy and coinbase amount", "site": "src/validation.cpp:2001",
         "replace": {}, "blocks_hex": ["01", "00"]},
        {"case": "missing-coin", "class": "Supplied state", "site": "src/validation.cpp:1946",
         "replace": {"coins": []}, "blocks_hex": ["00"]},
    ],
}
HEADER_GROUP = {
    "format": "dogelib-block-cases/1",
    "group": "headers-test",
    "seed": {"source": "headers-test", "height": None, "hash_display": None},
    "request": {"op": "block.header_sequence", "network": "mainnet", "mode": "base", "adjusted_time": 4102444800,
                "checkpoints_enabled": False, "index": [], "failed_blocks": []},
    "cases": [
        {"case": "control", "class": "Control", "site": None, "replace": {}, "headers": ["00"]},
        {"case": "time-too-new", "class": "Header fields", "site": "src/validation.cpp:3108",
         "replace": {"adjusted_time": 0}, "headers": ["00", "01"]},
    ],
}


def accepted(i: int) -> dict:
    return {"hash_display": H[i], "valid": True, "reject_reason": None, "changes_digest_hex": H[i + 8],
            "spent": 1, "created": 2, "dos": None, "reject_code": None}


def rejected(i: int, reason: str, dos: int = 100, code: int = 16) -> dict:
    return {"hash_display": H[i], "valid": False, "reject_reason": reason, "changes_digest_hex": None,
            "spent": None, "created": None, "dos": dos, "reject_code": code}


def block_cases() -> list[dict]:
    return [
        {"case": "control", "blocks": [accepted(1)], "end_set_digest_hex": H[3], "end_set_coins": 5},
        {"case": "cb-amount", "blocks": [rejected(2, "bad-cb-amount"), accepted(1)], "end_set_digest_hex": H[3],
         "end_set_coins": 5},
        {"case": "missing-coin", "blocks": [rejected(1, "bad-txns-inputs-missingorspent")],
         "end_set_digest_hex": H[4], "end_set_coins": 0},
    ]


def header_cases() -> list[dict]:
    return [
        {"case": "control", "valid": True, "failed_at": None, "reject_reason": None, "dos": None, "reject_code": None},
        {"case": "time-too-new", "valid": False, "failed_at": 1, "reject_reason": "time-too-new", "dos": 0,
         "reject_code": 16},
    ]


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)


def write_json(path: Path, value) -> Path:
    path.write_text(json.dumps(value))
    return path


def write_lines(path: Path, lines: list, **dumps) -> Path:
    path.write_text("".join((line if isinstance(line, str) else json.dumps(line, **dumps)) + "\n" for line in lines))
    return path


def head(group_path: Path, name: str) -> dict:
    return {"format": "dogelib-case-results/1", "group": name,
            "group_sha256": hashlib.sha256(group_path.read_bytes()).hexdigest()}


def checker(group: Path, results: Path, expected: Path, verdict_only: bool = False) -> tuple[int, str]:
    command = [sys.executable, "-I", str(CHECKER), "--group", str(group), str(results), str(expected)]
    if verdict_only:
        command.insert(3, "--verdict-only")
    done = subprocess.run(command, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def expect(name: str, outcome: tuple[int, str], status: int, text: str) -> None:
    code, output = outcome
    check(code == status and text in output, f"{name}: expected status {status} with {text!r}, got {code}: {output!r}")


def test_checker(work: Path) -> None:
    group = write_json(work / "group.json", BLOCK_GROUP)
    start = head(group, "made-test")
    expected = write_lines(work / "expected.jsonl", [start] + block_cases())

    expect("pass", checker(group, expected, expected), 0, "PASS (ordinary mode)")
    expect("pass verdict-only", checker(group, expected, expected, True), 0, "PASS (verdict-only mode)")
    reordered = [dict(reversed(list(line.items()))) for line in [start] + block_cases()]
    spaced = write_lines(work / "spaced.jsonl", reordered, indent=None, separators=(" , ", " : "))
    expect("other key order and white space", checker(group, spaced, expected), 0, "PASS")
    no_codes = [start] + [dict(c, blocks=[{k: v for k, v in b.items() if k not in ("dos", "reject_code")}
                                          for b in c["blocks"]]) for c in block_cases()]
    expect("results without dos and reject_code", checker(group, write_lines(work / "nocodes.jsonl", no_codes),
                                                         expected), 0, "PASS (ordinary mode)")

    def planted(name: str, lines: list, status: int, text: str, verdict_only_status: int | None = None) -> None:
        path = write_lines(work / f"{name}.jsonl", lines)
        expect(name, checker(group, path, expected), status, text)
        expect(f"{name}, verdict-only", checker(group, path, expected, True),
               status if verdict_only_status is None else verdict_only_status, "" if verdict_only_status == 0 else text)

    cases = block_cases()
    planted("case without a line", [start] + cases[:2], 2, "case missing-coin has no line")
    planted("line of no case", [start] + cases + [dict(cases[0], case="other")], 2, "case other is not a case of the group")
    planted("case with two lines", [start, cases[0], cases[0], cases[1], cases[2]], 2, "case control has two lines")
    planted("cases in another order", [start, cases[1], cases[0], cases[2]], 2, "not in the order of the group")
    planted("another number of block objects", [start, cases[0], dict(cases[1], blocks=cases[1]["blocks"][:1]), cases[2]],
            2, "1 block objects for 2 blocks")

    def changed(position: int, block: int | None, **values) -> list:
        lines = block_cases()
        if block is None:
            lines[position].update(values)
        else:
            lines[position]["blocks"][block].update(values)
        return [start] + lines

    planted("wrong verdict", changed(0, 0, **rejected(1, "bad-cb-amount")), 1, "valid is False, expected True")
    planted("wrong reject reason", changed(1, 0, reject_reason="bad-txns-in-belowout"), 1,
            "reject_reason is 'bad-txns-in-belowout'", verdict_only_status=0)
    planted("wrong score", changed(1, 0, dos=10), 1, "dos is 10, expected 100", verdict_only_status=0)
    planted("wrong code", changed(1, 0, reject_code=17), 1, "reject_code is 17", verdict_only_status=0)
    planted("wrong changes digest", changed(0, 0, changes_digest_hex=H[15]), 1, "changes_digest_hex")
    planted("wrong spent", changed(0, 0, spent=2), 1, "spent is 2, expected 1")
    planted("wrong end digest", changed(2, None, end_set_digest_hex=H[15]), 1, "end_set_digest_hex")
    planted("wrong number of coins", changed(2, None, end_set_coins=1), 1, "end_set_coins is 1, expected 0")
    planted("wrong group_sha256", [dict(start, group_sha256=H[15])] + block_cases(), 2,
            "is not the SHA-256 of the group")
    planted("only dos", [start] + [dict(c, blocks=[{k: v for k, v in b.items() if k != "reject_code"}
                                                   for b in c["blocks"]]) for c in block_cases()],
            2, "dos and reject_code must be present together")
    planted("another format", [dict(start, format="dogelib-range-results/1")] + block_cases(), 2, "the format is not")
    planted("a line that is not JSON", [start, "{", *block_cases()], 2, "line 2 is not JSON")
    planted("a range results file", [{"format": "dogelib-range-results/1", "range": "short"}], 2,
            "does not have the keys of a start line")
    planted("a header line in a group of blocks", [start] + header_cases(), 2, "does not have the keys of a case line")
    planted("an accepted block with a reason", changed(0, 0, reject_reason="x"), 2, "an accepted block has a reject_reason")
    planted("a rejected block with changes", changed(1, 0, spent=1), 2, "a rejected block has changes")
    empty = work / "empty.jsonl"
    empty.write_text("")
    expect("an empty file", checker(group, empty, expected), 2, "does not end with a newline")
    expect("a changed group", checker(write_json(work / "group2.json", dict(BLOCK_GROUP, group="made-test ")),
                                      expected, expected), 2, "not 'made-test '")
    bad_group = dict(BLOCK_GROUP, cases=BLOCK_GROUP["cases"] + [BLOCK_GROUP["cases"][0]])
    expect("a group with two cases of one name", checker(write_json(work / "group3.json", bad_group), expected, expected),
           2, "the name of an earlier case")

    no_codes_expected = write_lines(work / "nocodes-expected.jsonl", no_codes)
    expect("expected results without dos and reject_code",
           checker(group, write_lines(work / "nocodes2.jsonl", no_codes), no_codes_expected), 2,
           "the expected results lack dos or reject_code")
    test_malformed_groups(work)

    hgroup = write_json(work / "hgroup.json", HEADER_GROUP)
    hstart = head(hgroup, "headers-test")
    hexpected = write_lines(work / "hexpected.jsonl", [hstart] + header_cases())
    expect("header pass", checker(hgroup, hexpected, hexpected), 0, "PASS (ordinary mode)")
    wrong = header_cases()
    wrong[1]["failed_at"] = 0
    expect("header wrong position", checker(hgroup, write_lines(work / "h1.jsonl", [hstart] + wrong), hexpected),
           1, "failed_at is 0, expected 1")
    wrong = header_cases()
    wrong[1]["reject_reason"] = "time-too-old"
    path = write_lines(work / "h2.jsonl", [hstart] + wrong)
    expect("header wrong reason", checker(hgroup, path, hexpected), 1, "reject_reason is 'time-too-old'")
    expect("header wrong reason, verdict-only", checker(hgroup, path, hexpected, True), 0, "PASS (verdict-only mode)")
    wrong = header_cases()
    wrong[0]["valid"] = False
    expect("header accepted with no position", checker(hgroup, write_lines(work / "h3.jsonl", [hstart] + wrong),
                                                       hexpected), 2, "lacks its failed_at")
    expect("header missing case", checker(hgroup, write_lines(work / "h4.jsonl", [hstart] + header_cases()[:1]),
                                          hexpected), 2, "case time-too-new has no line")
    outside = header_cases()
    outside[1]["failed_at"] = 2
    path = write_lines(work / "h5.jsonl", [hstart] + outside)
    expect("header position past the last header", checker(hgroup, path, path), 2,
           "failed_at 2 is not a position of its 2 headers")
    no_codes = [hstart] + [{k: v for k, v in c.items() if k not in ("dos", "reject_code")} for c in header_cases()]
    path = write_lines(work / "h6.jsonl", no_codes)
    expect("header expected results without dos and reject_code", checker(hgroup, path, path), 2,
           "the expected results lack dos or reject_code")


def test_malformed_groups(work: Path) -> None:
    """Each malformed group fails with status 2, with files that carry its own SHA-256."""
    def case_of(group: dict, position: int, **values) -> dict:
        cases = [dict(c) for c in group["cases"]]
        cases[position].update(values)
        return dict(group, cases=cases)

    def request_of(group: dict, **values) -> dict:
        return dict(group, request=dict(group["request"], **values))

    block_faults = [
        ("a null seed", dict(BLOCK_GROUP, seed=None), "the seed does not have exactly the keys"),
        ("a seed height that is a string", dict(BLOCK_GROUP, seed=dict(BLOCK_GROUP["seed"], height="101")),
         "the height of the seed"),
        ("a seed hash that is not hexadecimal", dict(BLOCK_GROUP, seed=dict(BLOCK_GROUP["seed"], hash_display="xy")),
         "the hash_display of the seed"),
        ("a null check_pow", request_of(BLOCK_GROUP, check_pow=None), "the value of check_pow"),
        ("a string adjusted_time", request_of(BLOCK_GROUP, adjusted_time="4102444800"), "the value of adjusted_time"),
        ("a bip34 ancestor of the wrong size", request_of(BLOCK_GROUP, bip34_ancestor_hex="00"),
         "the value of bip34_ancestor_hex"),
        ("coins that are not a list", request_of(BLOCK_GROUP, coins={}), "the value of coins"),
        ("a replace value of another type", case_of(BLOCK_GROUP, 2, replace={"coins": None}), "replace: the value of coins"),
        ("a block that is not hexadecimal", case_of(BLOCK_GROUP, 0, blocks_hex=["zz"]), "is not a list of hexadecimal"),
        ("a block of an odd number of digits", case_of(BLOCK_GROUP, 0, blocks_hex=["000"]), "is not a list of hexadecimal"),
        ("an empty block", case_of(BLOCK_GROUP, 0, blocks_hex=[""]), "is not a list of hexadecimal"),
        ("a null class", case_of(BLOCK_GROUP, 0, **{"class": None}), "class is not a name"),
        ("a site that is a number", case_of(BLOCK_GROUP, 1, site=2001), "site is not a file and line"),
        ("no case of the class Control", case_of(BLOCK_GROUP, 0, **{"class": "Subsidy and coinbase amount"}),
         "exactly one case of the class 'Control'"),
        ("two cases of the class Control", case_of(BLOCK_GROUP, 2, **{"class": "Control"}),
         "exactly one case of the class 'Control'"),
    ]
    header_faults = [
        ("a null checkpoints_enabled", request_of(HEADER_GROUP, checkpoints_enabled=None),
         "the value of checkpoints_enabled"),
        ("an index entry with a failure flag", request_of(HEADER_GROUP, index=[{"failed_valid": True, "failed_child": False}]),
         "the value of index"),
        ("a nonempty failed_blocks", request_of(HEADER_GROUP, failed_blocks=[H[1]]), "the value of failed_blocks"),
        ("a replace index with a failure flag",
         case_of(HEADER_GROUP, 1, replace={"index": [{"failed_valid": False, "failed_child": True}]}),
         "replace: the value of index"),
        ("a header that is not hexadecimal", case_of(HEADER_GROUP, 0, headers=["0g"]), "is not a list of hexadecimal"),
        ("a control of the class of its plan", case_of(HEADER_GROUP, 0, **{"class": "Header index"}),
         "exactly one case of the class 'Control'"),
        ("a Control case under another name", case_of(HEADER_GROUP, 0, case="first"),
         "exactly one case of the class 'Control'"),
    ]
    for number, (name, group, text) in enumerate(block_faults + header_faults):
        path = write_json(work / f"malformed-{number}.json", group)
        cases = block_cases() if group["request"]["op"] == "block.validate" else header_cases()
        lines = write_lines(work / f"malformed-{number}.jsonl", [head(path, group["group"])] + cases)
        expect(f"group with {name}", checker(path, lines, lines), 2, text)


RESPONDER = r'''
import json, sys, time
fault = sys.argv[1]
answers = json.loads(sys.argv[2])
for position, line in enumerate(sys.stdin):
    request = json.loads(line)
    ok = answers[position]
    if fault == "missing-record" and position == 1:
        ok = dict(ok, blocks=ok["blocks"][:1])
    if fault == "other-id" and position == 1:
        request["id"] = "other"
    if fault == "error" and position == 2:
        print(json.dumps({"id": request["id"], "error": {"code": "request"}}))
        continue
    if fault == "sleep":
        time.sleep(30)
    print(json.dumps({"id": request["id"], "ok": ok}), flush=True)
sys.exit(3 if fault == "status" else 0)
'''


def answers(group: dict) -> list[dict]:
    if group["request"]["op"] == "block.header_sequence":
        return [dict({k: v for k, v in c.items() if k != "case"}, last_hash=None, added=[], marked_failed_child=[],
                     diagnostic=None) for c in header_cases()]
    out = []
    for case in block_cases():
        blocks = [dict(b, height=101, hash_hex=b["hash_display"], set_digest_hex=None, set_value=None)
                  for b in case["blocks"]]
        out.append({"blocks": blocks, "out_of_domain_at": None, "set_digest_hex": case["end_set_digest_hex"],
                    "set_coins": case["end_set_coins"], "set_value": "0"})
    return out


def runner(work: Path, group: dict, fault: str, timeout: float = 20) -> tuple[int, Path]:
    group_path = write_json(work / f"{group['group']}.json", group)
    responder = work / "responder.py"
    responder.write_text(RESPONDER)
    output = work / f"{group['group']}-{fault}.jsonl"
    done = subprocess.run([sys.executable, "-I", str(RUNNER), "--group", str(group_path), "--output", str(output),
                           "--timeout", str(timeout), sys.executable, "-I", str(responder), fault,
                           json.dumps(answers(group))], capture_output=True, text=True)
    return done.returncode, output


def test_runner(work: Path) -> None:
    for group, cases in ((BLOCK_GROUP, block_cases()), (HEADER_GROUP, header_cases())):
        status, output = runner(work, group, "none")
        group_path = work / f"{group['group']}.json"
        check(status == 0, f"runner on {group['group']}: status {status}")
        if status == 0:
            got = [json.loads(line) for line in output.read_text().splitlines()]
            check(got == [head(group_path, group["group"])] + cases, f"runner on {group['group']}: other results")
            expected = write_lines(work / f"{group['group']}-expected.jsonl", [head(group_path, group["group"])] + cases)
            expect(f"checker on the runner's results of {group['group']}", checker(group_path, output, expected), 0, "PASS")
    for fault in ("missing-record", "other-id", "error", "status", "sleep"):
        status, output = runner(work, BLOCK_GROUP, fault, timeout=3)
        check(status == 1 and not output.exists(), f"runner with fault {fault}: status {status}, output {output.exists()}")


def test_signal_at_start() -> None:
    """SIGTERM at the first line of `run_program` after `Popen` returns: the trace sends it there, in
    this process, with the runner's own handler. The program must be dead and reaped afterwards."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import case_results
    saved = {signum: signal.getsignal(signum) for signum in case_results.handled_signals()}
    case_results.stop_on_signals()
    seen = {}

    def trace(frame, event, arg):
        if frame.f_code is case_results.run_program.__code__:
            def local(frame, event, arg):
                if event == "line" and "child" in frame.f_locals and "pid" not in seen:
                    seen["pid"] = frame.f_locals["child"].pid
                    os.kill(os.getpid(), signal.SIGTERM)
                return local
            return local
        return None

    stopped = False
    with tempfile.TemporaryFile() as stdin:
        sys.settrace(trace)
        try:
            case_results.run_program([sys.executable, "-I", "-c", "import time; time.sleep(30)"], stdin, 20)
        except case_results.Stopped:
            stopped = True
        finally:
            sys.settrace(None)
            for signum, handler in saved.items():
                signal.signal(signum, handler)
    check("pid" in seen, "signal at the start: the trace found no child")
    check(stopped, "signal at the start: run_program did not raise Stopped")
    if "pid" in seen:
        try:
            os.kill(seen["pid"], 0)
            alive = True
        except ProcessLookupError:
            alive = False
        check(not alive, "signal at the start: the program survived the runner")
        if alive:
            os.kill(seen["pid"], signal.SIGKILL)

    with tempfile.TemporaryFile() as stdin:
        done = case_results.run_program(["sh", "-c", "grep SigBlk /proc/self/status"], stdin, 20)
    blocked = int(done.stdout.split()[-1], 16)
    handled = sum(1 << (signum - 1) for signum in case_results.handled_signals())
    check(blocked & handled == 0, f"the program starts with a handled signal blocked: SigBlk {blocked:x}")


def main() -> int:
    with tempfile.TemporaryDirectory() as directory:
        test_checker(Path(directory))
        test_runner(Path(directory))
    test_signal_at_start()
    for failure in FAILURES:
        print(f"FAIL: {failure}")
    if FAILURES:
        return 1
    print("PASS: the case checker and the case runner")
    return 0


if __name__ == "__main__":
    sys.exit(main())
