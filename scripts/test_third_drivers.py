"""Self-test of the third-program mode of four validation drivers.

Usage: python3 -I scripts/test_third_drivers.py [--jobs N] <dogelib-oracle> [<genesis-10000-fixture>]

The drivers are scripts/compare_version_bits_walk.py (its self-test path),
scripts/compare_subsidy_seeds.py, scripts/replay_blocks.py and scripts/compare_range.py. A
stand-in harness and a stand-in third program answer with the oracle's responses in the Core
projection. The third program reports the format dogelib-oracle/1-third-stub. This tests the
drivers, not an independent implementation. Each case changes one response or the behaviour of the
third program, and the driver must give the expected exit status, failure code and summary.

The version-bits and the replay and range drivers use the wrapper of scripts/test_compare_core.py,
which reads all requests before it answers. The subsidy-seed driver keeps each program running and
waits for each answer, so this script also holds a stand-in that answers line by line.

The replay and range cases need the released blocks of heights 0 to 10,000
(scripts/fetch_release_blocks.py). The test cuts heights 0 to 100 from that fixture. Without the
fixture, those cases are not run, and the script says so.
"""

import concurrent.futures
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

SCRIPTS = ROOT / "scripts"
WRAPPER = SCRIPTS / "test_compare_core.py"
LABEL = "dogelib-oracle/1-third-stub"
# The heights of the cut fixture.
LAST = 100

FAILURES = []


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)
        print(f"FAIL {message}", flush=True)


# ---------------------------------------------------------------------------
# The line-by-line stand-in of the subsidy-seed driver


def stub(role: str, mode: str, oracle: str, arguments: list[str]) -> int:
    """Answer each request line with the oracle's response, in the projection of `role`.

    Modes of the third program: `none`, `value` (one subsidy one coin higher, once), `decline` (an
    unsupported answer to the first `block.subsidy` request), `redraws`
    (keeps the oracle's redraws), `bad_redraws` (a malformed redraws field), `hang` (no answer
    to `block.subsidy`), `trailing` (one more line after the last answer to `block.subsidy`) and
    `vanish` (the executable removes itself after `oracle.version`, the end of the handshake, so no
    later start succeeds)."""
    form = "dogelib-oracle/1" + {"core": "-core-projection", "third": "-third-stub"}[role]
    if "--version" in arguments:
        print(json.dumps({"format": form}))
        return 0
    child = subprocess.Popen([oracle], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    changed = subsidy = False
    for line in sys.stdin:
        subsidy = subsidy or json.loads(line)["op"] == "block.subsidy"
        if role == "third" and mode == "hang" and json.loads(line)["op"] == "block.subsidy":
            time.sleep(1000)
        child.stdin.write(line)
        child.stdin.flush()
        response = json.loads(child.stdout.readline())
        ok = response.get("ok", {})
        if "format" in ok:
            ok["format"] = form
        if "redraws" in ok:
            if role == "core":
                del ok["redraws"]
                ok["boost_version"] = "1.70.0"
            elif mode != "redraws":
                del ok["redraws"]
        if role == "third" and mode == "decline" and not changed and ok.get("subsidies"):
            response = {"id": response["id"], "ok": {"result": "unsupported", "reason": "outside the stand-in"}}
            changed = True
        if role == "third" and mode == "value" and not changed and ok.get("subsidies"):
            ok["subsidies"][0] = str(int(ok["subsidies"][0]) + 100000000)
            changed = True
        if role == "third" and mode == "bad_redraws" and "subsidies" in ok:
            ok["redraws"] = ["x"]
        print(json.dumps(response), flush=True)
        if role == "third" and mode == "vanish" and json.loads(line)["op"] == "oracle.version":
            os.unlink(os.environ["THIRD_STUB_PATH"])
    child.stdin.close()
    # The handshake's run gets no surplus line, so the handshake passes.
    if role == "third" and mode == "trailing" and subsidy:
        print("{}", flush=True)
    return child.wait()


def program(tmp: pathlib.Path, kind: str, mode: str, role: str, oracle: str) -> str:
    """A stand-in executable: `kind` is `lines` for this script's stand-in, else `batch` for the
    wrapper of scripts/test_compare_core.py."""
    path = tmp / f"{kind}-{role}-{mode}"
    if kind == "lines":
        # The stand-in's own path in its command line lets `stand_ins` find the process.
        command = f'"{sys.executable}" -I "{__file__}" --stub {role} {mode} "{oracle}" "{path}"'
    else:
        command = f'"{sys.executable}" -I "{WRAPPER}" --wrap {mode} {role} "{oracle}"'
    path.write_text(f'#!/bin/sh\nexport THIRD_STUB_PATH="{path}"\nexec {command} "$@"\n')
    path.chmod(0o755)
    return str(path)


def stand_ins(tmp: pathlib.Path) -> list[int]:
    """The processes of this test's stand-ins that still run, from their command lines."""
    found = []
    for entry in pathlib.Path("/proc").iterdir():
        if not entry.name.isdecimal():
            continue
        try:
            text = (entry / "cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace")
            state = (entry / "stat").read_text().rsplit(")", 1)[1].split()[0]
        except OSError:
            continue
        if " --stub " in text and str(tmp) in text and state != "Z" and int(entry.name) != os.getpid():
            found.append(int(entry.name))
    return found


# ---------------------------------------------------------------------------
# The cases


def run(driver: str, arguments: list[str], summary: pathlib.Path, ops: str, third: str,
        env: dict | None = None, timeout: float = 600) -> tuple[subprocess.CompletedProcess, dict | None]:
    result = subprocess.run([sys.executable, "-I", str(SCRIPTS / driver), *arguments, "--third", third,
                             "--third-format", LABEL, "--third-ops", ops, "--third-summary", str(summary)],
                            capture_output=True, text=True, timeout=timeout,
                            env={**os.environ, "THIRD_STUB_OPS": ops, **(env or {})})
    document = json.loads(summary.read_text()) if summary.exists() else None
    return result, document


def tail(result) -> str:
    return (result.stdout[-1500:] + result.stderr[-800:]).replace("\n", " | ")


def expect(result, document, status: int, code: str | None, third_status: str) -> str | None:
    """None when the run has the exit status, a failure line with the code, and the summary status."""
    codes = [line.split()[1] for line in result.stdout.splitlines() if line.startswith("FAIL ")]
    if result.returncode != status:
        return f"exit {result.returncode}, expected {status}: {tail(result)}"
    if code is not None and code not in codes:
        return f"no FAIL {code}: {tail(result)}"
    if code is None and any(c != "VERSION" for c in codes) and status == 0:
        return f"unexpected failures {codes}: {tail(result)}"
    if document is None or document["status"] != third_status:
        return f"summary status {document and document['status']}, expected {third_status}: {tail(result)}"
    return None


def row(document: dict, op: str, phase: str = "stream") -> dict:
    return document["operations"].get(op, {}).get("phases", {}).get(phase, {})


def version_bits_cases(tmp: pathlib.Path, oracle: str) -> list:
    core = program(tmp, "batch", "none", "core", oracle)
    op = "block.version_bits_state"
    cases = []

    def case(name, mode, ops, status, code, third_status, test=None):
        third = program(tmp, "batch", mode, "third", oracle)

        def function():
            result, document = run("compare_version_bits_walk.py", ["--self-test", oracle, core],
                                   tmp / f"vb-{name}.json", ops, third)
            problem = expect(result, document, status, code, third_status)
            if problem is None and test is not None:
                problem = test(document)
            return f"version bits {name}: {problem}" if problem else None
        function.__name__ = f"version_bits_{name}"
        cases.append(function)

    case("pass", "none", op, 0, None, "complete",
         lambda d: None if row(d, op)["passed"] == 3 and row(d, op)["pairs"]["lean_core"]["passed"] == 3
         else f"counts {row(d, op)}")
    # The stand-in runs once for each request, so it changes each of the three responses.
    case("wrong state", "version_bits_csv", op, 1, "VERSION_BITS", "failed",
         lambda d: None if row(d, op)["failed"] == 3 and row(d, op)["pairs"]["core_third"]["failed"] == 3
         else f"counts {row(d, op)}")
    case("undeclared", "none", "block.subsidy", 1, "THIRD_EMPTY", "failed",
         lambda d: None if row(d, op)["unsupported_operation"] == 3 else f"counts {row(d, op)}")
    return cases


def subsidy_cases(tmp: pathlib.Path, oracle: str) -> list:
    core = program(tmp, "lines", "none", "core", oracle)
    op = "block.subsidy"
    # 65,536 seeds: one batch at each of the two heights.
    base = ["--jobs", "1", "--count", "65536", oracle, core]
    cases = []

    def case(name, mode, ops, status, code, third_status, test=None, extra=()):
        third = program(tmp, "lines", mode, "third", oracle)

        def function():
            result, document = run("compare_subsidy_seeds.py", [*extra, *base], tmp / f"ss-{name}.json", ops, third)
            problem = expect(result, document, status, code, third_status)
            if problem is None and test is not None:
                problem = test(document)
            return f"subsidy seeds {name}: {problem}" if problem else None
        function.__name__ = f"subsidy_{name}"
        cases.append(function)

    case("pass", "none", op, 0, None, "complete",
         lambda d: None if row(d, op)["passed"] == 2 and row(d, op)["pairs"]["core_third"]["passed"] == 2
         else f"counts {row(d, op)}")
    case("wrong subsidy", "value", op, 1, "SUBSIDY", "failed",
         lambda d: None if row(d, op)["failed"] == 1 and row(d, op)["passed"] == 1 else f"counts {row(d, op)}")
    case("declined batch", "decline", op, 0, None, "partial",
         lambda d: None if (row(d, op)["unsupported_capability"] == 1 and row(d, op)["passed"] == 1
                            and row(d, op)["pairs"]["core_third"]["compared"] == 1)
         else f"counts {row(d, op)}")
    case("redraws", "redraws", op, 0, None, "complete",
         lambda d: None if d["operations"][op].get("metadata", {}).get("redraw_cases") == 2 * 65536
         else f"metadata {d['operations'][op].get('metadata')}")
    case("bad redraws", "bad_redraws", op, 1, "THIRD_PROJECTION", "failed")
    case("undeclared", "none", "block.validate", 1, "THIRD_EMPTY", "failed",
         lambda d: None if row(d, op)["unsupported_operation"] == 2 else f"counts {row(d, op)}")
    # The limit leaves the references time on a slow machine. CI runs about 3.5 times slower.
    case("timeout", "hang", op, 1, "TIMEOUT", "failed",
         lambda d: None if row(d, op)["not_run"] == 2 else f"counts {row(d, op)}", extra=("--timeout", "60"))
    case("trailing output", "trailing", op, 1, "COUNT", "failed",
         lambda d: None if row(d, op)["passed"] == 2 else f"counts {row(d, op)}")

    def did_not_start(document):
        return sum(f["code"] == "EXIT" and f["context"] == "subsidy seeds" and "did not start" in f["message"]
                   for f in document["failures"])
    # The handshake passes, and the worker cannot start the program: one failure, each batch not run.
    case("start failure", "vanish", op, 1, "EXIT", "failed",
         lambda d: None if row(d, op)["not_run"] == 2 and did_not_start(d) == 1
         else f"counts {row(d, op)}, failures {d['failures']}")

    def interrupted(target, ops=op):
        third = program(tmp, "lines", "hang", "third", oracle)
        summary = tmp / f"ss-signal-{target}-{ops}.json"
        # The workers' core stand-ins, and with block.subsidy declared their third stand-ins too.
        programs = 4 if ops == op else 2

        def function():
            # 2^21 seeds: two jobs, so both workers wait on the third program when the signal comes.
            process = subprocess.Popen([sys.executable, "-I", str(SCRIPTS / "compare_subsidy_seeds.py"), "--jobs", "2",
                                        "--count", str(1 << 21), oracle, core, "--third", third, "--third-format", LABEL,
                                        "--third-ops", ops, "--third-summary", str(summary)],
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                       start_new_session=True)
            deadline = time.monotonic() + 120
            # Wait until both workers have started their three programs.
            while time.monotonic() < deadline and len(stand_ins(tmp)) < programs:
                time.sleep(0.2)
            time.sleep(1)
            if target == "group":
                os.killpg(process.pid, signal.SIGINT)
            else:
                process.send_signal(signal.SIGTERM)
            try:
                out, _ = process.communicate(timeout=60)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.communicate()
                return f"subsidy seeds, signal to the {target}, {ops}: the driver did not end"
            time.sleep(0.5)
            document = json.loads(summary.read_text()) if summary.exists() else None
            if (process.returncode != 1 or document is None or document["status"] != "failed"
                    or "INTERRUPTED" not in {f["code"] for f in document["failures"]} or "Traceback" in out):
                return f"subsidy seeds, signal to the {target}, {ops}: exit {process.returncode}, {out[-800:]}"
            # These cases run after all others, so any stand-in that still runs is left from this one.
            left = stand_ins(tmp)
            return f"subsidy seeds, signal to the {target}, {ops}: processes remain {left}" if left else None
        function.__name__ = f"subsidy_signal_{target}" + ("" if ops == op else "_undeclared")
        return function

    # The signal cases run alone, after the others, so that no other case's stand-in is counted.
    # Without a declared operation the workers still run their references through children.py.
    return cases, [interrupted("driver"), interrupted("group"), interrupted("driver", "block.validate")]


def session_cases() -> list:
    """The persistent session of scripts/third_program.py, on small programs. They run in the main
    thread, because children.guard sets signal handlers."""
    import children
    import third_program

    def no_reader():
        # A program that never reads its input: a request larger than the pipe must fail at the
        # time limit, not block the driver.
        started = time.monotonic()
        error = None
        with children.guard():
            session = third_program.Session("/bin/sh", ["-c", "exec sleep 600"])
            try:
                session.ask({"id": "a", "op": "block.subsidy", "pad": "x" * (1 << 20)}, 3)
            except third_program.ProcessFailure as failure:
                error = failure
            finally:
                session.close(0)
        took = time.monotonic() - started
        if error is None or error.code != "TIMEOUT" or "did not read" not in str(error) or took > 30:
            return f"session without a reader: {error!r} after {took:.0f} s"
        return None

    def trailing(name, script, expected):
        def function():
            with children.guard():
                session = third_program.Session("/bin/sh", ["-c", script])
                try:
                    response = session.ask({"id": "a", "op": "block.subsidy"}, 30)
                except third_program.ProcessFailure as error:
                    session.close(0)
                    return f"session {name}: {error!r}"
                status = session.close()
            if bool(session.trailing) != expected or response != {"id": "a", "ok": {}} or status != 0:
                return f"session {name}: trailing {session.trailing!r}, response {response}, status {status}"
            return None
        function.__name__ = f"session_{name}"
        return function

    answer = """read line; echo '{"id":"a","ok":{}}'"""
    no_reader.__name__ = "session_no_reader"
    return [no_reader,
            trailing("one_answer", answer, False),
            trailing("surplus_line", answer + "; echo '{}'", True),
            trailing("partial_line", answer + "; printf partial", True)]


def cut_fixture(source: pathlib.Path, directory: pathlib.Path) -> None:
    """Heights 0 to LAST of the released fixture, as a fixture of scripts/fetch_blocks.py."""
    import test_core_pass
    test_core_pass.range_fixture(source / "blocks.bin", 0, LAST, directory)


def range_inputs(tmp: pathlib.Path, oracle: str, fixture: pathlib.Path) -> pathlib.Path:
    """A range directory of scripts/compare_range.py for heights 0 to LAST, from the empty coin set.

    `records_sha256` comes from the oracle's records, the reference of this driver test."""
    import compare_range
    import oracle_block_validate as validate
    import replay_blocks
    directory = tmp / "range"
    directory.mkdir()
    request = validate.request([], check_pow=True, mode="allow_witness")
    del request["blocks_hex"]
    (directory / "request.json").write_text(json.dumps(request) + "\n")
    blocks = fixture / "blocks.bin"
    response, _ = replay_blocks.run(oracle, {**request, "id": "range", "blocks_file": str(blocks.resolve())},
                                    tmp / "range-oracle.json", 600)
    expected = {"first": 0, "last": LAST, "start_block_hash_display": "0" * 64,
                "records_sha256": compare_range.records_sha256(response["ok"]["blocks"])}
    (directory / "expected.json").write_text(json.dumps(expected, indent=2) + "\n")
    import test_core_pass
    test_core_pass.rewrite_sums(directory)
    return directory


def block_cases(tmp: pathlib.Path, oracle: str, source: pathlib.Path) -> list:
    fixture = tmp / "fixture"
    cut_fixture(source, fixture)
    range_dir = range_inputs(tmp, oracle, fixture)
    core = program(tmp, "batch", "none", "core", oracle)
    validate_op, subsidy = "block.validate", "block.subsidy"
    both = f"{validate_op},{subsidy}"
    cases = []

    def property_state(document, name):
        return [(p["state"], p["count"]) for p in document["properties"] if p["name"] == name]

    def replay(name, mode, ops, status, code, third_status, test, env=None):
        third = program(tmp, "batch", mode, "third", oracle)

        def function():
            result, document = run("replay_blocks.py", ["--output", str(tmp / f"replay-{name}"), oracle, core,
                                                        str(fixture)], tmp / f"replay-{name}.json", ops, third, env=env)
            problem = expect(result, document, status, code, third_status) or test(document)
            return f"replay {name}: {problem}" if problem else None
        function.__name__ = f"replay_{name}"
        cases.append(function)

    replay("pass", "none", both, 0, None, "complete",
           lambda d: None if (row(d, validate_op)["passed"] == 1
                              and row(d, subsidy, "issuance")["passed"] == row(d, subsidy, "issuance")["available"] > 0
                              and property_state(d, "issuance bound") == [("passed", 1)]
                              and d["operations"][validate_op]["phases"]["stream"]["work"]["block_records_compared"] == LAST + 1)
           else f"summary {d['operations']} {d['properties']}")
    replay("wrong record", "validate_changes_digest", both, 1, "BLOCK_VALIDATE", "failed",
           lambda d: None if row(d, validate_op)["failed"] == 1 and property_state(d, "issuance bound")[0][0] == "unavailable"
           else f"summary {d['operations']} {d['properties']}")
    replay("wrong subsidy", "third_subsidy", both, 1, "SUBSIDY", "failed",
           lambda d: None if property_state(d, "issuance bound") == [("failed", 1)] else f"properties {d['properties']}")
    # Declined subsidy requests: the bound needs them, so it is unavailable, and nothing fails.
    replay("declined subsidies", "third_declines_all", both, 0, None, "partial",
           lambda d: None if (property_state(d, "issuance bound")[0][0] == "unavailable"
                              and row(d, validate_op)["passed"] == 1
                              and row(d, subsidy, "issuance")["unsupported_capability"] > 0
                              and not row(d, subsidy, "issuance")["compared"])
           else f"summary {d['operations']} {d['properties']}", env={"THIRD_DECLINE_OPS": subsidy})
    replay("no subsidy operation", "none", validate_op, 0, None, "partial",
           lambda d: None if (property_state(d, "issuance bound")[0][0] == "unavailable"
                              and row(d, subsidy, "issuance")["unsupported_operation"] > 0)
           else f"summary {d['operations']} {d['properties']}")

    def compare(name, mode, status, code, third_status, test, change=None):
        third = program(tmp, "batch", mode, "third", oracle)

        def function():
            directory = range_dir
            if change is not None:
                directory = tmp / f"range-{name}"
                subprocess.run(["cp", "-r", str(range_dir), str(directory)], check=True)
                change(directory)
            result, document = run("compare_range.py", ["--range-dir", str(directory), "--blocks", str(fixture),
                                                        oracle, core], tmp / f"range-{name}.json", validate_op, third)
            problem = expect(result, document, status, code, third_status) or test(document)
            return f"compare_range {name}: {problem}" if problem else None
        function.__name__ = f"compare_range_{name}"
        cases.append(function)

    def other_records(directory):
        import test_core_pass
        expected = json.loads((directory / "expected.json").read_text())
        (directory / "expected.json").write_text(json.dumps({**expected, "records_sha256": "00" * 32}) + "\n")
        test_core_pass.rewrite_sums(directory)

    records = "records of the recorded run"
    compare("pass", "none", 0, None, "complete",
            lambda d: None if row(d, validate_op)["passed"] == 1 and property_state(d, records) == [("passed", 1)]
            else f"summary {d['operations']} {d['properties']}")
    compare("wrong record", "validate_changes_digest", 1, "BLOCK_VALIDATE", "failed",
            lambda d: None if row(d, validate_op)["failed"] == 1 else f"counts {row(d, validate_op)}")
    # Other recorded records fail the references, and the third program's records too.
    compare("other recorded records", "none", 1, "RANGE", "failed",
            lambda d: None if d["baseline_failed"] and property_state(d, records) == [("failed", 1)]
            else f"summary {d['baseline_failed']} {d['properties']}", change=other_records)
    return cases


def main() -> int:
    arguments = sys.argv[1:]
    if arguments[:1] == ["--stub"]:
        return stub(arguments[1], arguments[2], arguments[3], arguments[4:])
    jobs = min(4, os.cpu_count() or 1)
    if len(arguments) >= 2 and arguments[0] == "--jobs" and arguments[1].isdecimal() and int(arguments[1]) > 0:
        jobs = int(arguments[1])
        arguments = arguments[2:]
    if len(arguments) not in (1, 2):
        print(__doc__, file=sys.stderr)
        return 2
    oracle = str(pathlib.Path(arguments[0]).resolve())
    with tempfile.TemporaryDirectory() as directory:
        tmp = pathlib.Path(directory)
        cases = version_bits_cases(tmp, oracle)
        subsidy, alone = subsidy_cases(tmp, oracle)
        alone = session_cases() + alone
        cases += subsidy
        if len(arguments) == 2:
            cases += block_cases(tmp, oracle, pathlib.Path(arguments[1]).resolve())
        else:
            print("replay and range cases not run: no fixture given")
        started = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            for function, failure in zip(cases, pool.map(lambda f: f(), cases)):
                check(failure is None, failure or "")
                if failure is None:
                    print(f"ok   {function.__name__}", flush=True)
        for function in alone:
            failure = function()
            check(failure is None, failure or "")
            if failure is None:
                print(f"ok   {function.__name__}", flush=True)
        print(f"{len(cases) + len(alone)} driver cases, {time.monotonic() - started:.0f} s with {jobs} parallel cases")
    print(f"{len(FAILURES)} failures")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
