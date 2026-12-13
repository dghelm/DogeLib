"""Self-test of the third-program mode of scripts/run_range.py and scripts/snapshot_range.py.

Usage: python3 -I scripts/test_third_ranges.py <dogelib-oracle> <core-harness-dir> <genesis-10000-fixture>

Both drivers need the Core harness, which writes the coin-set snapshots, and the released blocks
of heights 0 to 10,000 (scripts/fetch_release_blocks.py). The harness directory must hold
`core-oracle` and `core-oracle-trap` (scripts/build_core_harness.sh --trap-overflow). Every case
uses the short form of the gates: heights 0 to 9,200, with the snapshot at 9,000.

A stand-in third program answers with the oracle's responses, through the wrapper of
scripts/test_compare_core.py. This tests the drivers, not an independent implementation. Each case
changes the responses or the declared operations of the third program, and the driver must give
the expected exit status, failure code and summary.

1. scripts/core_pass.py replays heights 0 to 9,200 with `core-oracle-trap`, with the snapshot at
   9,000 and the digest at 9,200. run_range.py then runs the range T, heights 9,001 to 9,200,
   from that snapshot. The script adds T to the ranges of scripts/core_pass.py in the driver's
   process.
2. snapshot_range.py runs heights 9,001 to 9,200 from the snapshot at 9,000, with two blocks in
   each changed-snapshot case. The later cases reuse the pass of the first.

Step 7 of snapshot_range.py also runs alone, with stand-ins that change the responses to the
changed synthetic snapshots, and with one that declines every request.
"""

import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import core_pass  # noqa: E402
import test_core_pass  # noqa: E402

WRAPPER = SCRIPTS / "test_compare_core.py"
LABEL = "dogelib-oracle/1-third-stub"
START, END = 9000, 9200

FAILURES = []


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)
        print(f"FAIL {message}", flush=True)


def program(tmp: pathlib.Path, mode: str, oracle: str) -> str:
    """The stand-in third program of the wrapper, in mode `mode`."""
    path = tmp / f"third-{mode}"
    path.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I "{WRAPPER}" --wrap {mode} third "{oracle}" "$@"\n')
    path.chmod(0o755)
    return str(path)


def run(command: list[str], summary: pathlib.Path, ops: str, third: str, timeout: float = 1800):
    """Run a driver in third mode; return the process and its third-program summary."""
    started = time.monotonic()
    result = subprocess.run([*command, "--third", third, "--third-format", LABEL, "--third-ops", ops,
                             "--third-summary", str(summary)],
                            capture_output=True, text=True, timeout=timeout, env={**os.environ, "THIRD_STUB_OPS": ops})
    document = json.loads(summary.read_text()) if summary.exists() else None
    print(f"     {summary.stem}: {time.monotonic() - started:.0f} s", flush=True)
    return result, document


def tail(result) -> str:
    return (result.stdout[-1500:] + result.stderr[-800:]).replace("\n", " | ")


def expect(result, document, status: int, code: str | None, third_status: str) -> str | None:
    """The first difference from the expected exit status, failure code and summary status."""
    if result.returncode != status:
        return f"exit status {result.returncode}, expected {status}: {tail(result)}"
    if document is None:
        return f"no summary: {tail(result)}"
    if document["status"] != third_status:
        return f"summary status {document['status']}, expected {third_status}: {document.get('failures')}"
    codes = {f["code"] for f in document.get("failures", [])}
    if code is not None and code not in codes:
        return f"failure codes {sorted(codes)}, expected {code}"
    if code is None and codes:
        return f"unexpected failures {document['failures']}"
    return None


def row(document: dict, op: str, phase: str) -> dict:
    """The counts of one operation and phase of a summary."""
    return document["operations"].get(op, {}).get("phases", {}).get(phase, {})


def properties(document: dict, name: str) -> list:
    return [(p["state"], p["count"]) for p in document["properties"] if p["name"] == name]


def case(name: str, problem: str | None) -> None:
    check(problem is None, f"{name}: {problem}")
    if problem is None:
        print(f"ok   {name}", flush=True)


def range_cases(tmp: pathlib.Path, oracle: str, harness: pathlib.Path, blocks: pathlib.Path) -> None:
    """run_range.py on the range T from a Core pass to 9,200."""
    import run_range
    state_dir = tmp / "pass"
    core_pass.core_pass(harness=str(harness / "core-oracle-trap"), state_dir=state_dir, last=END,
                        local_fixtures=[str(blocks.parent)], cache_mb=1, max_blocks=2500,
                        max_bytes=4_000_000_000, min_free=0, stop_after=None, log=lambda text: None,
                        extra_snapshots=(START,), extra_digests=(END,))
    fixture, hashes = tmp / "fixture-T", tmp / "hashes"
    test_core_pass.range_fixture(blocks, START + 1, END, fixture)
    # The committed hash list of a real range; this run writes the one of T.
    core_pass.RANGES["T"] = (START, END)
    run_range.run_range("T", state_dir, fixture, tmp / "range-reference", oracle, str(harness / "core-oracle"),
                        write_hashes=True, cache_mb=1, log=lambda text: None, hashes=hashes)
    driver = ("import sys; sys.path.insert(0, sys.argv[1]); import core_pass; "
              f"core_pass.RANGES['T'] = ({START}, {END}); import run_range; sys.exit(run_range.main(sys.argv[2:]))")
    check_op, validate_op = "block.check", "block.validate"

    def one(name, mode, ops, status, code, third_status, test):
        out = tmp / f"range-{name.replace(' ', '-')}"
        result, document = run([sys.executable, "-I", "-c", driver, str(SCRIPTS), "--range", "T", "--pass", str(state_dir),
                                "--fixture", str(fixture), "--output", str(out), "--hashes", str(hashes),
                                "--cache-mb", "1", oracle, str(harness / "core-oracle")],
                               out.with_suffix(".json"), ops, program(tmp, mode, oracle))
        problem = expect(result, document, status, code, third_status)
        try:
            problem = problem or test(document)
        except (KeyError, TypeError) as error:
            problem = f"summary without {error!r}: {document}"
        case(f"run_range {name}", problem)

    checks = "checks of the pass"
    blocks_in_range = END - START
    one("pass", "none", f"{check_op},{validate_op}", 0, None, "complete",
        lambda d: None if (row(d, check_op, "block_check")["passed"] == blocks_in_range
                           and row(d, validate_op, "stream")["passed"] == 1
                           and properties(d, checks) == [("passed", 1)])
        else f"summary {d['operations']} {d['properties']}")
    one("wrong record", "validate_changes_digest", f"{check_op},{validate_op}", 1, "BLOCK_VALIDATE", "failed",
        lambda d: None if (row(d, validate_op, "stream")["failed"] == 1
                           and properties(d, checks)[0][0] == "unavailable")
        else f"summary {d['operations']} {d['properties']}")
    one("no block.validate", "none", check_op, 0, None, "partial",
        lambda d: None if (row(d, validate_op, "stream")["unsupported_operation"] == 1
                           and properties(d, checks)[0][0] == "unavailable")
        else f"summary {d['operations']} {d['properties']}")


def snapshot_cases(tmp: pathlib.Path, oracle: str, harness: pathlib.Path, fixture: pathlib.Path) -> None:
    """snapshot_range.py on heights 9,001 to 9,200 from the snapshot at 9,000."""
    validate_op = "block.validate"
    first = tmp / "snapshot-pass"

    def one(name, mode, ops, status, code, third_status, test):
        out = tmp / f"snapshot-{name.replace(' ', '-')}"
        if out != first:
            shutil.copytree(first, out)
        result, document = run([sys.executable, "-I", str(SCRIPTS / "snapshot_range.py"), "--start", str(START),
                                "--end", str(END), "--fault-blocks", "2", "--jobs", "2", "--reuse-pass",
                                "--output", str(out), oracle, str(harness / "core-oracle"), str(fixture)],
                               out.with_suffix(".json"), ops, program(tmp, mode, oracle))
        problem = expect(result, document, status, code, third_status)
        try:
            problem = problem or test(document)
        except (KeyError, TypeError) as error:
            problem = f"summary without {error!r}: {document}"
        case(f"snapshot_range {name}", problem)

    checks = "checks of the range"
    one("pass", "none", validate_op, 0, None, "complete",
        lambda d: None if (row(d, validate_op, "stream")["passed"] == 1
                           and row(d, validate_op, "twin")["passed"] > 0
                           and row(d, validate_op, "snapshot_faults")["passed"] > 0
                           and properties(d, checks) == [("passed", 1)])
        else f"summary {d['operations']} {d['properties']}")
    one("wrong record", "validate_changes_digest", validate_op, 1, "BLOCK_VALIDATE", "failed",
        lambda d: None if (row(d, validate_op, "stream")["failed"] == 1
                           and properties(d, checks)[0][0] == "unavailable")
        else f"summary {d['operations']} {d['properties']}")


def twin_cases(tmp: pathlib.Path, oracle: str, harness: pathlib.Path) -> None:
    """Step 7 of snapshot_range.py alone, in this process: the small requests with their coins in a
    snapshot, and the changed synthetic snapshots and requests. Each stand-in changes only the
    responses to the changed synthetic snapshots."""
    import argparse
    import children
    import snapshot_range
    import third_program
    os.environ["THIRD_STUB_OPS"] = "block.validate"

    def one(mode, failing, declined=False):
        parser = argparse.ArgumentParser()
        third_program.add_arguments(parser)
        args = parser.parse_args(["--third", program(tmp, mode, oracle), "--third-format", LABEL,
                                  "--third-ops", "block.validate", "--third-summary", str(tmp / f"twins-{mode}.json")])
        third = third_program.from_arguments(parser, args, "snapshot_range")
        with children.guard():
            third.handshake(120)
            twins, faults = snapshot_range.run_twins(oracle, str(harness / "core-oracle"), 600, lambda text: None, third)
        counts = third.coverage.row("block.validate", "twin")
        problem = None
        if declined:
            # Every request declined, also those whose expectation is a request error.
            if counts["unsupported_capability"] != twins + faults or counts["compared"] or third.failures:
                problem = f"declined requests: {counts}, {third.failures}"
        elif counts["compared"] != twins + faults:
            problem = f"{counts['compared']} compared of {twins + faults}: {counts}"
        elif failing and not (0 < counts["failed"] <= faults and counts["passed"] >= twins and third.failures):
            problem = f"the changed responses passed: {counts}, {third.failures}"
        elif not failing and (counts["failed"] or third.failures):
            problem = f"failures {third.failures}"
        case(f"snapshot twins {mode}", problem)

    one("none", False)
    # A changed end digest, and a response with only the start digest, fail.
    one("snapshot_fault_end", True)
    one("snapshot_fault_start_only", True)
    # A request error may have any message where the expectation is any request error.
    one("snapshot_fault_message", False)
    # A third program that declines every request: no pair is compared, and nothing fails.
    os.environ["THIRD_DECLINE_OPS"] = "block.validate"
    try:
        one("third_declines_all", False, declined=True)
    finally:
        del os.environ["THIRD_DECLINE_OPS"]


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    oracle = str(pathlib.Path(sys.argv[1]).resolve())
    harness = pathlib.Path(sys.argv[2]).resolve()
    fixture = pathlib.Path(sys.argv[3]).resolve()
    for path in (harness / "core-oracle", harness / "core-oracle-trap", fixture / "blocks.bin"):
        if not path.exists():
            print(f"error: {path} does not exist", file=sys.stderr)
            return 2
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as directory:
        tmp = pathlib.Path(directory)
        twin_cases(tmp, oracle, harness)
        range_cases(tmp, oracle, harness, fixture / "blocks.bin")
        snapshot_cases(tmp, oracle, harness, fixture)
    print(f"10 cases, {time.monotonic() - started:.0f} s")
    print(f"{len(FAILURES)} failures")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
