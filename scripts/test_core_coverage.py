#!/usr/bin/env python3
"""Self-test of the campaign mode of scripts/core_coverage.py: each required input fails when it is missing.

Usage: python3 -I scripts/test_core_coverage.py

The test needs no build of Core or of the oracle. It plants a build directory with stand-in files, and
it sets the expected SHA-256 of src/validation.cpp to that of a planted source, so that each check after
it can run. The checks:

- The build checks: no coverage build, a stamp that does not name the pin, another source and a notes
  file older than the source each fail, and the planted build passes them.
- The arguments: `--campaign` without `--`, `--` without `--campaign` and `--keep-counts` without
  `--campaign` fail. So do a reserved argument after `--`, and a search without `--seed`, `--cases` or
  `--signer`.
- The build of the mode: a build without `core-oracle-trap` fails, and `--keep-counts` without the
  counts and the list of runs of an earlier run fails.
- A search that exits with another status fails the mode with `FAIL CAMPAIGN`, and leaves no child.
- With a stand-in search: a search past its limit, a nonzero exit status, no summary line, no summary
  file and an exhausted run each give `FAIL CAMPAIGN`, within the limit and with no child left. Two
  summaries that differ give `FAIL COVERAGE_DIFFERS`. Two equal summaries record the run in `runs.json`
  and reach gcov, which fails on the planted build, because it has no counts.
- A summary fails when its run is exhausted, has another count of completed and selected cases, has no
  case, has a candidate or a saved failure, fails an exit condition, or is of another campaign.
- Two summaries differ in a count, a key of one alone, the version of the oracle and the state of the
  tree. They do not differ in `output`, `elapsed_seconds` or the version of the harness.
"""

import contextlib
import copy
import hashlib
import io
import os
import pathlib
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import campaign_coverage as cc
import children
import core_coverage

FAILURES = []


def check(condition, detail):
    if not condition:
        FAILURES.append(detail)


def plant(directory: pathlib.Path) -> pathlib.Path:
    """A build directory that passes the build checks, with the planted source as the pin's."""
    build = directory / "build"
    (build / "coverage").mkdir(parents=True)
    (build / "core" / "src").mkdir(parents=True)
    source = build / "core" / "src" / "validation.cpp"
    source.write_text("// a planted source\n")
    core_coverage.VALIDATION_SHA256 = hashlib.sha256(source.read_bytes()).hexdigest()
    (build / "core.stamp").write_text(f"pin {core_coverage.PIN}\n")
    for name in ("core-oracle", "core-oracle-coverage", "core-oracle-trap"):
        (build / name).write_text("#!/bin/sh\nexit 9\n")
        (build / name).chmod(0o755)
    notes = build / "coverage" / "core_validation.gcno"
    notes.write_text("notes")
    os.utime(source, (1, 1))
    return build


def main_of(arguments: list[str]) -> tuple[int, str]:
    """Run core_coverage.main with `arguments`, and return its status and its standard output."""
    saved = sys.argv
    out = io.StringIO()
    try:
        sys.argv = ["core_coverage.py", *arguments]
        with contextlib.redirect_stdout(out):
            status = core_coverage.main()
    finally:
        sys.argv = saved
    return status, out.getvalue()


def build_checks(directory: pathlib.Path):
    build = plant(directory / "checks")
    check(core_coverage.check_build(build) is None, "the planted build fails the build checks")
    for name, change, code in (
            ("no coverage build", lambda b: (b / "core-oracle-coverage").unlink(), "BUILD"),
            ("no notes file", lambda b: (b / "coverage" / "core_validation.gcno").unlink(), "BUILD"),
            ("a revision stamp", lambda b: (b / "core.stamp").write_text("revision 1234\n"), "REVISION"),
            ("an empty stamp", lambda b: (b / "core.stamp").write_text(""), "REVISION"),
            ("no stamp", lambda b: (b / "core.stamp").unlink(), "REVISION"),
            ("another source", lambda b: (b / "core" / "src" / "validation.cpp").write_text("// other\n"), "REVISION"),
            ("old notes", lambda b: os.utime(b / "coverage" / "core_validation.gcno", (0, 0)), "REVISION")):
        planted = plant(directory / name.replace(" ", "-"))
        change(planted)
        result = core_coverage.check_build(planted)
        check(result is not None and result[0] == code, f"{name}: {result}, not {code}")


def argument_checks(directory: pathlib.Path):
    build = plant(directory / "arguments")
    out = str(directory / "out")
    search = ["--signer", "s", "--seed", "1", "--cases", "1"]
    for name, arguments in (
            ("--campaign without --", ["--campaign", "--output", out, "oracle", str(build)]),
            ("-- without --campaign", ["--output", out, "oracle", str(build), "--", *search]),
            ("--keep-counts without --campaign", ["--keep-counts", "--output", out, "oracle", str(build)])):
        status, text = main_of(arguments)
        check(status == 1 and "FAIL ARGUMENTS" in text, f"{name}: status {status}, {text.strip()}")
    for reserved in ("--campaign", "--derived", "--output=x"):
        check(cc.check_arguments([*search, reserved]) is not None, f"{reserved} after -- passes")
    for required in ("--seed", "--cases", "--signer"):
        i = search.index(required)
        reason = cc.check_arguments(search[:i] + search[i + 2:])
        check(reason is not None and required in reason, f"a search without {required}: {reason}")
    check(cc.check_arguments(search) is None, "a complete search fails the argument check")
    check(cc.check_arguments([*search[:4], "--cases=3"]) is None, "--cases=N fails the argument check")


def mode_checks(directory: pathlib.Path):
    search = ["--signer", "s", "--seed", "1", "--cases", "1"]
    build = plant(directory / "no-trap")
    (build / "core-oracle-trap").unlink()
    status, text = main_of(["--campaign", "--output", str(directory / "o1"), "oracle", str(build), "--", *search])
    check(status == 1 and "FAIL BUILD" in text, f"no core-oracle-trap: status {status}, {text.strip()}")
    for name, keep in (("no counts", ["runs.json"]), ("no list of runs", ["core_validation.gcda"]), ("neither", [])):
        build = plant(directory / f"keep-{name.replace(' ', '-')}")
        for f in keep:
            (build / "coverage" / f).write_text("[]")
        status, text = main_of(["--campaign", "--keep-counts", "--output", str(directory / "o2"), "oracle", str(build),
                                "--", *search])
        check(status == 1 and "FAIL GCOV" in text, f"--keep-counts with {name}: status {status}, {text.strip()}")
    # The stand-in programs exit with status 9, so campaign.py refuses them, and the mode fails.
    build = plant(directory / "search")
    (build / "coverage" / "core_validation.gcda").write_text("old counts")
    status, text = main_of(["--campaign", "--output", str(directory / "o3"), str(build / "core-oracle"), str(build),
                            "--", "--signer", str(build / "core-oracle"), "--seed", "1", "--cases", "1"])
    check(status == 1 and "FAIL CAMPAIGN" in text, f"a failed search: status {status}, {text.strip()}")
    check(not (build / "coverage" / "core_validation.gcda").exists(), "the mode kept the counts of an earlier run")
    check(not children.CHILDREN, f"children remain: {children.CHILDREN}")


# A stand-in of campaign.py. Its mode comes from the environment, and it writes the summary of the test.
STAND_IN = """import json, os, pathlib, sys, time
mode, where = os.environ['STAND_IN_MODE'], pathlib.Path(os.environ['STAND_IN_DIR'])
harness = pathlib.Path(sys.argv[-1]).name
summary = json.loads((where / 'good.json').read_text())
if mode == 'sleep':
    time.sleep(60)
if mode == 'status':
    sys.exit(1)
if mode == 'no-line':
    sys.exit(0)
if mode == 'no-file':
    print(json.dumps({'output': str(where / 'absent')}))
    sys.exit(0)
if mode == 'exhausted':
    summary['exhausted'] = True
if mode == 'differ' and harness == 'core-oracle-coverage':
    summary['counts']['pass_count'] = 2
out = where / harness
out.mkdir(exist_ok=True)
(out / 'summary.json').write_text(json.dumps(summary))
print(json.dumps({'output': str(out)}))
"""


def stand_in_checks(directory: pathlib.Path):
    """The mode with a stand-in search: each way that a search can fail gives FAIL CAMPAIGN or FAIL
    COVERAGE_DIFFERS, and leaves no child. Two equal searches reach gcov."""
    import json
    where = directory / "stand-in"
    where.mkdir()
    (where / "good.json").write_text(json.dumps(GOOD))
    script = where / "campaign.py"
    script.write_text(STAND_IN)
    saved = cc.CAMPAIGN
    cc.CAMPAIGN = [sys.executable, "-I", str(script)]
    search = ["--signer", "s", "--seed", "7", "--cases", "3"]
    try:
        for mode, code in (("sleep", "FAIL CAMPAIGN"), ("status", "FAIL CAMPAIGN"), ("no-line", "FAIL CAMPAIGN"),
                           ("no-file", "FAIL CAMPAIGN"), ("exhausted", "FAIL CAMPAIGN"),
                           ("differ", "FAIL COVERAGE_DIFFERS"), ("good", "FAIL GCOV")):
            build = plant(directory / f"stand-in-{mode}")
            os.environ.update(STAND_IN_MODE=mode, STAND_IN_DIR=str(where))
            started = time.monotonic()
            status, text = main_of(["--campaign", "--timeout", "2", "--output", str(directory / f"out-{mode}"),
                                    "oracle", str(build), "--", *search])
            check(status == 1 and code in text, f"stand-in {mode}: status {status}, {text.strip()}, not {code}")
            check(time.monotonic() - started < 10, f"stand-in {mode} took {time.monotonic() - started:.1f} s")
            check(not children.CHILDREN, f"stand-in {mode}: children remain")
            if mode == "good":
                runs = json.loads((build / "coverage" / "runs.json").read_text())
                check(len(runs) == 1 and runs[0]["seed"] == 7 and runs[0]["arguments"] == search,
                      f"the list of runs is {runs}")
    finally:
        cc.CAMPAIGN = saved
        for key in ("STAND_IN_MODE", "STAND_IN_DIR"):
            os.environ.pop(key, None)


GOOD = {"campaign": "rejection", "seed": 7, "selected": 3, "completed": 3, "exhausted": False, "failures": 0,
        "saved": [], "output": "build/campaign/x/run-7-1", "elapsed_seconds": 1.5,
        "counts": {"verdict": 0, "pass_count": 3},
        "revisions": {"dogelib": "abc", "dirty": False, "versions": {"lean": {"stdout": "l"}, "core": {"stdout": "t"}}},
        "report": {"exit": {"pass": True}, "sites": {"high-hash@2934": {"directed": 1}}}}


def summary_checks():
    check(cc.summary_fault(GOOD) is None, f"a complete summary fails: {cc.summary_fault(GOOD)}")
    for name, change in (
            ("exhausted", lambda s: s.update(exhausted=True)),
            ("no exhausted key", lambda s: s.pop("exhausted")),
            ("fewer completed", lambda s: s.update(completed=2)),
            ("no case", lambda s: s.update(completed=0, selected=0)),
            ("a candidate", lambda s: s.update(failures=1)),
            ("a saved failure", lambda s: s.update(saved=["f.json"])),
            ("a failed exit condition", lambda s: s["report"]["exit"].update({"pass": False})),
            ("no exit", lambda s: s["report"].pop("exit")),
            ("another campaign", lambda s: s.update(campaign="generated"))):
        s = copy.deepcopy(GOOD)
        change(s)
        check(cc.summary_fault(s) is not None, f"a summary with {name} passes")


def difference_checks():
    other = copy.deepcopy(GOOD)
    other.update(output="build/campaign/y/run-7-2", elapsed_seconds=9.0)
    other["revisions"]["versions"]["core"] = {"stdout": "coverage"}
    check(cc.differences(GOOD, other) == [], f"equal runs differ: {cc.differences(GOOD, other)}")
    for name, change, path in (
            ("a count", lambda s: s["counts"].update(verdict=1), "/counts/verdict"),
            ("a site count", lambda s: s["report"]["sites"]["high-hash@2934"].update(directed=2),
             "/report/sites/high-hash@2934/directed"),
            ("a key of one alone", lambda s: s["report"].update(flags={}), "/report/flags"),
            ("the oracle version", lambda s: s["revisions"]["versions"]["lean"].update(stdout="m"),
             "/revisions/versions/lean/stdout"),
            ("the tree", lambda s: s["revisions"].update(dirty=True), "/revisions/dirty"),
            ("a type", lambda s: s.update(completed="3"), "/completed")):
        s = copy.deepcopy(other)
        change(s)
        check(path in cc.differences(GOOD, s), f"{name}: {cc.differences(GOOD, s)} lacks {path}")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="core-coverage-test-") as tmp:
        directory = pathlib.Path(tmp)
        build_checks(directory)
        print("ok build: each missing or stale input of the coverage build fails")
        argument_checks(directory)
        print("ok arguments: each misplaced or missing argument of the mode fails")
        mode_checks(directory)
        print("ok mode: no trap build, --keep-counts without earlier counts and a failed search each fail")
        stand_in_checks(directory)
        print("ok search: a timeout, an exit status, a missing summary, an exhausted run and two different "
              "summaries each fail, and two equal runs reach gcov")
    summary_checks()
    print("ok summary: an incomplete run, a candidate and a failed exit condition fail")
    difference_checks()
    print("ok differences: each changed field fails, and only the output, the time and the harness version may differ")
    for failure in FAILURES:
        print("FAIL", failure)
    print("PASS" if not FAILURES else f"{len(FAILURES)} failures")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
