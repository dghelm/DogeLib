#!/usr/bin/env python3
"""Self-test of the campaign mode of scripts/core_coverage.py: each required input fails when it is missing.

Usage: python3 -I scripts/test_core_coverage.py

The test needs no build of Core or of the oracle. It plants a build directory with stand-in files, and
it sets the expected SHA-256 of src/validation.cpp to that of a planted source, so that each check after
it can run. A stand-in takes the place of gcov, and writes a made record of the planted source. The checks:

- The build checks: no coverage build, a stamp that does not name the pin, a stamp of another pin, another
  source and a notes file older than the source each fail, and the planted build passes them.
- The arguments: `--campaign` without `--`, `--` without `--campaign` and `--keep-counts` without
  `--campaign` fail. So do a reserved argument after `--`, and a search without `--seed`, `--cases` or
  `--signer`.
- The build of the mode: a build without `core-oracle-trap` fails, and `--keep-counts` without the
  counts and the list of runs of an earlier run fails.
- A search that exits with another status fails the mode with `FAIL CAMPAIGN`, and leaves no child.
- With a stand-in search: a search past its limit, a nonzero exit status, no summary line, no summary
  file and an exhausted run each give `FAIL CAMPAIGN`, within the limit and with no child left. Two
  summaries that differ give `FAIL COVERAGE_DIFFERS`. So do equal summaries with transcripts that differ in
  one line, with derived states of other snapshots, with a snapshot that its `state.json` does not
  describe, and with saved samples that differ in their content. So do two runs without any derived
  state, two runs that both lack the state of one of their ranges, and two reports that both lack a
  seed of `--ranges`. A search without `--ranges` passes without a derived state. Two equal runs pass,
  also with a saved sample in each run's own directory, and record the run in `runs.json`.
- The search runs a program in a session of its own, in its main thread or in a worker. At the limit of
  the mode and on SIGTERM to the mode, that program ends too.
- The counts: a run that fails after it added counts leaves the counts and the list of runs as it found
  them, and a later run adds only its own. A mark of a run that ended without its cleanup makes
  `--keep-counts` fail.
- gcov: a gcov past the limit fails within it, and SIGTERM during gcov ends the mode. Neither leaves gcov
  running. A record without the lines of a function, or without an executed line, fails the report.
- A summary fails when its run is exhausted, has another count of completed and selected cases, has no
  case, has a candidate or a saved failure, fails an exit condition, or is of another campaign.
- Two summaries differ in a count, a key of one alone, the version of the oracle and the state of the
  tree. They do not differ in `output`, `elapsed_seconds` or the version of the harness.
"""

import contextlib
import copy
import gzip
import hashlib
import io
import json
import os
import pathlib
import shutil
import signal
import sys
import tempfile
import threading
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


def made_source() -> list[str]:
    """A source of 3,300 lines that declares each function of section 3.2 at its line of RECORD."""
    lines = [f"// line {n}" for n in range(1, 3301)]
    for i, name in enumerate(core_coverage.FUNCTIONS):
        lines[100 + 10 * i - 1] = f"bool {name.split('::')[-1]}(int x)"
    return lines


def made_record(executed=True, empty=False) -> dict:
    """A gcov record of the made source. Each function spans six lines, and all but the last ran."""
    lines, functions = [], []
    for i, name in enumerate(core_coverage.FUNCTIONS):
        start = 100 + 10 * i
        functions.append({"demangled_name": f"{name}(int)", "start_line": start, "end_line": start + 5,
                          "execution_count": 1})
        if not empty:
            lines += [{"line_number": n, "count": int(executed and n < start + 5),
                       "branches": [{"count": int(executed)}, {"count": 0}]} for n in range(start, start + 6)]
    return {"file": "/planted/src/validation.cpp", "lines": lines, "functions": functions}


def plant(directory: pathlib.Path) -> pathlib.Path:
    """A build directory that passes the build checks, with the planted source as the pin's."""
    build = directory / "build"
    (build / "coverage").mkdir(parents=True)
    (build / "core" / "src").mkdir(parents=True)
    source = build / "core" / "src" / "validation.cpp"
    source.write_text("\n".join(made_source()) + "\n")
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
            ("another pin", lambda b: (b / "core.stamp").write_text(f"pin {'0' * 40}\n"), "REVISION"),
            ("a pin with more", lambda b: (b / "core.stamp").write_text(f"pin {core_coverage.PIN}0\n"), "REVISION"),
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
    # The stand-in programs exit with status 9, so campaign.py refuses them, and the mode fails. campaign.py
    # requires its output under build/campaign, so the runs go to a new directory there.
    build = plant(directory / "search")
    (build / "coverage" / "core_validation.gcda").write_text("old counts")
    (ROOT / "build" / "campaign").mkdir(parents=True, exist_ok=True)
    saved, cc.BASE = cc.BASE, pathlib.Path(tempfile.mkdtemp(prefix="core-coverage-test-", dir=ROOT / "build" / "campaign"))
    try:
        status, text = main_of(["--campaign", "--output", str(directory / "o3"), str(build / "core-oracle"), str(build),
                                "--", "--signer", str(build / "core-oracle"), "--seed", "1", "--cases", "1"])
    finally:
        shutil.rmtree(cc.BASE)
        cc.BASE = saved
    check(status == 1 and "FAIL CAMPAIGN" in text, f"a failed search: status {status}, {text.strip()}")
    check(not (build / "coverage" / "core_validation.gcda").exists(), "the mode kept the counts of an earlier run")
    check(not children.CHILDREN, f"children remain: {children.CHILDREN}")


# A stand-in of campaign.py. Its mode comes from the environment. It writes the summary of the test, a
# transcript, a derived state and, for the coverage build, counts that name its seed.
STAND_IN = """import hashlib, json, os, pathlib, sys, time
mode, where = os.environ['STAND_IN_MODE'], pathlib.Path(os.environ['STAND_IN_DIR'])
argv = sys.argv
harness = pathlib.Path(argv[-1])
coverage = harness.name == 'core-oracle-coverage'
value = lambda name: argv[argv.index(name) + 1]
seed, output, derived = int(value('--seed')), pathlib.Path(value('--output')), pathlib.Path(value('--derived'))
summary = json.loads((where / 'good.json').read_text())
summary['seed'] = seed
if mode in ('nested', 'nested-worker'):
    sys.path.insert(0, os.environ['STAND_IN_SCRIPTS'])
    import children, concurrent.futures
    def nested():
        child = children.spawn(['sleep', '60'])
        (where / 'nested.pid').write_text(str(child.pid))
        children.wait(child)
    with children.guard():
        if mode == 'nested':
            nested()
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
                children.results([pool.submit(nested)])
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
if coverage:
    with (harness.parent / 'coverage' / 'core_validation.gcda').open('a') as counts:
        counts.write(f'seed {seed}\\n')
if mode == 'differ' and coverage:
    summary['counts']['pass_count'] = 2
out = output / f'run-{seed}'
out.mkdir(parents=True, exist_ok=True)
summary['output'] = str(out)
lines = [{'case': i, 'core': 'c', 'oracle': 'o'} for i in range(summary['completed'])]
if mode == 'transcript' and coverage:
    lines[1]['core'] = 'other'
(out / 'transcript.jsonl').write_text(''.join(json.dumps(l, sort_keys=True) + '\\n' for l in lines))
ranges = argv[argv.index('--ranges') + 1:argv.index('--ranges') + 3] if '--ranges' in argv else []
ranges = [r for r in ranges if not r.startswith('-')]
heights = {'short': 10000, 'D': 1034384}
summary['report']['derived_seeds'] = [f'{r}@{heights[r]}' for r in ranges if not (mode == 'seeds' and r == 'D')]
for r in ranges:
    if mode == 'no-states' or (mode == 'missing-D' and r == 'D'):
        continue
    data = b'other coins' if mode == 'state' and coverage and r == 'short' else f'coins of {r}'.encode()
    snapshot = derived / r / f'coins-{heights[r] - 1}.bin'
    (derived / r / str(heights[r])).mkdir(parents=True, exist_ok=True)
    snapshot.write_bytes(data)
    state = {'range': r, 'height': heights[r], 'snapshot': {'file': str(snapshot), 'bytes': len(data),
             'sha256': hashlib.sha256(data).hexdigest(), 'set_digest_hex': hashlib.sha256(b'set' + data).hexdigest()}}
    if mode == 'lie' and coverage and r == 'short':
        snapshot.write_bytes(b'coins, changed')
    (derived / r / str(heights[r]) / 'state.json').write_text(json.dumps(state))
if mode.startswith('sample'):
    sample = out / 'samples' / 'unsupported' / 'a.json'
    sample.parent.mkdir(parents=True)
    detail = 'other' if mode == 'sample-differs' and coverage else 'unsupported'
    sample.write_text(json.dumps({'requests': [{'coins_file': str(derived / 'short' / 'coins-9999.bin')}],
                                  'replay': f'campaign.py replay {sample} oracle {harness}',
                                  'detail': {'message': detail},
                                  'revisions': {'versions': {'core': harness.name, 'lean': 'l'}}}))
    summary['report']['outcomes'] = {'samples': {'unsupported': [str(sample)]}}
(out / 'summary.json').write_text(json.dumps(summary))
print(json.dumps({'output': str(out)}))
"""

# A stand-in of gcov: it writes the made record, or with GCOV_MODE=sleep it writes its PID and stalls.
GCOV_STAND_IN = """import gzip, json, os, pathlib, time
if os.environ.get('GCOV_MODE') == 'sleep':
    pathlib.Path(os.environ['GCOV_PID']).write_text(str(os.getpid()))
    time.sleep(60)
pathlib.Path('core_validation.gcov.json.gz').write_bytes(gzip.compress(pathlib.Path(os.environ['GCOV_RECORD']).read_bytes()))
"""

SEARCH = ["--signer", "s", "--seed", "7", "--cases", "3", "--ranges", "short", "D"]


def gone(pid: int, within: float = 5.0) -> bool:
    """Whether the process `pid` ends, or is a zombie, within `within` seconds."""
    end = time.monotonic() + within
    while time.monotonic() < end:
        try:
            state = pathlib.Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
        except (FileNotFoundError, ProcessLookupError):
            return True
        if state in ("Z", "X"):
            return True
        time.sleep(0.05)
    return False


@contextlib.contextmanager
def stand_ins(directory: pathlib.Path):
    """Put the stand-ins of the search and of gcov in place."""
    where = directory / "stand-in"
    where.mkdir(exist_ok=True)
    (where / "good.json").write_text(json.dumps(GOOD))
    (where / "record.json").write_text(json.dumps({"files": [made_record()]}))
    script, gcov = where / "campaign.py", where / "gcov.py"
    script.write_text(STAND_IN)
    gcov.write_text(GCOV_STAND_IN)
    saved = cc.CAMPAIGN, core_coverage.GCOV, cc.BASE
    cc.CAMPAIGN = [sys.executable, "-I", str(script)]
    cc.BASE = directory / "campaign"
    core_coverage.GCOV = [sys.executable, "-I", str(gcov)]
    os.environ.update(STAND_IN_DIR=str(where), STAND_IN_SCRIPTS=str(ROOT / "scripts"),
                      GCOV_RECORD=str(where / "record.json"))
    try:
        yield where
    finally:
        cc.CAMPAIGN, core_coverage.GCOV, cc.BASE = saved
        for key in ("STAND_IN_MODE", "STAND_IN_DIR", "STAND_IN_SCRIPTS", "GCOV_RECORD", "GCOV_MODE", "GCOV_PID"):
            os.environ.pop(key, None)


def campaign_of(build: pathlib.Path, output: pathlib.Path, mode: str, seed: int = 7, keep: bool = False,
                timeout: str = "5", search=None) -> tuple[int, str]:
    os.environ["STAND_IN_MODE"] = mode
    search = search or [*SEARCH[:3], str(seed), *SEARCH[4:]]
    return main_of(["--campaign", *(["--keep-counts"] if keep else []), "--timeout", timeout, "--output", str(output),
                    "oracle", str(build), "--", *search])


def stand_in_checks(directory: pathlib.Path):
    """The mode with a stand-in search: each way that a search can fail gives FAIL CAMPAIGN or FAIL
    COVERAGE_DIFFERS, and leaves no child. Two equal searches pass."""
    with stand_ins(directory):
        for mode, code in (("sleep", "FAIL CAMPAIGN"), ("status", "FAIL CAMPAIGN"), ("no-line", "FAIL CAMPAIGN"),
                           ("no-file", "FAIL CAMPAIGN"), ("exhausted", "FAIL CAMPAIGN"),
                           ("differ", "FAIL COVERAGE_DIFFERS"), ("transcript", "FAIL COVERAGE_DIFFERS"),
                           ("state", "FAIL COVERAGE_DIFFERS"), ("lie", "FAIL COVERAGE_DIFFERS"),
                           ("sample-differs", "FAIL COVERAGE_DIFFERS"), ("no-states", "FAIL COVERAGE_DIFFERS"),
                           ("missing-D", "FAIL COVERAGE_DIFFERS"), ("seeds", "FAIL COVERAGE_DIFFERS"),
                           ("sample", "PASS"), ("good", "PASS")):
            build = plant(directory / f"stand-in-{mode}")
            started = time.monotonic()
            status, text = campaign_of(build, directory / f"out-{mode}", mode, timeout="2")
            check(status == (0 if code == "PASS" else 1) and code in text,
                  f"stand-in {mode}: status {status}, {text.strip()}, not {code}")
            check(time.monotonic() - started < 10, f"stand-in {mode} took {time.monotonic() - started:.1f} s")
            check(not children.CHILDREN, f"stand-in {mode}: children remain")
            if code == "PASS" and status == 0:
                runs = json.loads((build / "coverage" / "runs.json").read_text())
                check(len(runs) == 1 and runs[0]["seed"] == 7 and runs[0]["arguments"] == SEARCH,
                      f"the list of runs is {runs}")
                report = json.loads((directory / f"out-{mode}" / "report.json").read_text())
                check(report["functions"][0]["lines_executed"] == 5, f"the report is {report['functions'][0]}")
                check(not (build / "coverage" / cc.INCOMPLETE).exists(), "a run that passed leaves its mark")
        # A search without --ranges requires no derived state, and passes without one.
        build = plant(directory / "no-ranges")
        no_ranges = SEARCH[:6]
        status, text = campaign_of(build, directory / "out-no-ranges", "good", search=no_ranges)
        check(status == 0 and "PASS" in text, f"a search without --ranges: status {status}, {text.strip()}")
        # The differences that each mode must find.
        for mode, words in (("transcript", "transcripts differ at line 2, case 1, in core"),
                            ("state", "derived state short/10000 differs in /snapshot/"),
                            ("lie", "is not the one that its state.json gives"),
                            ("sample-differs", "a sample of unsupported differs in /detail/message"),
                            ("no-states", "the derived states lack ['D@1034384', 'short@10000']"),
                            ("missing-D", "the derived states lack ['D@1034384']"),
                            ("seeds", "the report names the derived seeds ['short@10000']")):
            build = plant(directory / f"words-{mode}")
            status, text = campaign_of(build, directory / f"words-out-{mode}", mode)
            check(words in text, f"stand-in {mode}: {text.strip()} lacks {words!r}")


def nested_checks(directory: pathlib.Path):
    """A program that the search starts in a session of its own ends at the limit of the mode and on
    SIGTERM to the mode, from the main thread of the search and from a worker."""
    with stand_ins(directory) as where:
        for mode in ("nested", "nested-worker"):
            for how in ("limit", "signal"):
                pid_file = where / "nested.pid"
                pid_file.unlink(missing_ok=True)
                build = plant(directory / f"{mode}-{how}")
                timer = None
                if how == "signal":
                    def send():
                        end = time.monotonic() + 10
                        while not pid_file.exists() and time.monotonic() < end:
                            time.sleep(0.02)
                        time.sleep(0.2)
                        os.kill(os.getpid(), signal.SIGTERM)
                    timer = threading.Thread(target=send)
                    timer.start()
                started = time.monotonic()
                children.reset()
                status, text = campaign_of(build, directory / f"out-{mode}-{how}", mode,
                                           timeout="3" if how == "limit" else "30")
                if timer:
                    timer.join()
                children.reset()
                name = f"{mode}, {how}"
                want = 1 if how == "limit" else 128 + signal.SIGTERM
                check(status == want, f"{name}: status {status}, not {want}: {text.strip()}")
                check(time.monotonic() - started < 15, f"{name}: took {time.monotonic() - started:.1f} s")
                check(pid_file.exists(), f"{name}: the nested program did not start")
                if pid_file.exists():
                    pid = int(pid_file.read_text())
                    alive = not gone(pid)
                    check(not alive, f"{name}: the nested program {pid} survived")
                    if alive:
                        os.kill(pid, signal.SIGKILL)
                check(not children.CHILDREN, f"{name}: children remain")
                check(not (build / "coverage" / cc.INCOMPLETE).exists(), f"{name}: the mark remains")


def counts_checks(directory: pathlib.Path):
    """A failed run restores the counts and the list of runs, and a mark of an interrupted run stops
    --keep-counts."""
    with stand_ins(directory):
        build = plant(directory / "counts")
        counts = build / "coverage" / "core_validation.gcda"
        output = directory / "counts-out"
        status, text = campaign_of(build, output / "1", "good", seed=1)
        check(status == 0 and counts.read_text() == "seed 1\n", f"seed 1: status {status}, {text.strip()}")
        status, text = campaign_of(build, output / "2", "differ", seed=2, keep=True)
        check(status == 1 and "COVERAGE_DIFFERS" in text, f"seed 2: status {status}, {text.strip()}")
        check(counts.read_text() == "seed 1\n", f"the failed seed 2 left the counts {counts.read_text()!r}")
        check(not (build / "coverage" / cc.INCOMPLETE).exists(), "the failed seed 2 left its mark")
        status, text = campaign_of(build, output / "3", "good", seed=3, keep=True)
        runs = json.loads((build / "coverage" / cc.RUNS).read_text())
        check(status == 0 and [r["seed"] for r in runs] == [1, 3] and counts.read_text() == "seed 1\nseed 3\n",
              f"seed 3: status {status}, runs {runs}, counts {counts.read_text()!r}")
        # gcov fails after the search added its counts.
        os.environ["GCOV_MODE"] = "sleep"
        os.environ["GCOV_PID"] = str(directory / "gcov.pid")
        try:
            status, text = campaign_of(build, output / "4", "good", seed=4, keep=True, timeout="2")
        finally:
            os.environ.pop("GCOV_MODE")
        check(status == 1 and "FAIL GCOV" in text, f"seed 4, gcov past the limit: status {status}, {text.strip()}")
        check(counts.read_text() == "seed 1\nseed 3\n", f"the failed seed 4 left the counts {counts.read_text()!r}")
        check([r["seed"] for r in json.loads((build / "coverage" / cc.RUNS).read_text())] == [1, 3],
              "the failed seed 4 changed the list of runs")
        # A run that ended without its cleanup leaves the mark.
        (build / "coverage" / cc.INCOMPLETE).write_text("killed")
        status, text = campaign_of(build, output / "5", "good", seed=5, keep=True)
        check(status == 1 and "FAIL GCOV" in text and "without its cleanup" in text,
              f"--keep-counts after an interrupted run: status {status}, {text.strip()}")
        check(counts.read_text() == "seed 1\nseed 3\n", "the refused run changed the counts")
        status, text = campaign_of(build, output / "6", "good", seed=6)
        check(status == 0 and counts.read_text() == "seed 6\n", f"a new start after the mark: {text.strip()}")


def gcov_checks(directory: pathlib.Path):
    """gcov past its limit and SIGTERM during gcov each end gcov, and the report needs a measurement."""
    with stand_ins(directory):
        build = plant(directory / "gcov")
        (build / "coverage" / "core_validation.gcda").write_text("counts")
        pid_file = directory / "gcov.pid"
        os.environ.update(GCOV_MODE="sleep", GCOV_PID=str(pid_file))
        for how in ("limit", "signal"):
            pid_file.unlink(missing_ok=True)
            out = directory / f"gcov-{how}"
            out.mkdir()
            timer = None
            if how == "signal":
                def send():
                    end = time.monotonic() + 10
                    while not pid_file.exists() and time.monotonic() < end:
                        time.sleep(0.02)
                    os.kill(os.getpid(), signal.SIGTERM)
                timer = threading.Thread(target=send)
                timer.start()
            children.reset()
            started = time.monotonic()
            result = None
            try:
                with children.guard():
                    core_coverage.gcov(build, out, 1 if how == "limit" else 30)
            except core_coverage.RunError as error:
                result = error.code
            except children.Stopped:
                result = "stopped"
            if timer:
                timer.join()
            children.reset()
            want = "GCOV" if how == "limit" else "stopped"
            check(result == want, f"gcov, {how}: {result}, not {want}")
            check(time.monotonic() - started < 10, f"gcov, {how}: took {time.monotonic() - started:.1f} s")
            check(pid_file.exists() and gone(int(pid_file.read_text())), f"gcov, {how}: gcov survived")
        os.environ.pop("GCOV_MODE")
    source = made_source()
    check(core_coverage.report(made_record(), source)["functions"][0]["lines_executed"] == 5,
          "the made record fails the report")
    one = made_record(executed=False)
    one["lines"][0]["count"] = 1
    check(sum(f["lines_executed"] for f in core_coverage.report(one, source)["functions"]) == 1,
          "a record with one executed line fails the report")
    for name, record in (("no line of any function", made_record(empty=True)),
                         ("no executed line", made_record(executed=False))):
        try:
            core_coverage.report(record, source)
            FAILURES.append(f"a record with {name} passes the report")
        except core_coverage.RunError as error:
            check(error.code == "GCOV", f"a record with {name}: {error.code}")
    record = made_record()
    record["lines"] = [line for line in record["lines"] if not 100 <= line["line_number"] <= 105]
    try:
        core_coverage.report(record, source)
        FAILURES.append("a record without the lines of CheckTransaction passes the report")
    except core_coverage.RunError as error:
        check(error.code == "GCOV" and "CheckTransaction" in str(error), f"no lines of a function: {error}")


GOOD = {"campaign": "rejection", "seed": 7, "selected": 3, "completed": 3, "exhausted": False, "failures": 0,
        "saved": [], "output": "build/campaign/x/run-7-1", "elapsed_seconds": 1.5,
        "counts": {"verdict": 0, "pass_count": 3},
        "revisions": {"dogelib": "abc", "dirty": False, "versions": {"lean": {"stdout": "l"}, "core": {"stdout": "t"}}},
        "report": {"exit": {"pass": True}, "sites": {"high-hash@2934": {"directed": 1}},
                   "outcomes": {"samples": {"unsupported": []}}}}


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
        print("ok search: a timeout, an exit status, a missing summary, an exhausted run, and summaries, "
              "transcripts, derived states and samples that differ each fail, and two equal runs pass")
        nested_checks(directory)
        print("ok nested: a program of the search in a session of its own ends at the limit and on a signal")
        counts_checks(directory)
        print("ok counts: a failed run leaves the counts as it found them, and an interrupted run stops --keep-counts")
        gcov_checks(directory)
        print("ok gcov: the limit and a signal end gcov, and the report needs a measurement")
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
