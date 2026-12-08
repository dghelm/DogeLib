"""The rejection search under the coverage build: `scripts/core_coverage.py --campaign`.

Design record 0013, section 9.2, measures the lines of Core that a run of the search executes, on the CI
seed and on one fresh seed. The coverage build is a measurement tool, and no verdict comes from it
(section 14). So this mode runs the same search twice, with the same arguments:

1. `campaign.py run --campaign rejection` with `core-oracle-trap`, the harness of the search.
2. The same command with `core-oracle-coverage`, which adds its counts to `<build>/coverage`.

Each run derives its own states, in a new directory of its own under the output. Each must exit with
status 0: every case completed, no candidate, and every exit condition of the report met. Then the two runs
must be equal, with the paths of each run, of its derived states and of its harness replaced by names:

- the summaries, in every field except `output`, `elapsed_seconds` and the version of the harness;
- the transcripts, which give for each completed case, in order, the SHA-256 of the requests and of the
  responses of both programs, of the twins too;
- each saved sample of an exclusion, except in the version of the harness;
- the derived states: the same states, each `state.json` equal, and each snapshot with the size and the
  SHA-256 that its `state.json` gives. Each run must derive the state of each height of
  `derive_states.HEIGHTS` in each range of `--ranges`, no other, and its report must name exactly those
  seeds. A search without `--ranges` must derive none.

A difference fails with `FAIL COVERAGE_DIFFERS`. Then gcov reads the counts, as in the request mode.
`--timeout` bounds the whole mode: each search and gcov get the time that is left. At the limit or on
a signal, the search first gets SIGTERM, so that it can stop the programs that it started in sessions of
their own, and SIGKILL after GRACE seconds.

Without `--keep-counts` the mode first removes the counts of earlier runs. With it, the mode requires the
counts and the list of runs that made them, and adds this run to both. So two runs give the union of their
lines. `<build>/coverage/runs.json` lists the runs whose counts the counts file holds, and the report names
them. The mode writes the list only after the report. On every failure it restores the counts and the list
that it found. While it runs, the file `incomplete` marks the counts as unknown, and a run that ends
without its cleanup, such as one that gets SIGKILL, leaves it. `--keep-counts` refuses counts with that
mark.
"""

import json
import pathlib
import shutil
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import children

# The arguments that this mode sets itself, so the arguments after `--` must not set them.
RESERVED = ("--campaign", "--derived", "--output")
# The fields of a summary that differ between two correct runs of one search with two harness builds.
UNCOMPARED = ("output", "elapsed_seconds", "revisions")
RUNS = "runs.json"
# The mark of counts that a run may have changed without its cleanup.
INCOMPLETE = "incomplete"
# The seconds between SIGTERM and SIGKILL to the search, so that it can stop its own children.
GRACE = 5.0
# The search. The self-test puts a stand-in in its place.
CAMPAIGN = [sys.executable, "-I", str(ROOT / "scripts/campaign.py")]
# The directory of the runs of the search, which campaign.py requires under build/campaign. The self-test
# puts a directory of its own in its place.
BASE = ROOT / "build/campaign/coverage"


def fail(code: str, message: str) -> int:
    print(f"FAIL {code} {message}")
    return 1


def check_arguments(arguments: list[str]) -> str | None:
    """The reason that the arguments of the search are not acceptable, or None. The mode sets the campaign
    and the directories, and the search needs a seed, a number of cases and the signer. `campaign.py`
    refuses a program given after `--`, because the mode gives both programs."""
    for argument in arguments:
        if argument.split("=")[0] in RESERVED:
            return f"{argument.split('=')[0]} is set by --campaign"
    for required in ("--seed", "--cases", "--signer"):
        if not any(a.split("=")[0] == required for a in arguments):
            return f"the search needs {required}"
    return None


def differences(trap: dict, counted: dict, uncompared=UNCOMPARED) -> list[str]:
    """The fields in which the summaries of the two runs differ, as paths. An empty list means equal."""
    out = []

    def walk(x, y, path):
        if type(x) is not type(y):
            out.append(path)
        elif isinstance(x, dict):
            for key in sorted(set(x) | set(y)):
                if key not in x or key not in y:
                    out.append(f"{path}/{key}")
                else:
                    walk(x[key], y[key], f"{path}/{key}")
        elif isinstance(x, list) and len(x) == len(y):
            for i, (a, b) in enumerate(zip(x, y)):
                walk(a, b, f"{path}/{i}")
        elif x != y:
            out.append(path)

    walk({k: v for k, v in trap.items() if k not in uncompared},
         {k: v for k, v in counted.items() if k not in uncompared}, "")
    # The revisions agree except in the version of the harness program, which names its own build.
    def revisions(summary):
        r = json.loads(json.dumps(summary.get("revisions", {})))
        r.get("versions", {}).pop("core", None)
        return r

    if "revisions" in uncompared:
        walk(revisions(trap), revisions(counted), "/revisions")
    return out


class Run:
    """One search: its summary, its directory, the directory of its derived states and its harness."""

    def __init__(self, summary: dict, directory: pathlib.Path, derived: pathlib.Path, harness: pathlib.Path):
        self.summary, self.directory, self.derived, self.harness = summary, directory, derived, harness

    def normal(self, text: str) -> str:
        """`text` with the paths of this run replaced by names."""
        places = {(str(self.directory), "<run>"), (str(self.derived), "<derived>"), (str(self.harness), "<harness>")}
        for place, name in sorted(places, key=lambda pair: -len(pair[0])):
            text = text.replace(place, name)
        return text

    def load(self, path) -> dict:
        return json.loads(self.normal(pathlib.Path(path).read_text()))


def states(run: Run) -> tuple[dict, list[str]]:
    """The derived states of a run by their directory, with the snapshot paths as names, and the faults
    of their snapshots."""
    found, faults = {}, []
    for path in sorted(run.derived.glob("*/*/state.json")):
        name = str(path.parent.relative_to(run.derived))
        state = json.loads(path.read_text())
        snapshot = pathlib.Path(state.get("snapshot", {}).get("file", ""))
        if not snapshot.is_relative_to(run.derived) or not snapshot.is_file():
            faults.append(f"{run.harness.name}: the snapshot of {name} is not a file of {run.derived}")
        elif (snapshot.stat().st_size != state["snapshot"].get("bytes")
              or sha256_file(snapshot) != state["snapshot"].get("sha256")):
            faults.append(f"{run.harness.name}: the snapshot of {name} is not the one that its state.json gives")
        found[name] = run.load(path)
    return found, faults


def sha256_file(path: pathlib.Path) -> str:
    import hashlib
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def ranges_of(arguments: list[str]) -> list[str]:
    """The ranges that `--ranges` of the search names. As in argparse, the last `--ranges` counts."""
    names = []
    for i, argument in enumerate(arguments):
        if argument == "--ranges":
            names = []
            for value in arguments[i + 1:]:
                if value.startswith("-"):
                    break
                names.append(value)
        elif argument.startswith("--ranges="):
            names = [argument.split("=", 1)[1]]
    return names


def required_seeds(arguments: list[str]) -> list[str]:
    """The derived seeds that a search with `arguments` requires: each height of `derive_states.HEIGHTS`
    of each range of `--ranges`, as `<range>@<height>`. A search without `--ranges` requires none."""
    from derive_states import HEIGHTS
    return [f"{name}@{height}" for name in ranges_of(arguments) for height in HEIGHTS.get(name, ())]


def compare_runs(trap: Run, counted: Run, required: list[str]) -> list[str]:
    """The differences between the two runs, in words, and the faults of either run. An empty list means
    equal. Each run must declare the seeds of `required` in its report, and derive the state of each."""
    import campaign_blocks
    out = [f"the summaries differ in {path}" for path in
           differences(json.loads(trap.normal(json.dumps(trap.summary))),
                       json.loads(counted.normal(json.dumps(counted.summary))))]
    lines = []
    for run in (trap, counted):
        path = run.directory / campaign_blocks.TRANSCRIPT
        if not path.is_file():
            out.append(f"{run.harness.name}: the run wrote no transcript")
            return out
        lines.append(path.read_text().splitlines())
        if len(lines[-1]) != run.summary.get("completed"):
            out.append(f"{run.harness.name}: the transcript has {len(lines[-1])} lines for "
                       f"{run.summary.get('completed')} cases")
    if len(lines) == 2:
        for i, (a, b) in enumerate(zip(*lines)):
            if a != b:
                a, b = json.loads(a), json.loads(b)
                keys = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
                out.append(f"the transcripts differ at line {i + 1}, case {a.get('case')}, in {', '.join(keys)}")
                break
    for kind in sorted(set(trap.summary.get("report", {}).get("outcomes", {}).get("samples", {}))):
        pairs = zip(trap.summary["report"]["outcomes"]["samples"][kind],
                    counted.summary.get("report", {}).get("outcomes", {}).get("samples", {}).get(kind, []))
        for a, b in pairs:
            try:
                diff = differences(trap.load(a), counted.load(b), uncompared=("revisions",))
            except (OSError, ValueError) as error:
                out.append(f"a sample of {kind} does not read: {error}")
                continue
            out += [f"a sample of {kind} differs in {path}" for path in diff]
    (a, faults_a), (b, faults_b) = states(trap), states(counted)
    out += faults_a + faults_b
    for run, found in ((trap, a), (counted, b)):
        declared = run.summary.get("report", {}).get("derived_seeds")
        if declared != required:
            out.append(f"{run.harness.name}: the report names the derived seeds {declared}, not {required}")
        inventory = sorted(name.replace("/", "@") for name in found)
        if inventory != sorted(required):
            missing = sorted(set(required) - set(inventory))
            extra = sorted(set(inventory) - set(required))
            out.append(f"{run.harness.name}: the derived states lack {missing} and have {extra} in addition")
    if sorted(a) != sorted(b):
        out.append(f"the derived states differ: {sorted(a)} and {sorted(b)}")
    for name in sorted(set(a) & set(b)):
        out += [f"the derived state {name} differs in {path}" for path in differences(a[name], b[name], ())]
    return out


def summary_fault(summary: dict) -> str | None:
    """The reason that a summary is not a complete run without a candidate, or None."""
    if summary.get("campaign") != "rejection":
        return "the summary is not of the rejection search"
    if summary.get("exhausted") is not False or summary.get("completed") != summary.get("selected"):
        return f"{summary.get('completed')} of {summary.get('selected')} cases completed"
    if not summary.get("completed"):
        return "the run has no case"
    if summary.get("failures") != 0 or summary.get("saved"):
        return f"{summary.get('failures')} candidates"
    if summary.get("report", {}).get("exit", {}).get("pass") is not True:
        return "an exit condition of the report failed"
    return None


def search(oracle: str, harness: pathlib.Path, arguments: list[str], output: pathlib.Path,
           derived: pathlib.Path, deadline: float) -> Run:
    """Run the search with one harness, and return its run. Raise RuntimeError when it does not end with
    status 0 and a summary of a complete run before `deadline`, a time of `time.monotonic`.

    At the deadline or on a signal the search gets SIGTERM, and SIGKILL after GRACE seconds: its guard
    then kills the programs that it started in sessions of their own."""
    command = [*CAMPAIGN, "run", "--campaign", "rejection",
               *arguments, "--derived", str(derived), "--output", str(output), oracle, str(harness)]
    left = deadline - time.monotonic()
    if left <= 0:
        raise RuntimeError(f"{harness.name}: no time is left for the search")
    child = children.spawn(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        out, err = children.communicate(child, timeout=left)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"{harness.name}: the search passed the limit of the mode") from error
    finally:
        children.reap(child, grace=GRACE)
    children.checkpoint()
    if child.returncode != 0:
        tail = err.decode(errors="replace").strip().splitlines()[-3:] + out.decode(errors="replace").strip().splitlines()[-1:]
        raise RuntimeError(f"{harness.name}: the search exited with status {child.returncode}: {' | '.join(tail)}")
    lines = out.decode().strip().splitlines()
    if not lines:
        raise RuntimeError(f"{harness.name}: the search wrote no summary line")
    directory = ROOT / json.loads(lines[-1])["output"]
    path = directory / "summary.json"
    if not path.is_file():
        raise RuntimeError(f"{harness.name}: the search wrote no summary file at {path}")
    summary = json.loads(path.read_text())
    fault = summary_fault(summary)
    if fault:
        raise RuntimeError(f"{harness.name}: {fault}")
    return Run(summary, directory, derived, harness)


def saved_counts(covdir: pathlib.Path) -> dict:
    """The counts files and the list of runs in `covdir`, by name, with their bytes."""
    return {p.name: p.read_bytes() for p in [*covdir.glob("*.gcda"), covdir / RUNS] if p.is_file()}


def restore(covdir: pathlib.Path, saved: dict) -> None:
    """Put back the counts and the list of runs of `saved`, and remove the mark."""
    for p in [*covdir.glob("*.gcda"), covdir / RUNS]:
        if p.name not in saved:
            p.unlink(missing_ok=True)
    for name, data in saved.items():
        (covdir / name).write_bytes(data)
    (covdir / INCOMPLETE).unlink(missing_ok=True)


def main(args, arguments: list[str], build: pathlib.Path, output: pathlib.Path, source_path: pathlib.Path) -> int:
    reason = check_arguments(arguments)
    if reason:
        return fail("ARGUMENTS", reason)
    trap, counted = build / "core-oracle-trap", build / "core-oracle-coverage"
    if not trap.is_file():
        return fail("BUILD", f"{build} has no core-oracle-trap. Build with --trap-overflow --coverage.")
    covdir = build / "coverage"
    runs_path = covdir / RUNS
    if args.keep_counts:
        if (covdir / INCOMPLETE).exists():
            return fail("GCOV", f"{covdir / INCOMPLETE}: a run ended without its cleanup, so the counts are not "
                        "known. Start again without --keep-counts.")
        if not (covdir / "core_validation.gcda").is_file() or not runs_path.is_file():
            return fail("GCOV", f"--keep-counts needs the counts and {RUNS} of an earlier run in {covdir}")
        runs = json.loads(runs_path.read_text())
    else:
        for stale in covdir.glob("*.gcda"):
            stale.unlink()
        runs_path.unlink(missing_ok=True)
        (covdir / INCOMPLETE).unlink(missing_ok=True)
        runs = []
    saved = saved_counts(covdir)
    (covdir / INCOMPLETE).write_text("a run of core_coverage.py --campaign has not ended\n")
    try:
        status = measure(args, arguments, build, output, source_path, runs)
    except BaseException:
        restore(covdir, saved)
        raise
    if status != 0:
        restore(covdir, saved)
    return status


def measure(args, arguments, build, output, source_path, runs) -> int:
    """Both searches, the comparison, gcov and the report. Write the list of runs and remove the mark
    only when all of them succeed."""
    import core_coverage
    trap, counted = build / "core-oracle-trap", build / "core-oracle-coverage"
    covdir = build / "coverage"
    deadline = time.monotonic() + args.timeout
    base = BASE / output.name
    try:
        with children.guard():
            pairs = []
            for name, harness in (("trap", trap), ("coverage", counted)):
                derived = output / f"derived-{name}"
                shutil.rmtree(derived, ignore_errors=True)
                pairs.append(search(args.oracle, harness, arguments, base / name, derived, deadline))
            diff = compare_runs(*pairs, required_seeds(arguments))
            if diff:
                return fail("COVERAGE_DIFFERS", "; ".join(diff[:20]))
            record = core_coverage.gcov(build, output, deadline - time.monotonic())
            rep = core_coverage.report(record, source_path.read_text().splitlines())
    except children.Stopped as error:
        print(f"core_coverage: stopped by {error}; every child was killed and reaped", file=sys.stderr)
        return 128 + (error.signum or signal.SIGTERM)
    except core_coverage.RunError as e:
        return fail(e.code, str(e))
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        return fail("CAMPAIGN", str(error))
    summaries = [run.summary for run in pairs]
    summary = summaries[1]
    runs = [*runs, {"seed": summary["seed"], "cases": summary["completed"], "arguments": arguments,
                    "summaries": [s["output"] for s in summaries]}]
    revision = summary["revisions"].get("dogelib")
    header = [f"# Coverage of src/validation.cpp: {len(runs)} runs of the rejection search", "",
              f"DogeLib {revision}, Core {core_coverage.PIN}, coverage build {counted}.",
              "In each run, core-oracle-trap and core-oracle-coverage gave equal summaries, transcripts, samples "
              "and derived states, with every case complete and no candidate.", "",
              *[f"- Seed {r['seed']}, {r['cases']} cases: `{' '.join(r['arguments'])}`" for r in runs]]
    (output / "report.json").write_text(json.dumps({"op": "campaign rejection", "runs": runs, "revision": revision,
                                                    "core": core_coverage.PIN,
                                                    "validation_sha256": core_coverage.VALIDATION_SHA256,
                                                    **rep}, indent=1) + "\n")
    core_coverage.write_markdown(output / "report.md", header, rep)
    (covdir / RUNS).write_text(json.dumps(runs, indent=1) + "\n")
    (covdir / INCOMPLETE).unlink()
    for f in rep["functions"]:
        print(f"{f['function']}: {f['lines_executed']} of {f['lines']} lines, "
              f"{f['branches_taken']} of {f['branches']} branches")
    print(f"PASS {len(runs)} runs of the rejection search; report in {output / 'report.md'}")
    return 0
