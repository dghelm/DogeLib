"""The rejection search under the coverage build: `scripts/core_coverage.py --campaign`.

Design record 0013, section 9.2, measures the lines of Core that a run of the search executes, on the CI
seed and on one fresh seed. The coverage build is a measurement tool, and no verdict comes from it
(section 14). So this mode runs the same search twice, with the same arguments:

1. `campaign.py run --campaign rejection` with `core-oracle-trap`, the harness of the search.
2. The same command with `core-oracle-coverage`, which adds its counts to `<build>/coverage`.

Each run derives its own states, in a directory of its own under the output. Each must exit with status 0:
every case completed, no candidate, and every exit condition of the report met. The two summaries must be
equal in every field except `output`, `elapsed_seconds` and the program versions of `revisions`.
A difference fails with `FAIL COVERAGE_DIFFERS`. Then gcov reads the counts, as in the request mode.

Without `--keep-counts` the mode first removes the counts of earlier runs. With it, the mode requires the
counts and the list of runs that made them, and adds this run to both. So two runs give the union of their
lines. `<build>/coverage/runs.json` lists the runs whose counts the counts file holds, and the report names
them.
"""

import json
import pathlib
import signal
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import children

# The arguments that this mode sets itself, so the arguments after `--` must not set them.
RESERVED = ("--campaign", "--derived", "--output")
# The fields of a summary that differ between two correct runs of one search with two harness builds.
UNCOMPARED = ("output", "elapsed_seconds", "revisions")
RUNS = "runs.json"
# The search. The self-test puts a stand-in in its place.
CAMPAIGN = [sys.executable, "-I", str(ROOT / "scripts/campaign.py")]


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


def differences(trap: dict, counted: dict) -> list[str]:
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
        elif x != y:
            out.append(path)

    walk({k: v for k, v in trap.items() if k not in UNCOMPARED},
         {k: v for k, v in counted.items() if k not in UNCOMPARED}, "")
    # The revisions agree except in the version of the harness program, which names its own build.
    def revisions(summary):
        r = json.loads(json.dumps(summary.get("revisions", {})))
        r.get("versions", {}).pop("core", None)
        return r

    walk(revisions(trap), revisions(counted), "/revisions")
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
           derived: pathlib.Path, timeout: float) -> dict:
    """Run the search with one harness, and return its summary. Raise RuntimeError when it does not end
    with status 0 and a summary of a complete run."""
    command = [*CAMPAIGN, "run", "--campaign", "rejection",
               *arguments, "--derived", str(derived), "--output", str(output), oracle, str(harness)]
    try:
        result = children.run(command, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"{harness.name}: the search passed its limit of {timeout} seconds") from error
    if result.returncode != 0:
        tail = (result.stderr.decode(errors="replace").strip().splitlines()[-3:]
                + result.stdout.decode(errors="replace").strip().splitlines()[-1:])
        raise RuntimeError(f"{harness.name}: the search exited with status {result.returncode}: {' | '.join(tail)}")
    lines = result.stdout.decode().strip().splitlines()
    if not lines:
        raise RuntimeError(f"{harness.name}: the search wrote no summary line")
    path = ROOT / json.loads(lines[-1])["output"] / "summary.json"
    if not path.is_file():
        raise RuntimeError(f"{harness.name}: the search wrote no summary file at {path}")
    summary = json.loads(path.read_text())
    fault = summary_fault(summary)
    if fault:
        raise RuntimeError(f"{harness.name}: {fault}")
    return summary


def main(args, arguments: list[str], build: pathlib.Path, output: pathlib.Path, source_path: pathlib.Path) -> int:
    import core_coverage
    reason = check_arguments(arguments)
    if reason:
        return fail("ARGUMENTS", reason)
    trap, counted = build / "core-oracle-trap", build / "core-oracle-coverage"
    if not trap.is_file():
        return fail("BUILD", f"{build} has no core-oracle-trap. Build with --trap-overflow --coverage.")
    covdir = build / "coverage"
    runs_path = covdir / RUNS
    if args.keep_counts:
        if not (covdir / "core_validation.gcda").is_file() or not runs_path.is_file():
            return fail("GCOV", f"--keep-counts needs the counts and {RUNS} of an earlier run in {covdir}")
        runs = json.loads(runs_path.read_text())
    else:
        for stale in covdir.glob("*.gcda"):
            stale.unlink()
        runs_path.unlink(missing_ok=True)
        runs = []
    base = ROOT / "build/campaign/coverage" / output.name
    try:
        with children.guard():
            summaries = [search(args.oracle, harness, arguments, base / name, output / f"derived-{name}", args.timeout)
                         for name, harness in (("trap", trap), ("coverage", counted))]
    except children.Stopped as error:
        print(f"core_coverage: stopped by {error}; every child was killed and reaped", file=sys.stderr)
        return 128 + (error.signum or signal.SIGTERM)
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        return fail("CAMPAIGN", str(error))
    diff = differences(*summaries)
    if diff:
        return fail("COVERAGE_DIFFERS", f"the summaries differ in {', '.join(diff[:20])}")
    summary = summaries[1]
    runs.append({"seed": summary["seed"], "cases": summary["completed"], "arguments": arguments,
                 "summaries": [s["output"] for s in summaries]})
    runs_path.write_text(json.dumps(runs, indent=1) + "\n")
    try:
        record = core_coverage.gcov(build, output)
        rep = core_coverage.report(record, source_path.read_text().splitlines())
    except core_coverage.RunError as e:
        return fail(e.code, str(e))
    except (core_coverage.subprocess.CalledProcessError, OSError, KeyError) as e:
        return fail("GCOV", str(e))
    revision = summary["revisions"].get("dogelib")
    header = [f"# Coverage of src/validation.cpp: {len(runs)} runs of the rejection search", "",
              f"DogeLib {revision}, Core {core_coverage.PIN}, coverage build {counted}.",
              "In each run, core-oracle-trap and core-oracle-coverage gave equal summaries, with every case "
              "complete and no candidate.", "",
              *[f"- Seed {r['seed']}, {r['cases']} cases: `{' '.join(r['arguments'])}`" for r in runs]]
    (output / "report.json").write_text(json.dumps({"op": "campaign rejection", "runs": runs, "revision": revision,
                                                    "core": core_coverage.PIN,
                                                    "validation_sha256": core_coverage.VALIDATION_SHA256,
                                                    **rep}, indent=1) + "\n")
    core_coverage.write_markdown(output / "report.md", header, rep)
    for f in rep["functions"]:
        print(f"{f['function']}: {f['lines_executed']} of {f['lines']} lines, "
              f"{f['branches_taken']} of {f['branches']} branches")
    print(f"PASS {len(runs)} runs of the rejection search; report in {output / 'report.md'}")
    return 0
