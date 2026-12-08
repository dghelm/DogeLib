"""Measure the lines of Core's src/validation.cpp that a comparison executes.

Usage: python3 -I scripts/core_coverage.py [--op OP] [--timeout SECONDS] --output DIR <dogelib-oracle> <build-dir>
       python3 -I scripts/core_coverage.py --campaign [--keep-counts] [--timeout SECONDS] --output DIR <dogelib-oracle> <build-dir> -- <arguments of the search>

With `--campaign`, the script runs the rejection search of `scripts/campaign.py` in place of the requests of
the full comparison, with the arguments after `--`. `scripts/campaign_coverage.py` describes that mode. The
build checks below apply to both modes.

<build-dir> is a directory of `scripts/build_core_harness.sh --coverage`, such as build/core-harness.
It holds core-oracle, core-oracle-coverage and coverage/, the object of the unit that includes
validation.cpp with its notes file (design record 0013, section 9.2, and decision 13).

The script takes the requests of the full comparison of scripts/compare_core.py whose operation is OP,
`block.validate` by default, or every request with `--op all`. It runs them in this order:

1. The oracle answers each request.
2. Each harness gets the request that the comparison gives it (`harness_request`): without the block
   that the oracle found outside the int64 range.
3. core-oracle and core-oracle-coverage answer the same harness requests, after the old counts are removed.
   Their responses must be equal as JSON values, because the coverage build is a measurement tool and no
   verdict comes from it. A difference fails with `FAIL COVERAGE_DIFFERS`.
4. The oracle and core-oracle-coverage must agree under the comparison's own agreement function.
   A difference fails with `FAIL <code>` of that function.
5. gcov reads the counts and writes its text and JSON output to DIR.

The line numbers of the reject sites hold only for src/validation.cpp at the pin. So before step 1 the
script requires the first line of `<build-dir>/core.stamp` to name the pin, as a build without
`--revision` writes it, and the SHA-256 of `<build-dir>/core/src/validation.cpp` to be its value at the
pin. It also requires the notes file to be newer than that source. After step 5 it requires the first
line of each function in gcov's record to declare that function. A failure of these checks is
`FAIL REVISION`. A run that writes no counts file to `<build-dir>/coverage` fails with `FAIL GCOV`.
So does a gcov record without the lines of one of the functions, or with no executed line in any of them.
gcov runs through `scripts/children.py`, within `--timeout`.

DIR then holds `validation.cpp.gcov`, gcov's line and branch counts of the whole file, and
`report.json` and `report.md`. The report gives, for each function of design record 0013, section 3.2,
its executed lines and taken branches, and each line of the function that no request executed. It also
gives the count of each reject site of sections 3.2 and 3.3. The counts are a measurement, and no
expected value comes from them. The exit status is 0 only when steps 1 to 5 succeed.
"""

import argparse
import gzip
import hashlib
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from compare_core import RunError, compare, compare_refused, harness_refused, request_sets, run_stream
from oracle_block_validate import harness_request
import children

# The gcov program. The self-test puts a stand-in in its place.
GCOV = ["gcov"]

PIN = "e0a1c157791544e818c901bd9341896965afbf9d"
# SHA-256 of src/validation.cpp at the pin: `git show PIN:src/validation.cpp | sha256sum`.
VALIDATION_SHA256 = "e9f13df6a83e057fba52f3525fec894ba13a1dcec52be3cf71b13fd181c79e00"

# The functions of design record 0013, section 3.2, by the name that gcov prints before the parameters.
FUNCTIONS = ["CheckTransaction", "CheckBlockHeader", "CheckBlock", "ContextualCheckBlockHeader",
             "ContextualCheckBlock", "ConnectBlock", "Consensus::CheckTxInputs", "CheckInputs", "AcceptBlockHeader"]

# The reject sites of section 3.2 (in scope) and section 3.3 (out of scope): line of src/validation.cpp at the pin.
SITES = [
    (531, "bad-txns-vin-empty", True), (533, "bad-txns-vout-empty", True), (536, "bad-txns-oversize", True),
    (543, "bad-txns-vout-negative", True), (545, "bad-txns-vout-toolarge", True),
    (548, "bad-txns-txouttotal-toolarge", True), (557, "bad-txns-inputs-duplicate", True),
    (564, "bad-cb-length", True), (570, "bad-txns-prevout-null", True),
    (2934, "high-hash", True),
    (2956, "bad-txnmrklroot", True), (2962, "bad-txns-duplicate", True), (2973, "bad-blk-length", True),
    (2977, "bad-cb-missing", True), (2980, "bad-cb-multiple", True), (2994, "bad-blk-sigops (CheckBlock)", True),
    (3077, "late-legacy-block", True), (3086, "early-auxpow-block", True), (3090, "bad-diffbits", True),
    (3099, "bad-fork-prior-to-checkpoint", True), (3104, "time-too-old", True), (3108, "time-too-new", True),
    (3115, "bad-version(0x…)", True),
    (3141, "bad-txns-nonfinal (ContextualCheckBlock)", True), (3151, "bad-cb-height", True),
    (3187, "unexpected-witness", True), (3199, "bad-blk-weight", True),
    (1886, "bad-txns-BIP30", True), (1946, "bad-txns-inputs-missingorspent", True),
    (1969, "bad-blk-sigops (ConnectBlock)", True), (2001, "bad-cb-amount", True),
    (1436, "bad-txns-premature-spend-of-coinbase", True), (1443, "bad-txns-inputvalues-outofrange", True),
    (1448, "bad-txns-in-belowout", True),
    (1503, "non-mandatory-script-verify-flag", True), (1512, "mandatory-script-verify-flag-failed", True),
    (3220, "duplicate", True), (3231, "bad-prevblk, unknown predecessor", True),
    (3234, "bad-prevblk, predecessor with a failure flag", True), (3253, "bad-prevblk, failed ancestor", True),
    (3173, "bad-witness-nonce-size", False), (3177, "bad-witness-merkle-match", False),
    (1958, "bad-txns-nonfinal (ConnectBlock)", False), (1420, "empty reason of CheckTxInputs", False),
    (1454, "bad-txns-fee-negative", False), (1457, "bad-txns-fee-outofrange", False),
    (2004, "rejection without a reason", False),
]


def fail(code: str, message: str) -> int:
    print(f"FAIL {code} {message}")
    return 1


def gcov(build: pathlib.Path, output: pathlib.Path, timeout: float) -> dict:
    """Run gcov on the counts of the coverage unit within `timeout` seconds, and return its JSON record of
    validation.cpp. It runs inside `children.guard`, so a signal stops gcov too."""
    covdir = build / "coverage"
    obj = covdir / "core_validation.o"
    if not (covdir / "core_validation.gcda").is_file():
        raise RunError("GCOV", f"core-oracle-coverage wrote no counts to {covdir}: it belongs to another build")
    deadline = time.monotonic() + timeout
    for flags in (["-b", "-c"], ["-j", "-b"]):
        left = deadline - time.monotonic()
        if left <= 0:
            raise RunError("GCOV", "no time is left for gcov")
        try:
            done = children.run([*GCOV, *flags, "-o", str(covdir), str(obj)], timeout=left, cwd=output)
        except subprocess.TimeoutExpired:
            raise RunError("GCOV", f"gcov passed its limit of {timeout:.0f} seconds") from None
        if done.returncode != 0:
            raise RunError("GCOV", f"gcov exited with status {done.returncode}: "
                           f"{done.stderr.decode(errors='replace').strip()[-300:]}")
    children.checkpoint()
    data = json.loads(gzip.decompress((output / "core_validation.gcov.json.gz").read_bytes()))
    for f in data["files"]:
        if f["file"].endswith("/src/validation.cpp"):
            return f
    raise RunError("GCOV", "gcov output has no record of src/validation.cpp")


def report(record: dict, source: list[str]) -> dict:
    lines = {line["line_number"]: line for line in record["lines"]}
    functions = []
    for name in FUNCTIONS:
        found = [f for f in record["functions"] if f["demangled_name"].startswith(name + "(")]
        if len(found) != 1:
            raise RunError("GCOV", f"{len(found)} functions named {name} in the gcov record")
        f = found[0]
        declared = name.split("::")[-1] + "("
        if declared not in source[f["start_line"] - 1]:
            raise RunError("REVISION", f"line {f['start_line']} of the source does not declare {name}: "
                           "the counts belong to another source")
        span = [lines[n] for n in range(f["start_line"], f["end_line"] + 1) if n in lines]
        if not span:
            raise RunError("GCOV", f"the gcov record gives no line of {name}")
        branches = [b for line in span for b in line.get("branches", [])]
        functions.append({
            "function": name, "start_line": f["start_line"], "end_line": f["end_line"],
            "calls": f["execution_count"],
            "lines": len(span), "lines_executed": sum(1 for line in span if line["count"]),
            "branches": len(branches), "branches_taken": sum(1 for b in branches if b["count"]),
            "unexecuted": [{"line": line["line_number"], "text": source[line["line_number"] - 1].strip()}
                           for line in span if not line["count"]],
        })
    if not any(f["lines_executed"] for f in functions):
        raise RunError("GCOV", "no line of the functions of section 3.2 ran: the counts hold no measurement")
    sites = [{"line": n, "reason": reason, "in_scope": scope, "count": lines[n]["count"] if n in lines else None,
              "text": source[n - 1].strip()} for n, reason, scope in SITES]
    return {"functions": functions, "sites": sites}


def write_markdown(path: pathlib.Path, header: list[str], rep: dict) -> None:
    out = [*header, "", "| Function | Lines | Executed | Branches | Taken |", "| --- | ---: | ---: | ---: | ---: |"]
    for f in rep["functions"]:
        out.append(f"| `{f['function']}` (lines {f['start_line']} to {f['end_line']}) | {f['lines']} | "
                   f"{f['lines_executed']} | {f['branches']} | {f['branches_taken']} |")
    out += ["", "| Line | Reject site | Section | Count |", "| ---: | --- | --- | ---: |"]
    for s in rep["sites"]:
        out.append(f"| {s['line']} | `{s['reason']}` | {'3.2' if s['in_scope'] else '3.3'} | {s['count']} |")
    for f in rep["functions"]:
        out += ["", f"Lines of `{f['function']}` that no request executed:", ""]
        out += [f"- {u['line']}: `{u['text']}`" for u in f["unexecuted"]] or ["- None"]
    path.write_text("\n".join(out) + "\n")


def check_build(build: pathlib.Path) -> tuple[str, str] | None:
    """The checks of the build before any run: a coverage build of the pin, with a notes file newer than
    the source. Return the failure code and message, or None."""
    if not (build / "core-oracle-coverage").is_file() or not (build / "coverage" / "core_validation.gcno").is_file():
        return "BUILD", f"{build} has no coverage build. Run scripts/build_core_harness.sh --coverage first."
    source_path = build / "core" / "src" / "validation.cpp"
    stamp = build / "core.stamp"
    first = stamp.read_text().splitlines()[0] if stamp.is_file() and stamp.read_text() else ""
    if first != f"pin {PIN}":
        return "REVISION", f"{stamp} names {first or 'nothing'}, not pin {PIN}"
    if not source_path.is_file() or hashlib.sha256(source_path.read_bytes()).hexdigest() != VALIDATION_SHA256:
        return "REVISION", f"{source_path} is not src/validation.cpp at {PIN}"
    if (build / "coverage" / "core_validation.gcno").stat().st_mtime < source_path.stat().st_mtime:
        return "REVISION", f"the notes file is older than {source_path}. Rebuild with --coverage."
    return None


def main() -> int:
    argv = sys.argv[1:]
    campaign_args = argv[argv.index("--") + 1:] if "--" in argv else None
    argv = argv[:argv.index("--")] if "--" in argv else argv
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--op", default="block.validate", help="the operation of the requests, or `all`")
    parser.add_argument("--timeout", type=float, default=3600.0,
                        help="seconds for each program run; with --campaign, for the whole mode")
    parser.add_argument("--campaign", action="store_true",
                        help="run the rejection search with the arguments after `--`, in place of the requests")
    parser.add_argument("--keep-counts", action="store_true",
                        help="with --campaign: add the counts of this run to those of the runs before it")
    parser.add_argument("--output", required=True, help="the directory of the gcov output and the report")
    parser.add_argument("oracle")
    parser.add_argument("build", help="the build directory of scripts/build_core_harness.sh --coverage")
    args = parser.parse_args(argv)
    if (campaign_args is not None) != args.campaign:
        return fail("ARGUMENTS", "--campaign needs the arguments of the search after `--`, and only it takes them")
    if args.keep_counts and not args.campaign:
        return fail("ARGUMENTS", "--keep-counts is an option of --campaign")
    build = pathlib.Path(args.build).resolve()
    output = pathlib.Path(args.output).resolve()
    ordinary, coverage = build / "core-oracle", build / "core-oracle-coverage"
    failure = check_build(build)
    if failure:
        return fail(*failure)
    source_path = build / "core" / "src" / "validation.cpp"
    output.mkdir(parents=True, exist_ok=True)
    if args.campaign:
        import campaign_coverage
        return campaign_coverage.main(args, campaign_args, build, output, source_path)

    sets, _ = request_sets()
    requests = [r for _, reqs in sets for r in reqs if args.op == "all" or r["op"] == args.op]
    if not requests:
        return fail("REQUESTS", f"the full comparison has no request of {args.op}")
    requests = [{**r, "id": f"c{i}"} for i, r in enumerate(requests)]
    for stale in (build / "coverage").glob("*.gcda"):
        stale.unlink()
    try:
        ours = run_stream(args.oracle, requests, args.timeout)
        to_core = [harness_request(r, a) for r, a in zip(requests, ours)]
        plain = run_stream(str(ordinary), to_core, args.timeout)
        counted = run_stream(str(coverage), to_core, args.timeout)
    except RunError as e:
        return fail(e.code, str(e))

    failures = 0
    for req, a, p, c in zip(requests, ours, plain, counted):
        if p != c:
            failures += 1
            print(f"FAIL COVERAGE_DIFFERS {req['id']}: {json.dumps(p)[:300]} != {json.dumps(c)[:300]}")
            continue
        result = compare_refused(req, a, c) if harness_refused(req) else compare(req, a, c)
        if result is not None:
            failures += 1
            print(f"FAIL {result[0]} {req['id']}: {result[1]}")
    if failures:
        print(f"{failures} failures in {len(requests)} requests")
        return 1

    try:
        with children.guard():
            record = gcov(build, output, args.timeout)
            revision = children.run(["git", "rev-parse", "HEAD"], timeout=60, cwd=ROOT).stdout.decode().strip()
        source = source_path.read_text().splitlines()
        rep = report(record, source)
    except children.Stopped as error:
        print(f"core_coverage: stopped by {error}; every child was killed and reaped", file=sys.stderr)
        return 128 + error.signum
    except RunError as e:
        return fail(e.code, str(e))
    except (subprocess.TimeoutExpired, OSError, KeyError) as e:
        return fail("GCOV", str(e))
    header = [f"# Coverage of src/validation.cpp: {len(requests)} requests of {args.op}", "",
              f"DogeLib revision {revision}, Core {PIN}, coverage build {coverage}.",
              "The oracle, core-oracle and core-oracle-coverage agreed on every request."]
    (output / "report.json").write_text(json.dumps({"op": args.op, "requests": len(requests), "revision": revision,
                                                    "core": PIN, "validation_sha256": VALIDATION_SHA256,
                                                    **rep}, indent=1) + "\n")
    write_markdown(output / "report.md", header, rep)
    for f in rep["functions"]:
        print(f"{f['function']}: {f['lines_executed']} of {f['lines']} lines, "
              f"{f['branches_taken']} of {f['branches']} branches")
    print(f"PASS {len(requests)} requests of {args.op}; report in {output / 'report.md'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
