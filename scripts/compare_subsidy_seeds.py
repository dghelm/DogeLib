#!/usr/bin/env python3
"""Compare the random block subsidy of the oracle and of Dogecoin Core on every seed.

Usage: python3 -I scripts/compare_subsidy_seeds.py [--jobs N] [--first SEED] [--count N]
           [--output DIR] <dogelib-oracle> <core-oracle>

Core seeds its generator from seven hexadecimal digits of the previous block
hash (SOURCES.md D104, src/dogecoin.cpp lines 134 to 137), so the random
subsidy has 2^28 seeds. It has two ranges on mainnet: `maxReward` is 999,999
below height 100,000 and 499,999 from 100,000 to 144,999. This script sends
both programs `block.subsidy` requests for every seed at heights 1 and
100,000, and requires equal subsidies. A previous hash carries the seed in
characters 7 to 13 of its display form, and zero digits elsewhere.

The run is exit condition 5 of design record 0010, section 4. It is not part
of CI. A full run sends 2^29 cases in 8,192 requests of 65,536 cases.

The script fails if the programs disagree on any case, if either gives an
error, or if either ends with a nonzero status. It first requires the format
name of the oracle from the first program and the name of the Core projection
from the second, and each response must have the fields of its program. So
the oracle cannot stand in for the harness. An oracle error includes `fuel_exhausted`, so a pass shows that the
fuel of the oracle suffices on every seed. The summary, also written to
DIR/summary.json, records the largest number of redraws that the oracle
reports, and the Boost release of the harness.

With --third PATH, --third-format LABEL, --third-ops OP[,OP...] and --third-summary FILE, a third
program also answers every request of `block.subsidy`, with the same batches, when it declares that
operation (docs/core-harness.md, "The third program"). Each worker then keeps one process of each
of the three programs, started through scripts/children.py. The third program's subsidies must
equal those of both references. Its redraws and Boost release are optional and checked when given.
The redraw statistics and the Boost release of the summary stay those of the references.
"""

import argparse
import json
import multiprocessing
import pathlib
import subprocess
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import children  # noqa: E402
import third_program  # noqa: E402

ORACLE_FORMAT = "dogelib-oracle/1"
SEEDS = 1 << 28
BATCH = 65536
# One height in each random range (D104, line 138).
HEIGHTS = (1, 100000)
MAX_REPORTS = 10
OP = "block.subsidy"


def prev_hash_hex(seed: int) -> str:
    """Internal-order bytes of the hash whose display digits 7 to 13 are `seed`."""
    display = "0" * 7 + f"{seed:07x}" + "0" * 50
    return bytes.fromhex(display)[::-1].hex()


def ask(process: subprocess.Popen, request: dict) -> dict:
    process.stdin.write(json.dumps(request, separators=(",", ":")) + "\n")
    process.stdin.flush()
    line = process.stdout.readline()
    if not line:
        raise RuntimeError(f"{process.args[0]} ended with status {process.wait()}")
    return json.loads(line)


class Sessions:
    """The references of one worker as persistent sessions of scripts/children.py, with the
    interface of `ask`: the third-program mode starts every program through children.py."""

    def __init__(self, programs, timeout: float):
        self.sessions = [third_program.Session(program) for program in programs]
        self.timeout = timeout

    def ask(self, index: int, request: dict) -> dict:
        try:
            return self.sessions[index].ask(request, self.timeout)
        except third_program.ProcessFailure as error:
            raise RuntimeError(str(error)) from None


def run_range(job: tuple) -> dict:
    """Compare the seeds `first` to `first + count - 1` at both heights.

    A job of the third-program mode has two more elements: the time limit of one answer, and the
    path, arguments and name of the third program, or None when the third program gets no request.
    Every program of such a job runs as a session of scripts/children.py inside a guard. With a third
    program, the result has the key `third` with its counts and failures."""
    if len(job) == 6:
        try:
            with children.guard():
                return compare_range_of(*job)
        except children.Stopped as stop:
            # The guard has reaped the programs. The main process stops the run on this mark.
            return {"stopped": stop.signum}
    return compare_range_of(*job, None, None)


def compare_range_of(oracle: str, harness: str, first: int, count: int, timeout, third) -> dict:
    result = {"cases": 0, "failures": [], "redraws": {str(h): {} for h in HEIGHTS}, "boost": []}
    programs, references, peer = [], None, None
    if timeout is None:
        programs = [subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
                    for program in (oracle, harness)]

        def answer(index, request):
            return ask(programs[index], request)
    else:
        references = Sessions((oracle, harness), timeout)
        answer = references.ask
    if third is not None:
        result["third"] = {"counts": {}, "baseline": {}, "failures": [], "failure_count": 0, "metadata": {}}
        try:
            peer = third_program.Session(third[0], third[1])
        except third_program.ProcessFailure as error:
            # A program that does not start fails the run once. Each batch then counts as not run.
            third_failure(result["third"], error.code, str(error))
            peer = error
    try:
        for start in range(first, first + count, BATCH):
            seeds = range(start, min(start + BATCH, first + count))
            for height in HEIGHTS:
                request = {"id": f"{height}:{start}", "op": "block.subsidy",
                           "cases": [{"height": height, "prev_hash_hex": prev_hash_hex(seed)} for seed in seeds]}
                ours, core = answer(0, request), answer(1, request)
                if third is not None:
                    peer = compare_third(result["third"], third[2], peer, request, ours, core, timeout)
                result["cases"] += len(seeds)
                a, b = ours.get("ok"), core.get("ok")
                a, b = (a if isinstance(a, dict) else {}), (b if isinstance(b, dict) else {})
                # Each program has its own projection: the oracle counts redraws, the harness names Boost.
                if (ours.get("id") != request["id"] or core.get("id") != request["id"] or
                        set(a) != {"subsidies", "redraws"} or set(b) != {"subsidies", "boost_version"} or
                        not isinstance(b["boost_version"], str) or
                        not isinstance(a.get("subsidies"), list) or not isinstance(b.get("subsidies"), list) or
                        not isinstance(a.get("redraws"), list) or
                        not len(a["subsidies"]) == len(b["subsidies"]) == len(a["redraws"]) == len(seeds)):
                    result["failures"].append({"height": height, "first_seed": start,
                                               "oracle": json.dumps(ours)[:300], "core": json.dumps(core)[:300]})
                    continue
                if b["boost_version"] not in result["boost"]:
                    result["boost"].append(b["boost_version"])
                histogram = result["redraws"][str(height)]
                for seed, x, y, redraws in zip(seeds, a["subsidies"], b["subsidies"], a["redraws"]):
                    if x != y or type(redraws) is not int:
                        result["failures"].append({"height": height, "seed": seed, "oracle": x, "core": y,
                                                   "redraws": redraws})
                    else:
                        histogram[str(redraws)] = histogram.get(str(redraws), 0) + 1
    finally:
        for program in programs:
            program.stdin.close()
            status = program.wait()
            if status != 0:
                result["failures"].append({"error": f"{program.args[0]} ended with status {status}",
                                           "first_seed": first})
        if references is not None:
            for session in references.sessions:
                status = session.close()
                if status != 0:
                    result["failures"].append({"error": f"{session.program} ended with status {status}",
                                               "first_seed": first})
                if session.trailing:
                    result["failures"].append({"error": session.trailing, "first_seed": first})
        if isinstance(peer, third_program.Session):
            status = peer.close()
            if status != 0:
                third_failure(result["third"], "EXIT", f"{peer.program} ended with status {status}")
            if peer.trailing:
                third_failure(result["third"], "COUNT", peer.trailing)
    return result


def third_failure(state: dict, code: str, message: str) -> None:
    state["failure_count"] += 1
    if len(state["failures"]) < MAX_REPORTS:
        state["failures"].append({"code": code, "message": message})


def compare_third(state: dict, name: str, peer, request: dict, ours: dict, core: dict, timeout: float):
    """Judge the third program's answer to one batch in a worker, and count it in `state`.

    `peer` is the third program's session, or the ProcessFailure that ended it, after which each
    batch counts as not run. Returns the session, or the failure."""
    a, b = ours.get("ok"), core.get("ok")
    agree = (isinstance(a, dict) and isinstance(b, dict) and
             third_program.json_equal(a.get("subsidies"), b.get("subsidies")))
    state["baseline"][agree] = state["baseline"].get(agree, 0) + 1
    if isinstance(peer, third_program.ProcessFailure):
        add_count(state, ("not_run", (), False))
        return peer
    try:
        response = peer.ask(request, timeout)
    except third_program.ProcessFailure as error:
        third_failure(state, error.code, str(error))
        peer.close()
        add_count(state, ("not_run", (), False))
        return error
    judgement = third_program.judge(request, ours, core, response, third_program.reference_compare, name)
    add_count(state, (judgement.outcome, tuple(sorted(judgement.pairs.items())), judgement.failure is not None))
    notes, metadata = judgement.notes, state["metadata"]
    if "redraws" in notes:
        values = [v for v in notes["redraws"] if isinstance(v, int)]
        metadata["redraw_cases"] = metadata.get("redraw_cases", 0) + len(values)
        metadata["largest_redraws"] = max([metadata.get("largest_redraws", 0), *values])
    if "boost_version" in notes:
        metadata["boost_versions"] = sorted(set(metadata.get("boost_versions", [])) | {notes["boost_version"]})
    if judgement.failure:
        third_failure(state, judgement.failure[0], f"{request['id']}: {judgement.failure[1]}")
    return peer


def add_count(state: dict, key: tuple) -> None:
    text = json.dumps(key)
    state["counts"][text] = state["counts"].get(text, 0) + 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--jobs", type=int, default=8, help="worker processes, each with one oracle and one harness")
    parser.add_argument("--first", type=int, default=0, help="first seed (default 0)")
    parser.add_argument("--count", type=int, default=SEEDS, help="number of seeds (default 2^28, every seed)")
    parser.add_argument("--output", help="directory for summary.json")
    parser.add_argument("--timeout", type=float, default=3600.0,
                        help="in the third-program mode, the limit of one answer of a program in seconds (default 3600)")
    parser.add_argument("oracle")
    parser.add_argument("harness")
    third_program.add_arguments(parser)
    args = parser.parse_args()
    if not (0 <= args.first and 0 < args.count and args.first + args.count <= SEEDS and args.jobs > 0):
        parser.error("the seeds must lie in 0 to 2^28 - 1, and --jobs must be positive")
    third = third_program.from_arguments(parser, args, "compare_subsidy_seeds",
                                         {"first_seed": args.first, "seeds": args.count, "heights": list(HEIGHTS)})
    return third_program.guarded(third, lambda: run(args, third))


def version_of(program: str) -> str | None:
    """The format that `program --version` prints, or None."""
    if children.guarded():
        try:
            out = third_program.run_program(program, ["--version"], "", 120)
        except third_program.ProcessFailure:
            return None
    else:
        version = subprocess.run([program, "--version"], capture_output=True, text=True)
        if version.returncode != 0:
            return None
        out = version.stdout
    try:
        return json.loads(out).get("format")
    except (ValueError, AttributeError):
        return None


def merge_third(third, state: dict) -> None:
    """Add the third-program counts of one worker result to the coverage of `third`."""
    for key, number in state["counts"].items():
        outcome, pairs, failed = json.loads(key)
        third.coverage.count(OP, "stream", outcome, dict(pairs), failed, number)
    for agree, number in state["baseline"].items():
        for _ in range(number):
            third.coverage.baseline(OP, "stream", agree)
    for failure in state["failures"]:
        third.fail(failure["code"], "subsidy seeds", failure["message"])
    # The failures beyond those listed still count.
    third.failure_count += state["failure_count"] - len(state["failures"])
    metadata = state["metadata"]
    if metadata:
        entry = third.coverage.metadata.setdefault(OP, {})
        entry["redraw_cases"] = entry.get("redraw_cases", 0) + metadata.get("redraw_cases", 0)
        entry["largest_redraws"] = max(entry.get("largest_redraws", 0), metadata.get("largest_redraws", 0))
        if metadata.get("boost_versions"):
            entry["boost_versions"] = sorted(set(entry.get("boost_versions", [])) | set(metadata["boost_versions"]))


def results(pool, jobs):
    """The worker results in the order they end. In the third-program mode the main thread waits in
    slices with a checkpoint, so a signal stops the run."""
    iterator = pool.imap_unordered(run_range, jobs)
    if not children.guarded():
        yield from iterator
        return
    while True:
        children.checkpoint()
        try:
            yield iterator.next(timeout=children.SLICE)
        except multiprocessing.TimeoutError:
            continue
        except StopIteration:
            return


def run(args, third) -> int:
    """The comparison of `main`; returns the number of failures of the references."""
    for program, expected in ((args.oracle, ORACLE_FORMAT), (args.harness, ORACLE_FORMAT + "-core-projection")):
        found = version_of(program)
        if found != expected:
            print(f"FAIL VERSION {program} --version must give the format {expected}, got {found!r}")
            return 1
    peer = None
    if third:
        third.references = {"lean": {"program": args.oracle, "format": ORACLE_FORMAT},
                            "core": {"program": args.harness, "format": ORACLE_FORMAT + "-core-projection"}}
        requests = len(HEIGHTS) * -(-args.count // BATCH)
        if not third.supports(OP):
            third.coverage.count(OP, "stream", "unsupported_operation", number=requests)
        elif not third.handshake(min(args.timeout, 120)):
            third.coverage.count(OP, "stream", "not_run", number=requests)
        else:
            peer = (third.program, third.args, third.name)

    started = time.time()
    # Each job is a whole number of requests, so a worker returns to the pool often.
    step = BATCH * 16
    # In the third-program mode every job runs its references through children.py, also when the
    # third program gets no request.
    jobs = [(args.oracle, args.harness, first, min(step, args.first + args.count - first))
            + ((args.timeout, peer) if third else ())
            for first in range(args.first, args.first + args.count, step)]
    summary = {"first_seed": args.first, "seeds": args.count, "heights": list(HEIGHTS), "cases": 0,
               "failures": 0, "redraws": {str(h): {} for h in HEIGHTS}, "boost": []}
    reports = []
    # In the third-program mode a worker ends after one job. A worker that a stop reached inside a job
    # returns its mark and ends, so the pool can end too.
    # The workers of the third-program mode start from the server of `forkserver`, not by `fork`. A
    # worker made by `fork` would inherit the main process's guard of children.py: its handlers,
    # which only record a signal, its registry of children and its lock.
    context = multiprocessing.get_context("forkserver") if third else multiprocessing
    with context.Pool(args.jobs, maxtasksperchild=1 if third else None) as pool:
        for done, result in enumerate(results(pool, jobs), start=1):
            if "stopped" in result:
                raise children.Stopped(result["stopped"])
            if "third" in result:
                merge_third(third, result["third"])
            summary["cases"] += result["cases"]
            summary["failures"] += len(result["failures"])
            reports.extend(result["failures"][:MAX_REPORTS - len(reports)])
            for version in result["boost"]:
                if version not in summary["boost"]:
                    summary["boost"].append(version)
            for height, histogram in result["redraws"].items():
                for redraws, count in histogram.items():
                    total = summary["redraws"][height]
                    total[redraws] = total.get(redraws, 0) + count
            if done % 32 == 0 or done == len(jobs):
                print(f"progress: {done}/{len(jobs)} jobs, {summary['cases']} cases, "
                      f"{summary['failures']} failures, {time.time() - started:.0f} s", flush=True)
    summary["redraws"] = {h: dict(sorted(v.items(), key=lambda kv: int(kv[0]))) for h, v in summary["redraws"].items()}
    summary["largest_redraws"] = max((int(r) for v in summary["redraws"].values() for r in v), default=None)
    summary["seconds"] = round(time.time() - started)
    summary["first_failures"] = reports
    expected = len(HEIGHTS) * args.count
    if summary["cases"] != expected:
        summary["failures"] += 1
        reports.append({"error": f"{summary['cases']} cases, expected {expected}"})
    for report in reports:
        print(f"FAIL {json.dumps(report)}")
    text = json.dumps(summary, indent=2)
    print(text)
    if args.output:
        directory = pathlib.Path(args.output)
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "summary.json").write_text(text + "\n")
    print("PASS" if summary["failures"] == 0 else f"FAIL: {summary['failures']} failures")
    return summary["failures"]


if __name__ == "__main__":
    sys.exit(main())
