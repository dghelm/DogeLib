#!/usr/bin/env python3
"""Replay mainnet blocks from the genesis block through `block.validate`, in the oracle and in Core.

Usage:
  python3 -I scripts/replay_blocks.py [--last HEIGHT] [--timeout SECONDS] --output DIR
      <dogelib-oracle> <core-oracle> FIXTURE...

Each FIXTURE is a directory of scripts/fetch_blocks.py or scripts/fetch_release_blocks.py, with
`blocks.bin`, `manifest.json` and `SHA256SUMS`. Together, in the order given, the fixtures must
hold the consecutive heights from 0. With `--last HEIGHT` the replay stops after that height.

This is the gate outside CI of design record 0010, section 5, exit condition 1: the replay from
the genesis block to height 145,000, the whole random-reward era. The two programs must accept
every block and agree on each block record, on the digest of each block's coin changes, and on
each digest and each total value of the whole coin set (docs/oracle.md, "Block validation").
Each total value must also be at most the sum of the subsidies of the heights from 1 to its
height, the bound of `chain_issuance_bound`.

The script works in five steps:

1. It checks each fixture as `scripts/fetch_blocks.py --check` does, without a network
   connection. It then requires that every block has the label `pinned`: the block hash equals a
   value that the repository pins, and the Merkle root of the block's transaction IDs is the root
   of its header. The pinned values of heights 0 to 144,999 are the committed previous-block
   hashes, and the value of height 145,000 is a checkpoint of Core.
2. It writes the blocks of all fixtures to `DIR/blocks.bin`, in the format of the fixtures.
3. It sends each program one request, with `blocks_file` set to that file, the empty chain and
   the empty coin set. Core runs first, because it is faster. Each program reads the file one
   block at a time. The oracle writes each thousandth accepted height to standard error.
4. It compares the two responses with the comparison of scripts/compare_core.py, and requires
   that the accepted hashes are the hashes of the fixtures, at the heights from 0.
5. It sends both programs `block.subsidy` requests for each height from 1, on the hash of the
   block before it, and requires equal subsidies. Each total value of the oracle's response
   must be at most the sum of the subsidies up to its height.

It writes the two responses and `summary.json` to DIR. The exit status is 0 only when the two
programs agree and accept every block.

With --third PATH, --third-format LABEL, --third-ops OP[,OP...] and --third-summary FILE, a third
program also answers the request and the subsidy requests of step 5, when it declares their
operations (docs/core-harness.md, "The third program"). Its responses are compared with both
programs, and the bound of step 5 must hold on its own total values. Without `block.subsidy`, its
bound is unavailable. Every program then starts through scripts/children.py.

Run the long replay on one core at low priority, and register it in the lane's STATUS.md:

  taskset -c 7 nice -n 19 python3 -I scripts/replay_blocks.py --output build/replay-145000 \\
      .lake/build/bin/dogelib-oracle build/core-harness/core-oracle \\
      build/mainnet-blocks/genesis-10000 build/mainnet-blocks/range-10001-145000
"""

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

# Import the helpers beside this script, including under Python's isolated mode.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import children
import fetch_blocks
import oracle_block_validate as validate
import third_program


class ReplayError(Exception):
    """A failed check of the fixtures, a failed program run or a disagreement."""


def gather(fixtures: list[str], last: int | None, target: Path, pins=None) -> tuple[list[str], str]:
    """Check the fixtures and write their blocks to `target`. Return the block hashes and the SHA-256 of the file."""
    pins = pins or fetch_blocks.Pins.load()
    hashes = []
    digest = hashlib.sha256()
    with open(target, "wb") as stream:
        for fixture in fixtures:
            try:
                verifier = fetch_blocks.check_fixture(fixture, pins)
            except fetch_blocks.FetchError as error:
                raise ReplayError(f"fixture check: {error}") from None
            records = verifier.blocks
            for record, (height, raw) in zip(records, fetch_blocks.read_blocks(Path(fixture) / fetch_blocks.BLOCKS_FILE)):
                if last is not None and len(hashes) > last:
                    break
                if record["height"] != height or height != len(hashes):
                    raise ReplayError(f"{fixture}: height {height} follows height {len(hashes) - 1}")
                if record["auth"] != "pinned":
                    raise ReplayError(f"{fixture}: the block at height {height} has no pinned hash")
                data = height.to_bytes(4, "little") + len(raw).to_bytes(4, "little") + raw
                stream.write(data)
                digest.update(data)
                hashes.append(record["hash"])
    if not hashes:
        raise ReplayError("the fixtures have no block")
    if last is not None and len(hashes) != last + 1:
        raise ReplayError(f"the fixtures end at height {len(hashes) - 1}, below --last {last}")
    return hashes, digest.hexdigest()


def run(program: str, request: dict, response: Path, timeout: float | None) -> tuple[dict, float]:
    """Send one request to `program`, keep its response line in `response`, and return it with the seconds."""
    start = time.monotonic()
    data = (json.dumps(request, sort_keys=True) + "\n").encode()
    with open(response, "wb") as out:
        try:
            if children.guarded():
                # The third-program mode: every program starts through children.py.
                child = children.spawn([program], stdin=subprocess.PIPE, stdout=out)
                try:
                    children.communicate(child, data, timeout)
                finally:
                    children.reap(child)
                returncode = child.returncode
            else:
                returncode = subprocess.run([program], input=data, stdout=out, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            raise ReplayError(f"{program} did not finish within {timeout} seconds") from None
        except OSError as error:
            raise ReplayError(f"{program}: {type(error).__name__}") from None
    seconds = time.monotonic() - start
    if returncode != 0:
        raise ReplayError(f"{program} exited with status {returncode}")
    lines = response.read_text().splitlines()
    if len(lines) != 1:
        raise ReplayError(f"{program}: {len(lines)} response lines to one request")
    try:
        answer = json.loads(lines[0])
    except ValueError:
        raise ReplayError(f"{program}: the response is not JSON") from None
    if not isinstance(answer, dict) or answer.get("id") != request["id"]:
        raise ReplayError(f"{program}: the response does not have the id of the request")
    return answer, seconds


def run_stream(program: str, requests: list[dict], timeout: float | None) -> list[dict]:
    """Send `requests` to one process of `program`, one per line, and return the responses in order."""
    data = "".join(json.dumps({**req, "id": f"s{i}"}, sort_keys=True) + "\n" for i, req in enumerate(requests))
    try:
        if children.guarded():
            # The third-program mode: every program starts through children.py.
            done = children.run([program], data=data.encode(), timeout=timeout)
        else:
            done = subprocess.run([program], input=data.encode(), capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise ReplayError(f"{program} did not finish within {timeout} seconds") from None
    except OSError as error:
        raise ReplayError(f"{program}: {type(error).__name__}") from None
    lines = done.stdout.decode().splitlines()
    if done.returncode != 0 or len(lines) != len(requests):
        raise ReplayError(f"{program}: status {done.returncode}, {len(lines)} responses to {len(requests)} requests")
    try:
        answers = [json.loads(line) for line in lines]
    except ValueError:
        raise ReplayError(f"{program}: a response is not JSON") from None
    if any(not isinstance(a, dict) or a.get("id") != f"s{i}" for i, a in enumerate(answers)):
        raise ReplayError(f"{program}: the responses do not have the ids of the requests")
    return answers


def third_validate(third, request: dict, ours: dict, core: dict, agree: bool, timeout: float | None,
                   context: str) -> dict | None:
    """The third program on one `block.validate` request of a driver, after the references.

    Records the baseline of the references and judges the third response against both. Returns the
    third program's projected `ok` object when the response was compared and passed, else None."""
    op = "block.validate"
    third.coverage.baseline(op, "stream", agree)
    judged = third.compare_requests([request], [ours], [core], "stream", context,
                                    timeout if timeout is not None else 1e9)
    if 0 not in judged:
        return None
    judgement, resp = judged[0]
    projected = third_program.project(request, resp)[0]
    if judgement.outcome != "compared" or judgement.failure or not isinstance(projected.get("ok"), dict):
        return None
    third.coverage.add_work(op, "stream", "block_records_compared", len(projected["ok"].get("blocks", [])))
    return projected["ok"]


def replay(oracle: str, harness: str, fixtures: list[str], output: Path, last: int | None = None,
           timeout: float | None = None, pins=None, log=lambda text: print(text, flush=True), third=None) -> dict:
    """Run the five steps, and return the summary. Raise `ReplayError` on any failure.

    With `third`, the third program also answers the request of `block.validate` and the subsidy
    requests of the issuance bound, after the references. A failure of the references still raises."""
    output.mkdir(parents=True, exist_ok=True)
    blocks = output / fetch_blocks.BLOCKS_FILE
    hashes, sha256 = gather(fixtures, last, blocks, pins)
    log(f"fixtures: heights 0 to {len(hashes) - 1}, every block pinned, {blocks.stat().st_size} bytes, SHA-256 {sha256}")
    request = {**validate.request([], check_pow=True, mode="allow_witness"), "id": "replay", "blocks_file": str(blocks)}
    del request["blocks_hex"]
    validate.EXPECTATIONS[validate.key(request)] = {"error": None, "accepted": hashes}
    core, core_seconds = run(harness, request, output / "core-response.json", timeout)
    log(f"Core: {core_seconds:.0f} seconds")
    ours, oracle_seconds = run(oracle, request, output / "oracle-response.json", timeout)
    log(f"oracle: {oracle_seconds:.0f} seconds")
    failure = validate.compare(request, ours, core)
    validated = third_validate(third, request, ours, core, failure is None, timeout, "replay") if third else None
    if failure:
        raise ReplayError(f"{failure[0]}: {failure[1]}")
    records = ours["ok"]["blocks"]
    if len(records) != len(hashes):
        raise ReplayError(f"{len(records)} block records for {len(hashes)} blocks")
    subsidy_requests = validate.issuance_requests(request, ours["ok"])
    lean_answers = run_stream(oracle, subsidy_requests, timeout)
    core_answers = run_stream(harness, subsidy_requests, timeout)
    failure, issuance = validate.issuance_bound(request, ours["ok"], subsidy_requests, lean_answers, core_answers)
    if third:
        sent = [{**r, "id": f"s{i}"} for i, r in enumerate(subsidy_requests)]
        for r in sent:
            third.coverage.baseline(r["op"], "issuance", failure is None)
        third.issuance(request, validated, sent, lean_answers, core_answers,
                       timeout if timeout is not None else 1e9)
    if failure:
        raise ReplayError(f"{failure[0]}: {failure[1]}")
    summary = {
        "first": 0, "last": len(hashes) - 1, "blocks": len(records),
        "blocks_sha256": sha256,
        "last_hash": hashes[-1],
        "spent": sum(record["spent"] for record in records),
        "created": sum(record["created"] for record in records),
        "set_digests": sum(record["set_digest_hex"] is not None for record in records) + 1,
        "set_coins": ours["ok"]["set_coins"],
        "set_digest_hex": ours["ok"]["set_digest_hex"],
        "set_value": issuance["set_value"],
        "subsidy_sum": issuance["subsidy_sum"],
        "subsidy_sum_minus_set_value": issuance["difference"],
        "bound_points": issuance["bound_points"],
        "oracle_seconds": round(oracle_seconds), "core_seconds": round(core_seconds),
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--last", type=int, metavar="HEIGHT", help="stop after this height")
    parser.add_argument("--timeout", type=float, metavar="SECONDS", help="for each program run; no limit by default")
    parser.add_argument("--output", required=True, metavar="DIR")
    parser.add_argument("oracle")
    parser.add_argument("harness")
    parser.add_argument("fixtures", nargs="+", metavar="FIXTURE")
    third_program.add_arguments(parser)
    args = parser.parse_args(argv)
    if args.last is not None and args.last < 0:
        parser.error("--last needs a height from 0")
    third = third_program.from_arguments(parser, args, "replay_blocks", {"fixtures": args.fixtures, "last": args.last})
    return third_program.guarded(third, lambda: run_replay(args, third))


def run_replay(args, third) -> int:
    """The replay of `main`; returns 1 when a check of the references failed, else 0."""
    if third:
        third.references = {"lean": {"program": args.oracle}, "core": {"program": args.harness}}
        third.handshake(args.timeout if args.timeout is not None else 120)
    try:
        summary = replay(args.oracle, args.harness, args.fixtures, Path(args.output), args.last, args.timeout,
                         third=third)
    except ReplayError as error:
        print(f"FAIL: {error}")
        return 1
    print(f"block.validate replay: heights 0 to {summary['last']}, {summary['blocks']} blocks accepted by both programs")
    print(f"coin changes: {summary['spent']} spent, {summary['created']} created; "
          f"{summary['set_digests']} digests and total values of the whole set agree")
    print(f"coin set after height {summary['last']}: {summary['set_coins']} coins, digest {summary['set_digest_hex']}")
    print(f"total value {summary['set_value']} koinu, at most the sum of the subsidies of heights 1 to "
          f"{summary['last']}, {summary['subsidy_sum']} koinu, at {summary['bound_points']} points")
    print(f"oracle {summary['oracle_seconds']} seconds, Core {summary['core_seconds']} seconds, 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
