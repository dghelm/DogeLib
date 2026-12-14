#!/usr/bin/env python3
"""Self-test of scripts/impact_candidates.py and scripts/impact_run.py.

Usage: python3 -I scripts/test_impact.py <proposal-test-oracle>

`proposal-test-oracle` is the test build of the proposal executable, which also names the two
examples of the framework. Check 4 runs both examples and `RelativeLockTime` through it, check 5
runs `No64ByteTransactions`, and check 6 runs `AuxPowCoinbaseBranchBound`.

It needs no Dogecoin Core and no download. The checks:

1. Candidates on made blocks. Each case is one block with a stated script, transaction or coin,
   and a candidate set that this file states by hand from the definitions of
   scripts/impact_candidates.py. A byte `0xb9` inside push data and an opcode after a truncated
   push are not instructions. A P2SH redeem script and a missing coin make a candidate. The
   sequence and cutoff cases sit at each boundary of their definitions.
2. The checks of a run, on made responses: a correct response passes, and each planted fault
   fails. The faults are a changed block outside the list, a change from rejected to accepted, an
   acceptance with other coin changes, a revised object with the wrong `active`, a revised object
   that differs with no activation, a block that the baseline rejects, another baseline response,
   and a candidate with another expected verdict. A response must also cover the requested blocks:
   an empty response, a truncated one, a record of another height or another block, and a response
   that leaves the arithmetic domain fail.
3. A list that git does not track is refused.
4. The proposal executable, through its snapshot path, on five made blocks: one change of each
   kind of candidate. They are a negative operand of `OP_NOP10`, of `OP_NOP4` and of `OP_CSV`, a
   sequence lock that is one block short, and a lock time at the median time past. The candidate
   scan lists each block. The run check passes with that list, and fails with the empty list.
   With no activation height, case 1 passes.
5. `No64ByteTransactions` (design record 0017, section 10.2), through the same path: a made block
   with one spend of 64 bytes. scripts/size64_candidates.py lists the block, and the executable
   changes it from accepted to rejected, with the rule and the position of the spend. The run
   check passes with that list, and fails with the empty list. The same block with one byte more
   in the spend is no candidate and no changed block.
6. `AuxPowCoinbaseBranchBound` (design record 0018, stage 3, exit condition 8), through the same
   path: a made block whose header has an AuxPoW with a coinbase branch of 31 hashes.
   scripts/auxpow_branch_counts.py lists the block, and the executable changes it from accepted to
   rejected, with the rule and the length. The run check passes with that list, and fails with the
   empty list. The same block with 30 hashes is no candidate and no changed block.

Every made block is a range request with a `blocks_file` and a `coins_file`, so the scan reads it
through `listing`, the code path of the ranges.
"""

import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import auxpow_branch_counts
import auxpow_made_blocks
import impact_candidates as cands
import impact_run
import replay_blocks
import size64_candidates
from oracle_block_check import transaction, txin, txout
from oracle_block_validate import Base, Coins, coin_id, file_record, p2sh, push, snapshot_of, snapshot_request, spend

OP_0, OP_1, OP_1NEGATE, OP_NOP10, OP_NOP4, OP_CSV, OP_DROP = 0x00, 0x51, 0x4f, 0xb9, 0xb3, 0xb2, 0x75
VV, FL, RLT = "ExampleVersionVerify", "ExampleFaultyLocktime", "RelativeLockTime"
HEIGHT = 1034382
failures = []


def check(condition: bool, message: str) -> bool:
    print(("ok:   " if condition else "FAIL: ") + message)
    if not condition:
        failures.append(message)
    return condition


def made(directory: Path, name: str, txs: list[bytes], coins: Coins, height: int = HEIGHT,
         version: int | None = None) -> dict:
    """A range request with one block of the transactions on the rule-change block at `height`.

    The request has the form of a range request of scripts/impact_run.py: the block in a
    `blocks_file`, the coins in a `dogelib-coins/1` snapshot as `coins_file`, and the chain view of
    the committed block. So the scan reads it through `listing`, the code path of the ranges."""
    base = Base(height)
    raw = base.block([base.coinbase()] + txs)
    blocks = directory / f"{name}.bin"
    blocks.write_bytes(file_record(height, raw))
    snapshot = directory / f"{name}.coins"
    snapshot.write_bytes(snapshot_of(coins.json()))
    return snapshot_request(base.request([raw], coins), blocks, snapshot)


def candidate_rules(request: dict) -> dict:
    """The rules of the candidate reasons of the block, for each revision, from `listing`."""
    value = cands.listing("made", request)
    return {name: sorted({r["rule"] for c in entry["candidates"] for r in c["reasons"]})
            for name, entry in value["revisions"].items()}


def candidate_cases(directory: Path) -> None:
    def case(name, expected, script_sig=b"", script=bytes([OP_1]), *, coin=True, version=1, lock=0,
             sequence=0xffffffff):
        coins = Coins()
        point = coins.add(coin_id(1), 0, 1000, script) if coin else coin_id(2) + bytes(4)
        if not coin:
            coins.add(coin_id(3), 0, 1000)
        tx = transaction([txin(point, script_sig, sequence)], [txout(1)], version=version, lock=lock)
        got = candidate_rules(made(directory, name.replace(" ", "-").replace(",", ""), [tx], coins))
        want = {VV: [], FL: [], RLT: [], **expected}
        check(got == want, f"candidates: {name}: {got}")

    case("no rule", {})
    case("OP_NOP10 in the scriptSig", {VV: ["opcode 0xb9"]}, script_sig=bytes([OP_1, OP_NOP10]))
    case("0xb9 inside push data", {}, script_sig=push(bytes([OP_NOP10, OP_NOP4, OP_CSV])))
    case("OP_NOP4 in the scriptPubKey", {FL: ["opcode 0xb3"]}, script=bytes([OP_1, OP_NOP4]))
    case("OP_NOP10 after a truncated push", {}, script=bytes([0x05, OP_NOP10]))
    case("OP_NOP10 after a truncated PUSHDATA1", {}, script=bytes([0x4c]))
    case("OP_NOP10 before a truncated push", {VV: ["opcode 0xb9"]}, script=bytes([OP_NOP10, 0x05, 0x01]))
    redeem = bytes([OP_1, OP_CSV, OP_DROP, OP_1])
    case("OP_CSV in a P2SH redeem script", {RLT: ["opcode 0xb2"]}, script_sig=push(b"\x01") + push(redeem),
         script=p2sh(redeem))
    case("a redeem script after a non-push opcode", {}, script_sig=bytes([OP_1, OP_DROP]) + push(redeem),
         script=p2sh(redeem))
    case("a missing coin", {VV: ["missing coin"], FL: ["missing coin"], RLT: ["missing coin"]}, coin=False)
    case("version 2, sequence 0", {RLT: ["sequence"]}, version=2, sequence=0)
    case("version 2, sequence with bit 31 set", {}, version=2, sequence=0x80000000)
    case("version 1, sequence 0", {}, version=1, sequence=0)
    case("version 0xffffffff, sequence 0", {RLT: ["sequence"]}, version=0xffffffff, sequence=0)
    base = Base(HEIGHT)
    median = cands.median_time_past([e["time"] for e in sorted(base.chain, key=lambda e: e["height"])])
    block_time = int.from_bytes(base.header[68:72], "little")
    check(median < block_time, f"the made block's time {block_time} is above the median {median}")
    case("lock time at the median", {RLT: ["cutoff"]}, lock=median, sequence=0)
    case("lock time one below the block time", {RLT: ["cutoff"]}, lock=block_time - 1, sequence=0)
    case("lock time at the block time", {}, lock=block_time, sequence=0)
    case("lock time one below the median", {}, lock=median - 1, sequence=0)
    case("lock time at the median, final sequence", {}, lock=median, sequence=0xffffffff)
    # An output that holds OP_CSV, spent by a later transaction of the same block.
    coins = Coins()
    first = spend([coins.add(coin_id(1), 0, 1000)], [txout(1, bytes([OP_1, OP_CSV]))])
    created = cands.parse_tx(first)["txid"] + bytes(4)
    second = spend([created], [txout(1)])
    result = cands.listing("made", made(directory, "opcode-output", [first, second], coins))
    outputs = result["opcode_outputs"]
    check(len(outputs) == 1 and outputs[0]["spent_at"] == HEIGHT and result["counts"]["opcode_spends"] == 1
          and [c["height"] for c in result["revisions"][RLT]["candidates"]] == [HEIGHT],
          f"candidates: an opcode output that the block spends: {outputs}, {result['counts']['opcode_spends']} spends")


def record(height, valid=True, verdict="accepted", active=True, digest="aa", revised_digest=None, reason=None):
    revised = {"active": active, "verdict": verdict, "step": None if verdict == "accepted" else "ConnectBlock",
               "reject_reason": reason, "tx": None, "input": None, "script_error": None, "mandatory": None,
               "reason": None, "changes_digest_hex": (digest if revised_digest is None else revised_digest)
               if verdict == "accepted" else None}
    return {"height": height, "hash_display": f"{height:064x}", "valid": valid, "reject_reason": None,
            "changes_digest_hex": digest, "revised": revised}


def response(records):
    return {"id": "x", "ok": {"blocks": records, "set_digest_hex": "dd", "set_coins": 1}}


def run_checks() -> None:
    active = {"name": VV, "variant": None, "activation_height": 0}
    inactive = {**active, "activation_height": None}
    listed = {"candidates": [{"height": 2, "hash": "", "reasons": []}]}
    empty = {"candidates": []}
    request = {}

    def outcome(answer, revision, candidates, baseline=None, blocks=None):
        # The checks above the coverage checks request exactly the blocks of their response.
        if blocks is None:
            blocks = [(r["height"], r["hash_display"]) for r in answer["ok"]["blocks"]]
        try:
            impact_run.check_response(answer, request, revision, candidates, baseline, blocks)
            return None
        except impact_run.ImpactError as error:
            return str(error)

    good = response([record(1), record(2, verdict="rejected", reason="x")])
    check(outcome(good, active, listed) is None, "run check: a change of a candidate passes")
    check(outcome(good, active, empty) is not None, "run check: a changed block outside the list fails")
    relaxed = response([record(1), record(2, valid=False, verdict="accepted")])
    check(outcome(relaxed, active, listed) is not None, "run check: a change from rejected to accepted fails")
    other = response([record(1, revised_digest="bb")])
    check(outcome(other, active, empty) is not None, "run check: an acceptance with other coin changes fails")
    check(outcome(response([record(1, active=False)]), active, empty) is not None,
          "run check: a revised object with the wrong active fails")
    plain = response([record(1, active=False), record(2, active=False)])
    check(outcome(plain, inactive, empty) is None, "run check: case 1 passes when each revised object agrees")
    differs = response([record(1, active=False), record(2, active=False, verdict="rejected", reason="x")])
    check(outcome(differs, inactive, listed) is not None, "run check: case 1 fails on a revised object that differs")
    check(outcome(response([record(1, valid=False, verdict="rejected", active=False)]), inactive, empty) is not None,
          "run check: a block that the baseline rejects fails")
    baseline = {"ok": {**good["ok"], "blocks": [{k: v for k, v in r.items() if k != "revised"} for r in good["ok"]["blocks"]]}}
    check(outcome(good, active, listed, baseline) is None, "run check: the recorded baseline response passes")
    changed_baseline = json.loads(json.dumps(baseline))
    changed_baseline["ok"]["set_digest_hex"] = "ee"
    check(outcome(good, active, listed, changed_baseline) is not None, "run check: another baseline response fails")
    expected = {"candidates": [{"height": 2, "hash": "", "reasons": [], "expected": {"verdict": "accepted"}}]}
    check(outcome(good, active, expected) is not None, "run check: a candidate with another expected verdict fails")
    # The response must cover the requested blocks: one record for each, with its height and hash.
    requested = [(1, f"{1:064x}"), (2, f"{2:064x}")]
    plain_ok = response([record(1), record(2)])
    check(outcome(plain_ok, active, empty, blocks=requested) is None, "run check: a complete response passes")
    check(outcome(response([]), active, empty, blocks=requested) is not None, "run check: an empty response fails")
    check(outcome(response([record(1)]), active, empty, blocks=requested) is not None,
          "run check: a truncated response fails")
    check(outcome(response([record(1), record(3)]), active, empty, blocks=requested) is not None,
          "run check: a record of another height fails")
    wrong_hash = response([record(1), {**record(2), "hash_display": "ff" * 32}])
    check(outcome(wrong_hash, active, empty, blocks=requested) is not None, "run check: a record of another block fails")
    early = response([record(1), record(2)])
    early["ok"]["out_of_domain_at"] = 2
    check(outcome(early, active, empty, blocks=requested) is not None,
          "run check: a response that leaves the arithmetic domain fails")


def tracked_check(directory: Path) -> None:
    stray = ROOT / "build" / "test-impact-untracked.json"
    stray.parent.mkdir(exist_ok=True)
    stray.write_text("{}\n")
    try:
        impact_run.committed(stray)
        check(False, "a list that git does not track is refused")
    except impact_run.ImpactError:
        check(True, "a list that git does not track is refused")
    finally:
        stray.unlink()


def proposal_run(directory: Path, proposal: str) -> None:
    """Each kind of candidate in a made block that the revision rejects, through the snapshot path of the proposal executable.

    Each expected change is stated by hand from the rule. `OP_1NEGATE OP_NOP10 OP_1` and
    `OP_1NEGATE OP_NOP4 OP_1` give the negative operand of each example. `OP_1NEGATE OP_CSV OP_1`
    gives the negative operand of BIP 112. A version-2 spend with the sequence 2 of a coin at the
    height below the block is one block short of its lock (BIP 68). A lock time at the median time
    past, with an input that is not final, is final at the baseline cutoff, the block time, and not
    final at the revised cutoff, the median (BIP 113)."""
    base = Base(HEIGHT)
    median = cands.median_time_past([e["time"] for e in sorted(base.chain, key=lambda e: e["height"])])

    def planted(name, revision, script=bytes([OP_1]), *, version=1, lock=0, sequence=0xffffffff, coin_height=100000):
        coins = Coins()
        point = coins.add(coin_id(1), 0, 1000, script, height=coin_height)
        tx = transaction([txin(point, b"", sequence)], [txout(1)], version=version, lock=lock)
        return name, revision, made(directory, name, [tx], coins)

    cases = [planted("nop10", VV, bytes([OP_1NEGATE, OP_NOP10, OP_1])),
             planted("nop4", FL, bytes([OP_1NEGATE, OP_NOP4, OP_1])),
             planted("csv", RLT, bytes([OP_1NEGATE, OP_CSV, OP_1])),
             planted("sequence", RLT, version=2, sequence=2, coin_height=HEIGHT - 1),
             planted("cutoff", RLT, lock=median, sequence=0)]
    variants = {VV: None, FL: "corrected", RLT: None}
    for name, revision_name, request in cases:
        listing = cands.listing(name, request)["revisions"][revision_name]["candidates"]
        check([c["height"] for c in listing] == [HEIGHT], f"proposal run {name}: the scan lists the made block")
        for activation, candidates, passes, what in ((0, listing, True, "a listed change"),
                                                     (0, [], False, "the same change without the list fails"),
                                                     (None, [], True, "case 1 with no activation height")):
            revision = {"name": revision_name, "variant": variants[revision_name], "activation_height": activation}
            answer, _ = replay_blocks.run(proposal, {**request, "id": "made", "revision": revision},
                                          directory / "response.json", 600)
            try:
                report = impact_run.check_response(answer, request, revision, {"candidates": candidates}, None,
                                                   impact_run.requested_blocks(request))
                check(passes and report["changed_blocks"] == (1 if activation is not None else 0),
                      f"proposal run {name}: {what}: {report['changed']}")
            except impact_run.ImpactError as error:
                check(not passes, f"proposal run {name}: {what} ({error})")


def size_run(directory: Path, proposal: str) -> None:
    """A spend of 64 bytes in a made block, through the snapshot path of the proposal executable.

    The spend has one input with an empty `scriptSig` and one output: 10 + 41 + 9 bytes and the
    `scriptPubKey`. With a `scriptPubKey` of 4 bytes it has 64 bytes, and the rule rejects the block
    at the position 1. With 5 bytes it has 65, and the rule does not apply."""
    name = size64_candidates.REVISION

    def planted(label, script):
        coins = Coins()
        tx = spend([coins.add(coin_id(1), 0, 1000)], [txout(1, script)])
        check(len(tx) == 60 + len(script), f"size run {label}: the spend has {60 + len(script)} bytes")
        request = made(directory, label, [tx], coins)
        return request, size64_candidates.listing(label, Path(request["blocks_file"]), "range request")

    request, listing = planted("size64", bytes([OP_1] * 4))
    check([(c["height"], c["transactions"]) for c in listing["candidates"]] == [(HEIGHT, [1])] and
          listing["counts"]["size64_transactions"] == 1, "size run size64: the scan lists the made block and the spend")
    listed = cands.entry(listing, name)
    for activation, candidates, passes, what in ((0, listed, True, "a listed change"),
                                                 (0, {"candidates": []}, False, "the same change without the list fails"),
                                                 (None, {"candidates": []}, True, "case 1 with no activation height")):
        revision = {"name": name, "variant": None, "activation_height": activation}
        answer, _ = replay_blocks.run(proposal, {**request, "id": "made", "revision": revision},
                                      directory / "response.json", 600)
        try:
            report = impact_run.check_response(answer, request, revision, candidates, None,
                                               impact_run.requested_blocks(request))
            changed = report["changed"]
            good = passes and len(changed) == (1 if activation is not None else 0)
            if good and changed:
                good = (changed[0]["rule"], changed[0]["step"], changed[0]["tx"]) == ("size64", "blockTxTest", 1)
            check(good, f"size run size64: {what}: {changed}")
        except impact_run.ImpactError as error:
            check(not passes, f"size run size64: {what} ({error})")
    request, listing = planted("size65", bytes([OP_1] * 5))
    check(listing["candidates"] == [] and listing["counts"]["sizes"]["65"] == 1,
          "size run size65: the scan lists no candidate")
    revision = {"name": name, "variant": None, "activation_height": 0}
    answer, _ = replay_blocks.run(proposal, {**request, "id": "made", "revision": revision}, directory / "response.json", 600)
    try:
        report = impact_run.check_response(answer, request, revision, cands.entry(listing, name), None,
                                           impact_run.requested_blocks(request))
        check(report["changed_blocks"] == 0, "size run size65: no block changes")
    except impact_run.ImpactError as error:
        check(False, f"size run size65: no block changes ({error})")


def branch_run(directory: Path, proposal: str) -> None:
    """A header with a coinbase branch of 31 hashes in a made block, through the snapshot path of the proposal executable.

    scripts/auxpow_made_blocks.py builds the block at height 371,337 on its made view, with no proof
    of work. The request has `check_pow` false, so the baseline accepts the block. The rule rejects
    a coinbase branch of more than 30 hashes: 31 hashes change the block, and 30 hashes do not."""
    name = auxpow_branch_counts.REVISION

    def planted(label, length):
        raw = auxpow_made_blocks.made_block(length)
        blocks = directory / f"{label}.bin"
        blocks.write_bytes(file_record(auxpow_made_blocks.HEIGHT, raw))
        snapshot = directory / f"{label}.coins"
        snapshot.write_bytes(snapshot_of([]))
        request = snapshot_request(auxpow_made_blocks.request([raw]), blocks, snapshot)
        return request, auxpow_branch_counts.listing(label, blocks, "range request")

    request, listing = planted("branch31", 31)
    check([(c["height"], c["coinbase_branch_length"]) for c in listing["candidates"]] ==
          [(auxpow_made_blocks.HEIGHT, 31)] and listing["counts"]["coinbase_branch"] == {"31": 1},
          "branch run branch31: the count lists the made block and the length 31")
    listed = cands.entry(listing, name)
    for activation, candidates, passes, what in ((0, listed, True, "a listed change"),
                                                 (0, {"candidates": []}, False, "the same change without the list fails"),
                                                 (None, {"candidates": []}, True, "case 1 with no activation height")):
        revision = {"name": name, "variant": None, "activation_height": activation}
        answer, _ = replay_blocks.run(proposal, {**request, "id": "made", "revision": revision},
                                      directory / "response.json", 600)
        try:
            report = impact_run.check_response(answer, request, revision, candidates, None,
                                               impact_run.requested_blocks(request))
            changed = report["changed"]
            good = passes and len(changed) == (1 if activation is not None else 0)
            if good and changed:
                good = (changed[0]["rule"], changed[0]["step"], changed[0]["revised"]) == \
                    ("coinbase_branch_too_long", "headerTest", "rejected")
            check(good, f"branch run branch31: {what}: {changed}")
        except impact_run.ImpactError as error:
            check(not passes, f"branch run branch31: {what} ({error})")
    request, listing = planted("branch30", 30)
    check(listing["candidates"] == [] and listing["counts"]["coinbase_branch"] == {"30": 1},
          "branch run branch30: the count lists no candidate")
    revision = {"name": name, "variant": None, "activation_height": 0}
    answer, _ = replay_blocks.run(proposal, {**request, "id": "made", "revision": revision}, directory / "response.json", 600)
    try:
        report = impact_run.check_response(answer, request, revision, cands.entry(listing, name), None,
                                           impact_run.requested_blocks(request))
        check(report["changed_blocks"] == 0, "branch run branch30: no block changes")
    except impact_run.ImpactError as error:
        check(False, f"branch run branch30: no block changes ({error})")
    # A candidate that the revision accepts fails the run check: the list of 31 hashes with the block of 30.
    listed = {"candidates": [{"height": auxpow_made_blocks.HEIGHT,
                              "expected": {"verdict": "rejected", "step": "headerTest",
                                           "rule": "coinbase_branch_too_long", "coinbase_branch_length": 31}}]}
    try:
        impact_run.check_response(answer, request, revision, listed, None, impact_run.requested_blocks(request))
        check(False, "branch run branch30: a candidate that the revision accepts fails")
    except impact_run.ImpactError:
        check(True, "branch run branch30: a candidate that the revision accepts fails")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.split("\n\n")[1])
        return 2
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        candidate_cases(directory)
        run_checks()
        tracked_check(directory)
        proposal_run(directory, sys.argv[1])
        size_run(directory, sys.argv[1])
        branch_run(directory, sys.argv[1])
    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("impact tools: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
