#!/usr/bin/env python3
"""Compare the mined AuxPoW blocks in Dogecoin Core's code, and the proposed revision
AuxPowCoinbaseBranchBound with a patched build of the Core harness (design record 0018, sections
10.2 and 10.5).

Usage:
  python3 -I scripts/compare_branch_bound.py [--mined FILE] <dogelib-oracle> <core-oracle>
  python3 -I scripts/compare_branch_bound.py [--mined FILE] --patched <core-oracle-branch-bound>
      <dogelib-oracle> <core-oracle> <dogelib-proposal-oracle>

The script has two parts, for two separate claims.

**The premise, a Core comparison.** The rule has a premise about the pin: Core accepts a header
whose AuxPoW has a coinbase branch of more than 30 hashes. Without `--patched`, the script tests
that premise on the two mined blocks of scripts/mined_auxpow_block.py. `core-oracle` is the
unpatched harness, which runs Core's own code at the pin.

1. `--check` of the mined blocks passes: each block is the block of its nonce, and the scrypt
   digest of its parent header meets the target.
2. `block.check_pow` accepts the full header of each block in both programs.
3. `block.validate` with both flags true accepts each block in both programs, with one block
   record: the same hash, digests and counts. The block with 31 hashes is the case of the premise.
4. `dogelib-oracle` refuses the argument `revision`, and `core-oracle` refuses the argument
   `coinbase_branch_bound_height`.

**The revised rule, a comparison with another implementation.** `core-oracle-branch-bound` is the
harness with one patched file of Core (scripts/build_core_harness.sh --branch-bound-patch). It is
not Core: the pin has no code of the rule, and one project wrote the patch and the Lean rule. With
`--patched`, the script also compares it with `dogelib-proposal-oracle` on four blocks. They are
the two witness blocks of scripts/auxpow_made_blocks.py with `check_pow` false, and the two mined
blocks with both flags true. Every request is a `block.validate` request.

5. The version output of the patched program has `"patched": "auxpow-coinbase-branch-bound"`, and
   the version output of `core-oracle` has no such field.
6. With no activation height, each response of the patched program equals the response of
   `core-oracle` to the same request, and each `revised` object of the proposal executable has
   the baseline verdict.
7. With the activation height 0, and with the height of the block, both programs give the verdict
   that the sentence of the rule gives: 31 hashes are rejected, and 30 hashes are accepted. For a
   rejection both must name the rule. The patched program has the reject reason
   `bad-auxpow-coinbase-branch-length` of the patch, in `ContextualCheckBlockHeader`. The proposal
   executable has the rule `coinbase_branch_too_long`, the step `headerTest` and the length 31.
8. With an activation height one above the block, both programs accept each block: both use the
   comparison "the height is at least the activation height".
9. The patched program resets the height after each request. A request without the argument, sent
   after a request with it, runs no test. So does a request after a failed request with the
   argument.
10. The comparison can fail. A planted fault of each side fails it: the patched program with a
    later activation height against the active proposal executable, and the proposal executable
    with no activation height against the active patched program. So does a response of each side
    with a changed field: another reject reason, another rule and another length. A response of
    the proposal executable with the verdict `unsupported` or with no verdict fails, and so does
    a response of the patched program whose `valid` is null or absent.

A disagreement in part 2 is not a disagreement with Core. It shows that two implementations of one
sentence differ, and the sentence of the rule decides which side is wrong.
"""

import argparse
import copy
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import auxpow_made_blocks as made
import mined_auxpow_block as mined

REVISION = "AuxPowCoinbaseBranchBound"
PATCH_REASON = "bad-auxpow-coinbase-branch-length"
RULE = "coinbase_branch_too_long"
PATCH_ARGUMENT = "coinbase_branch_bound_height"
failures = []


def check(condition: bool, message: str) -> bool:
    print(("ok:   " if condition else "FAIL: ") + message)
    if not condition:
        failures.append(message)
    return condition


def run(program: str, requests: list[dict], timeout: float) -> list[dict]:
    """The responses of one process of the program to the requests, in order."""
    text = "".join(json.dumps({**request, "id": f"r{i}"}) + "\n" for i, request in enumerate(requests))
    result = subprocess.run([program], input=text, capture_output=True, text=True, timeout=timeout)
    lines = result.stdout.splitlines()
    if result.returncode != 0 or len(lines) != len(requests):
        raise RuntimeError(f"{program}: exit status {result.returncode}, {len(lines)} responses for "
                           f"{len(requests)} requests: {result.stderr[-300:]}")
    return [json.loads(line) for line in lines]


def version(program: str) -> dict:
    return json.loads(subprocess.run([program, "--version"], capture_output=True, text=True, check=True).stdout)


def record(response: dict) -> dict | None:
    """The one block record of a `block.validate` response, or None."""
    ok = response.get("ok")
    if not isinstance(ok, dict) or not isinstance(ok.get("blocks"), list) or len(ok["blocks"]) != 1:
        return None
    return ok["blocks"][0]


def core_view(response: dict) -> dict:
    """A response without its `id` and without the Lean-only field `diagnostic` of a block record."""
    value = copy.deepcopy({key: item for key, item in response.items() if key != "id"})
    for block in (value.get("ok") or {}).get("blocks", []) if isinstance(value.get("ok"), dict) else []:
        block.pop("diagnostic", None)
        block.pop("revised", None)
    return value


def revision(height: int | None) -> dict:
    return {"name": REVISION, "variant": None, "activation_height": height}


def agree(patched: dict, proposal: dict, length: int, active: bool) -> str | None:
    """Compare one response of the patched program with one of the proposal executable.

    The result is None when both give the verdict of the rule for a coinbase branch of `length`
    hashes, and a rejection names the rule on both sides. Otherwise it is a text for the difference."""
    ours, theirs = record(proposal), record(patched)
    if ours is None or theirs is None or not isinstance(ours.get("revised"), dict):
        return "a response has no block record, or no revised object"
    revised = ours["revised"]
    rejects = active and length > made.MAX_COINBASE_BRANCH
    if revised.get("active") is not active:
        return f"the revised object has active {revised.get('active')}"
    # Each side must give exactly the verdict of the rule. A verdict `unsupported`, a missing verdict
    # and a `valid` that is not a Boolean are differences, not rejections.
    want = "rejected" if rejects else "accepted"
    if revised.get("verdict") != want:
        return f"the proposal executable says {revised.get('verdict')} for {length} hashes, not {want}"
    if theirs.get("valid") is not (not rejects):
        return f"the patched program says valid {theirs.get('valid')} for {length} hashes, not {not rejects}"
    if not rejects:
        if revised.get("rule") is not None or theirs.get("reject_reason") is not None:
            return "an accepted block names a rule or a reject reason"
        return None
    if (theirs.get("reject_reason"), theirs.get("dos"), theirs.get("reject_code")) != (PATCH_REASON, 100, 16):
        return f"the patched program rejects with {theirs.get('reject_reason')}, not with the reason of the patch"
    if (revised.get("rule"), revised.get("step"), revised.get("coinbase_branch_length")) != (RULE, "headerTest", length):
        return f"the proposal executable rejects with the rule {revised.get('rule')} and the length {revised.get('coinbase_branch_length')}"
    if revised.get("reject_reason") is not None:
        return "the rejection by the rule has a reject reason of Core"
    return None


def premise(args, blocks: dict[int, bytes]) -> list[tuple[str, int, dict]]:
    """Part 1. The result is the four requests of part 2: a name, the length and the request."""
    oracle, core = args.oracle, args.core
    for length, block in blocks.items():
        header = block[:len(block) - 1 - len(made.COINBASE)]
        request = {"op": "block.check_pow", "bytes_hex": header.hex(), "mode": "base", "network": "mainnet",
                   "selection_height": made.HEIGHT}
        ours, theirs = run(oracle, [request], args.timeout)[0], run(core, [request], args.timeout)[0]
        check(ours.get("ok", {}).get("valid") is True and theirs.get("ok", {}).get("valid") is True,
              f"premise, {length} hashes: block.check_pow accepts the mined header in both programs")
    requests = [(f"mined block, {length} hashes", length, made.request([block], check_pow=True))
                for length, block in blocks.items()]
    for name, length, request in requests:
        ours, theirs = run(oracle, [request], args.timeout)[0], run(core, [request], args.timeout)[0]
        mine, core_record = record(ours), record(theirs)
        accepted = mine is not None and core_record is not None and mine["valid"] is True and core_record["valid"] is True
        check(accepted, f"premise, {name}: block.validate with both flags true accepts it in both programs")
        check(core_view(ours) == core_view(theirs), f"premise, {name}: the two programs give one response")
    sample = requests[0][2]
    refused = run(oracle, [{**sample, "revision": revision(0)}], args.timeout)[0]
    check(refused.get("error", {}).get("kind") == "request", "dogelib-oracle refuses the argument revision")
    refused = run(core, [{**sample, PATCH_ARGUMENT: 0}], args.timeout)[0]
    check(refused.get("error", {}).get("kind") == "request",
          f"core-oracle refuses the argument {PATCH_ARGUMENT}")
    witnesses = [(f"witness block, {length} hashes", length, made.request([made.made_block(length)]))
                 for length in (31, 30)]
    return witnesses + requests


def patched_comparison(args, cases: list[tuple[str, int, dict]]) -> None:
    """Part 2."""
    core, patched, proposal = args.core, args.patched, args.proposal
    check(version(patched).get("patched") == "auxpow-coinbase-branch-bound" and "patched" not in version(core),
          "the patched program names its patch in --version, and core-oracle does not")
    for name, length, request in cases:
        # 6. No activation height.
        plain = run(core, [request], args.timeout)[0]
        check(core_view(run(patched, [request], args.timeout)[0]) == core_view(plain) and record(plain)["valid"] is True,
              f"{name}, no activation height: the patched program gives the response of core-oracle, an acceptance")
        inactive = run(proposal, [{**request, "revision": revision(None)}], args.timeout)[0]
        revised = (record(inactive) or {}).get("revised") or {}
        check(revised.get("active") is False and revised.get("verdict") == "accepted" and revised.get("rule") is None,
              f"{name}, no activation height: the revised object has the baseline verdict")
        # 7 and 8. Activation heights.
        for height, active in ((0, True), (made.HEIGHT, True), (made.HEIGHT + 1, False)):
            theirs = run(patched, [{**request, PATCH_ARGUMENT: height}], args.timeout)[0]
            ours = run(proposal, [{**request, "revision": revision(height)}], args.timeout)[0]
            problem = agree(theirs, ours, length, active)
            verdict = "rejected by the rule" if active and length > made.MAX_COINBASE_BRANCH else "accepted"
            check(problem is None, f"{name}, activation height {height}: both programs say {verdict}"
                  + (f" ({problem})" if problem else ""))
    # 9. The height does not outlive a request.
    long = next(request for _, length, request in cases if length == 31)
    stream = run(patched, [{**long, PATCH_ARGUMENT: 0}, long,
                           {**long, PATCH_ARGUMENT: 0, "adjusted_time": "not a number"}, long], args.timeout)
    check(record(stream[0])["valid"] is False and record(stream[1])["valid"] is True,
          "a request without the argument, after a request with it, runs no test")
    check("error" in stream[2] and record(stream[3]) is not None and record(stream[3])["valid"] is True,
          "a request without the argument, after a failed request with it, runs no test")
    # 10. Planted faults.
    active_patched = run(patched, [{**long, PATCH_ARGUMENT: 0}], args.timeout)[0]
    active_proposal = run(proposal, [{**long, "revision": revision(0)}], args.timeout)[0]
    late_patched = run(patched, [{**long, PATCH_ARGUMENT: made.HEIGHT + 1}], args.timeout)[0]
    none_proposal = run(proposal, [{**long, "revision": revision(None)}], args.timeout)[0]
    check(agree(active_patched, active_proposal, 31, True) is None, "planted faults: the control passes")
    check(agree(late_patched, active_proposal, 31, True) is not None,
          "planted fault of the patched side: a later activation height fails the comparison")
    check(agree(active_patched, none_proposal, 31, True) is not None,
          "planted fault of the proposal side: no activation height fails the comparison")

    def changed(response: dict, change) -> dict:
        value = copy.deepcopy(response)
        change(record(value))
        return value

    faults = [("another reject reason of the patched program",
               changed(active_patched, lambda r: r.__setitem__("reject_reason", "bad-diffbits")), active_proposal),
              ("another rule of the proposal executable",
               active_patched, changed(active_proposal, lambda r: r["revised"].__setitem__("rule", "size64"))),
              ("no rule of the proposal executable",
               active_patched, changed(active_proposal, lambda r: r["revised"].__setitem__("rule", None))),
              ("another length of the proposal executable", active_patched,
               changed(active_proposal, lambda r: r["revised"].__setitem__("coinbase_branch_length", 30))),
              ("an acceptance by the proposal executable", active_patched,
               changed(active_proposal, lambda r: r["revised"].__setitem__("verdict", "accepted"))),
              ("the verdict unsupported of the proposal executable", active_patched,
               changed(active_proposal, lambda r: r["revised"].__setitem__("verdict", "unsupported"))),
              ("no verdict of the proposal executable", active_patched,
               changed(active_proposal, lambda r: r["revised"].pop("verdict"))),
              ("a verdict of the patched program that is not a Boolean",
               changed(active_patched, lambda r: r.__setitem__("valid", None)), active_proposal),
              ("no verdict of the patched program",
               changed(active_patched, lambda r: r.pop("valid")), active_proposal),
              ("an acceptance by the patched program",
               changed(active_patched, lambda r: r.__setitem__("valid", True)), active_proposal)]
    for what, theirs, ours in faults:
        check(agree(theirs, ours, 31, True) is not None, f"planted fault: {what} fails the comparison")
    # The same two faults on an accepted block: the block with 30 hashes.
    short = next(request for _, length, request in cases if length == 30)
    short_patched = run(patched, [{**short, PATCH_ARGUMENT: 0}], args.timeout)[0]
    short_proposal = run(proposal, [{**short, "revision": revision(0)}], args.timeout)[0]
    check(agree(short_patched, short_proposal, 30, True) is None, "planted faults, 30 hashes: the control passes")
    for what, ours in (("the verdict unsupported", changed(short_proposal, lambda r: r["revised"].__setitem__("verdict", "unsupported"))),
                       ("no verdict", changed(short_proposal, lambda r: r["revised"].pop("verdict")))):
        check(agree(short_patched, ours, 30, True) is not None,
              f"planted fault, 30 hashes: {what} of the proposal executable fails the comparison")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--mined", default=str(mined.DEFAULT), metavar="FILE")
    parser.add_argument("--patched", metavar="PROGRAM", help="core-oracle-branch-bound, for the second part")
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument("oracle")
    parser.add_argument("core")
    parser.add_argument("proposal", nargs="?")
    args = parser.parse_args(argv)
    if bool(args.patched) != bool(args.proposal):
        parser.error("--patched needs the proposal executable, and the proposal executable needs --patched")
    try:
        value = mined.check(pathlib.Path(args.mined))
        check(True, "the mined blocks pass their check")
        blocks = {b["coinbase_branch_length"]: bytes.fromhex(b["block_hex"]) for b in value["blocks"]}
        cases = premise(args, blocks)
        if args.patched:
            patched_comparison(args, cases)
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError,
            mined.MinedError) as error:
        check(False, f"the comparison did not complete: {error}")
    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("branch bound comparison: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
