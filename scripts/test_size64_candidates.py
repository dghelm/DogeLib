#!/usr/bin/env python3
"""Self-test of scripts/size64_candidates.py, and of the lists of No64ByteTransactions in
scripts/impact_candidates.py and scripts/impact_run.py (design record 0017, stage 3, exit
conditions 2 and 3).

Usage: python3 -I scripts/test_size64_candidates.py

It needs no build, no Dogecoin Core and no download. The checks:

1. Sizes. Made transactions of 63, 64 and 65 bytes, with each size stated by hand from the
   serialization: 10 bytes, 41 bytes and the `scriptSig` for each input, 9 bytes and the
   `scriptPubKey` for each output. A transaction in the extended format has the size of its base
   form. Bytes after the lock time, a truncated transaction and an unknown flag fail.
2. The scan. Three made blocks hold transactions of 63, 64 and 65 bytes. The counts and the
   candidates are stated by hand. The list passes its own check with `--check`.
3. Planted faults. `--check` fails on a committed list with another count, with another
   candidate, and on no list. It fails after a 64-byte transaction of a block grows by one byte. A
   range request whose heights do not follow each other fails, and so does an empty blocks file.
4. The form of a list. The loader refuses a list of another format or range, counts that disagree
   with the candidates, candidates in another order, and an expected result that is not the
   rejection at the first position.
5. The loader of the impact runs. `impact_candidates.load` gives the tracked list of
   `genesis-10000` of this revision from `tests/proposals/no-64-byte-transactions/`, and git tracks
   it. The run check of scripts/impact_run.py passes on that list with a made response, and fails
   on a changed block. With a made list of one candidate, a rejection by the rule passes. A
   candidate that the revision accepts fails, and so does a rejection at another position.
6. Earlier revisions. For each earlier revision, and for no revision, the path of a list is
   `tests/proposals/impact/<range>.json`. Each committed list of that directory has the SHA-256
   that this file states, so a change of this lane to one of them fails.
7. A list of the new directory that git does not track is refused.
"""

import hashlib
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import impact_candidates
import impact_run
import size64_candidates as size64
from oracle_block_check import Extended, block, coinbase, prevout, transaction, txin, txout
from oracle_block_validate import file_record

OP_1 = 0x51
EARLIER = ("ExampleFaultyLocktime", "ExampleVersionVerify", "RelativeLockTime")
# The SHA-256 of each committed list of the earlier revisions, at the start of design record 0017, stage 3.
EARLIER_LISTS = {
    "A": "ddda97c586be2da4f9ed968248c51aea4fd1baf75ba2c01b3eb5fda8a6d1a5f8",
    "B": "96156b17ca5a001db6bdfd973e1959095242e70342f8cdb24fe3c80c2b32fb6d",
    "C": "0dbb1088aa633b4c7fbdb13b7c0bcc81ed808c04e1de96ee9becca615cd14c5f",
    "D": "b636da0e27441f379c22ce53b6bb4b19ab6ff42d26ed93d57edebdec76eb681d",
    "E1": "7107074978185db7367fba5d860ef519d34bc7c8d4646ee317b8fecf849e38f4",
    "E2": "cb8fef05495e2f9a3d03036105f03792bccccc21336ef0aa6679818426abccfd",
    "F": "704db3e020cba2d03e4aacfa88bb47cbc9708d2e1a049be1936145592a50c294",
    "H": "8512ac89003223f71630ab97c9145c4c96ba0138807f3990abf43fb7a8b915f5",
    "S": "186b379c2be9a162b0e095402f63e5aa1e2763671ec443ce8eda58b546f95dc3",
    "genesis-10000": "7d0d5437e69b6bfd8aae5a3ac31fb3b209154aec55f67fa5d0462481be8c4dc5",
    "genesis-145000": "17ea01173f87cd1b806e1e23f937eda84b659ac12e243d15f87af8e3db564329",
    "short": "4ce7b5c0ac41abe8712b7c6ff648958266a2dc0fb7f7988a89b1836a31028502",
}
failures = []


def check(condition: bool, message: str) -> bool:
    print(("ok:   " if condition else "FAIL: ") + message)
    if not condition:
        failures.append(message)
    return condition


def fails(action) -> bool:
    try:
        action()
    except (size64.SizeError, impact_candidates.CandidateError, impact_run.ImpactError):
        return True
    return False


def spend_of(script_sig: int, script_pub_key: int, tag: int = 0xee) -> bytes:
    """A transaction with one input and one output, whose scripts have the two lengths."""
    return transaction([txin(prevout(tag), bytes([OP_1]) * script_sig)], [txout(1, bytes([OP_1]) * script_pub_key)])


def size_checks() -> None:
    # 10 + (41 + scriptSig) + (9 + scriptPubKey): the two scripts of a 64-byte transaction have 4 bytes.
    for script_sig, script_pub_key in ((0, 4), (1, 3), (2, 2), (3, 1), (4, 0)):
        tx = spend_of(script_sig, script_pub_key)
        check(len(tx) == 64 and size64.base_size(tx) == 64, f"sizes: scripts of {script_sig} and {script_pub_key} bytes give 64")
    check(size64.base_size(spend_of(0, 3)) == 63 and size64.base_size(spend_of(0, 5)) == 65,
          "sizes: scripts of 3 and of 5 bytes give 63 and 65")
    # Two inputs and no script: 10 + 2 * 41 + 9 = 101. Two outputs: 10 + 41 + 2 * 9 = 69.
    two_inputs = transaction([txin(prevout(1)), txin(prevout(2))], [txout(1, b"")])
    two_outputs = transaction([txin(prevout(1))], [txout(1, b""), txout(1, b"")])
    check(size64.base_size(two_inputs) == 101 and size64.base_size(two_outputs) == 69,
          "sizes: two inputs give 101, and two outputs give 69")
    # A coinbase with a scriptSig of 2 bytes and a scriptPubKey of 2 bytes.
    check(size64.base_size(coinbase(bytes([OP_1, OP_1]), [txout(0, bytes([OP_1, OP_1]))])) == 64,
          "sizes: a coinbase with two scripts of 2 bytes gives 64")
    # The extended format adds the marker, the flag and one stack of one item of 3 bytes: 2 + 1 + 1 + 3 bytes.
    extended = Extended([txin(prevout(1))], [txout(1, bytes([OP_1]) * 4)], [[bytes(3)]])
    check(len(extended.wire) == 71 and len(extended.base) == 64 and size64.base_size(extended.wire) == 64,
          "sizes: a transaction in the extended format has the size of its base form")
    check(fails(lambda: size64.base_size(spend_of(0, 4) + b"\x00")), "sizes: bytes after the lock time fail")
    check(fails(lambda: size64.base_size(spend_of(0, 4)[:-1])), "sizes: a truncated transaction fails")
    check(fails(lambda: size64.base_size(extended.wire[:5] + b"\x02" + extended.wire[6:])), "sizes: an unknown flag fails")
    check(fails(lambda: size64.base_size(b"\x01\x00\x00\x00")), "sizes: four bytes fail")


def made_blocks(grown: bool = False) -> list[tuple[int, bytes]]:
    """Three blocks at the heights 7, 8 and 9. With `grown`, the 64-byte spend of the block at 8 has 65 bytes."""
    plain = coinbase()  # scriptSig 2 bytes, scriptPubKey 1 byte: 63 bytes
    assert len(plain) == 63
    first = block([plain, spend_of(0, 3), spend_of(0, 5)])  # 63, 63 and 65 bytes
    second = block([plain, spend_of(0, 5), spend_of(1, 4 if grown else 3), spend_of(4, 0, tag=2)])  # 63, 65, 64, 64
    third = block([coinbase(bytes([OP_1, OP_1]), [txout(0, bytes([OP_1, OP_1]))]), spend_of(30, 30)])  # 64 and 120
    return [(7, first), (8, second), (9, third)]


def write_blocks(path: Path, blocks: list[tuple[int, bytes]]) -> Path:
    path.write_bytes(b"".join(file_record(height, raw) for height, raw in blocks))
    return path


def request_of(directory: Path, name: str, blocks: list[tuple[int, bytes]]) -> Path:
    blocks_file = write_blocks(directory / f"{name}.bin", blocks)
    request = directory / f"{name}.json"
    request.write_text(json.dumps({"blocks_file": str(blocks_file)}))
    return request


def scan_checks(directory: Path) -> None:
    lists = directory / "lists"
    request = request_of(directory, "made", made_blocks())
    arguments = ["--range", "made", "--request", str(request), "--lists", str(lists)]
    check(size64.main(arguments) == 0, "scan: the script writes the list of the made range")
    value = json.loads((lists / "made.json").read_text())
    # By hand: 3, 4 and 2 transactions. The sizes are 63 three times, 64 three times, 65 twice, and 120 once.
    sizes = {str(size): 0 for size in range(60, 71)}
    sizes.update({"63": 3, "64": 3, "65": 2})
    hashes = [hashlib.sha256(hashlib.sha256(raw[:80]).digest()).digest()[::-1].hex() for _, raw in made_blocks()]
    rejection = {"verdict": "rejected", "step": "blockTxTest", "rule": "size64"}
    expected = {"format": "dogelib-size64-candidates/1", "range": "made", "source": "range request", "first": 7,
                "last": 9, "blocks": 3,
                "blocks_sha256": hashlib.sha256((directory / "made.bin").read_bytes()).hexdigest(),
                "counts": {"transactions": 9, "size64_transactions": 3, "sizes": sizes}, "candidate_blocks": 2,
                "candidates": [{"height": 8, "hash": hashes[1], "transactions": [2, 3], "expected": {**rejection, "tx": 2}},
                               {"height": 9, "hash": hashes[2], "transactions": [0], "expected": {**rejection, "tx": 0}}]}
    check(value == expected, f"scan: the list has the hand-derived counts and candidates: {json.dumps(value['counts'])}")
    check(size64.main(arguments + ["--check"]) == 0, "scan: --check passes on the list that the script wrote")

    # Planted faults of the committed list.
    committed = (lists / "made.json").read_text()
    for what, change in (("another count", lambda v: v["counts"].__setitem__("transactions", 10)),
                         ("another candidate", lambda v: v["candidates"][0].__setitem__("transactions", [2])),
                         ("another hash of the blocks file", lambda v: v.__setitem__("blocks_sha256", "0" * 64))):
        changed = json.loads(committed)
        change(changed)
        (lists / "made.json").write_text(size64.text_of(changed))
        check(size64.main(arguments + ["--check"]) == 1, f"faults: --check fails on a committed list with {what}")
    (lists / "made.json").unlink()
    check(size64.main(arguments + ["--check"]) == 1, "faults: --check fails with no committed list")
    (lists / "made.json").write_text(committed)
    grown = request_of(directory, "grown", made_blocks(grown=True))
    (lists / "grown.json").write_text(committed.replace('"range": "made"', '"range": "grown"'))
    check(size64.main(["--range", "grown", "--request", str(grown), "--lists", str(lists), "--check"]) == 1,
          "faults: --check fails after a 64-byte transaction grows by one byte")
    value = size64.listing("grown", directory / "grown.bin", "range request")
    check(value["counts"]["size64_transactions"] == 2 and value["candidates"][0]["transactions"] == [3],
          "faults: the grown transaction is no candidate, and its block keeps the other one")
    gap = request_of(directory, "gap", [made_blocks()[0], made_blocks()[2]])
    check(size64.main(["--range", "gap", "--request", str(gap), "--lists", str(lists)]) == 1,
          "faults: a range request whose heights do not follow each other fails")
    empty = request_of(directory, "empty", [])
    check(size64.main(["--range", "empty", "--request", str(empty), "--lists", str(lists)]) == 1,
          "faults: an empty blocks file fails")
    # A block fixture: the heights need not follow each other, and the name is the name of the directory.
    fixture = directory / "fixture"
    fixture.mkdir()
    write_blocks(fixture / "blocks.bin", [made_blocks()[0], made_blocks()[2]])
    check(size64.main(["--blocks", str(fixture), "--lists", str(lists)]) == 0 and
          json.loads((lists / "fixture.json").read_text())["counts"] ==
          {"transactions": 5, "size64_transactions": 1, "sizes": {**sizes, "63": 2, "64": 1, "65": 1}},
          "scan: a block fixture with a gap gives its hand-derived counts")
    check(size64.main(["--blocks", str(fixture), "--request", str(request)]) == 1 and
          size64.main(["--range", "made", "--lists", str(lists)]) == 1,
          "faults: --blocks with --request, and --range without --request, fail")

    # The form of a list.
    def refused(what, change):
        changed = json.loads(committed)
        change(changed)
        (lists / "made.json").write_text(size64.text_of(changed))
        check(fails(lambda: size64.load("made", lists)), f"form: the loader refuses {what}")

    (lists / "made.json").write_text(committed)
    check(size64.load("made", lists) == expected, "form: the loader gives the list that the script wrote")
    refused("another format", lambda v: v.__setitem__("format", "dogelib-impact-candidates/1"))
    refused("another range", lambda v: v.__setitem__("range", "other"))
    refused("a count of 64-byte transactions that differs from the sizes",
            lambda v: v["counts"].__setitem__("size64_transactions", 2))
    refused("positions that differ from the count", lambda v: v["candidates"][0].__setitem__("transactions", [2]))
    refused("another number of candidate blocks", lambda v: v.__setitem__("candidate_blocks", 3))
    refused("candidates in another order", lambda v: v["candidates"].reverse())
    refused("an expected result at another position", lambda v: v["candidates"][0]["expected"].__setitem__("tx", 3))
    refused("an expected acceptance", lambda v: v["candidates"][0]["expected"].__setitem__("verdict", "accepted"))
    refused("a candidate outside the range", lambda v: v.__setitem__("last", 8))
    refused("a list without its sizes", lambda v: v["counts"].pop("sizes"))
    (lists / "made.json").write_text(committed)
    check(fails(lambda: impact_candidates.load("made", lists, revision="RelativeLockTime")),
          "form: the loader of an earlier revision refuses a list of this format")
    check(impact_candidates.load("made", lists, revision=size64.REVISION) == expected,
          "form: the loader of the impact runs gives the list for this revision")


def record(height, verdict="accepted", step=None, rule=None, tx=None, valid=True):
    revised = {"active": True, "verdict": verdict, "step": step, "reject_reason": None, "dos": None, "reject_code": None,
               "tx": tx, "input": None, "script_error": None, "mandatory": None, "reason": None, "rule": rule,
               "changes_digest_hex": "aa" if verdict == "accepted" else None}
    return {"height": height, "hash_display": f"{height:064x}", "valid": valid, "reject_reason": None,
            "changes_digest_hex": "aa", "revised": revised}


def run_outcome(records, listed, activation=0):
    revision = {"name": size64.REVISION, "variant": None, "activation_height": activation}
    answer = {"id": "x", "ok": {"blocks": records, "set_digest_hex": "dd", "set_coins": 1}}
    blocks = [(r["height"], r["hash_display"]) for r in records]
    try:
        return impact_run.check_response(answer, {}, revision, listed, None, blocks)
    except impact_run.ImpactError as error:
        return str(error)


def loader_checks() -> None:
    name = "genesis-10000"
    path = impact_candidates.list_path(name, revision=size64.REVISION)
    check(path == ROOT / "tests" / "proposals" / "no-64-byte-transactions" / f"{name}.json",
          f"loader: the list of this revision is {path.relative_to(ROOT)}")
    check(size64.REVISION in impact_run.REVISIONS, "loader: impact_run.py names the revision")
    try:
        commit = impact_run.committed(path)
        value = impact_candidates.load(name, revision=size64.REVISION)
    except (impact_run.ImpactError, impact_candidates.CandidateError, OSError) as error:
        check(False, f"loader: the tracked list of {name} loads ({error})")
        return
    check(len(commit) == 40 and value["range"] == name and value["first"] == 0 and value["last"] == 10000,
          f"loader: the tracked list of {name} loads through the loader of the impact runs")
    listed = impact_candidates.entry(value, size64.REVISION)
    check(set(listed) == {"candidate_blocks", "candidates"} and listed["candidates"] == value["candidates"],
          "loader: the entry of the revision holds the candidates of the list")
    plain = [record(1), record(2)]
    report = run_outcome(plain, listed)
    check(isinstance(report, dict) and report["changed_blocks"] == 0 and
          report["candidate_blocks"] == value["candidate_blocks"],
          "run check: an unchanged response passes on the tracked list")
    rejected = [record(1), record(2, "rejected", "blockTxTest", "size64", 1)]
    if value["candidate_blocks"] == 0:
        check(isinstance(run_outcome(rejected, listed), str),
              "run check: a changed block fails on the tracked list, which has no candidate")
    # A made list with one candidate, as scripts/size64_candidates.py writes it.
    made = {"candidate_blocks": 1,
            "candidates": [{"height": 2, "hash": f"{2:064x}", "transactions": [1, 4],
                            "expected": {"verdict": "rejected", "step": "blockTxTest", "rule": "size64", "tx": 1}}]}
    report = run_outcome(rejected, made)
    check(isinstance(report, dict) and report["changed_blocks"] == 1 and report["changed"][0]["rule"] == "size64" and
          report["rejected_by_step"] == {"blockTxTest: size64": 1},
          "run check: a rejection of the candidate by the rule passes, and the report names the rule")
    check(isinstance(run_outcome(plain, made), str), "run check: a candidate that the revision accepts fails")
    check(isinstance(run_outcome([record(1), record(2, "rejected", "blockTxTest", "size64", 4)], made), str),
          "run check: a rejection at another position fails")
    check(isinstance(run_outcome([record(1), record(2, "rejected", "ConnectBlock", None, 1)], made), str),
          "run check: a rejection of the candidate by another check fails")
    check(isinstance(run_outcome([record(1, "rejected", "blockTxTest", "size64", 0), rejected[1]], made), str),
          "run check: a changed block outside the list fails")


def earlier_checks() -> None:
    lists = ROOT / "tests" / "proposals" / "impact"
    same = all(impact_candidates.list_path(name, revision=revision) == lists / f"{name}.json"
               for name in EARLIER_LISTS for revision in (None, *EARLIER))
    check(same and impact_candidates.list_path("A") == lists / "A.json" and impact_candidates.LISTS == lists,
          "earlier revisions: the path of each list is tests/proposals/impact/<range>.json")
    check(sorted(path.stem for path in lists.glob("*.json")) == sorted(EARLIER_LISTS),
          "earlier revisions: the directory holds the twelve lists")
    for name, digest in EARLIER_LISTS.items():
        check(hashlib.sha256((lists / f"{name}.json").read_bytes()).hexdigest() == digest,
              f"earlier revisions: {name}.json has its bytes")
    value = impact_candidates.load("short", revision="RelativeLockTime")
    check(impact_candidates.entry(value, "RelativeLockTime") is value["revisions"]["RelativeLockTime"] and
          impact_candidates.load("short") == value,
          "earlier revisions: the loader and the entry give the list of today")


def untracked_check() -> None:
    stray = size64.LISTS / "untracked-self-test.json"
    stray.write_text("{}\n")
    try:
        check(fails(lambda: impact_run.committed(stray)), "a list of the new directory that git does not track is refused")
    finally:
        stray.unlink()


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__.split("\n\n")[1])
        return 2
    size_checks()
    with tempfile.TemporaryDirectory() as name:
        scan_checks(Path(name))
    loader_checks()
    earlier_checks()
    untracked_check()
    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("size candidates: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
