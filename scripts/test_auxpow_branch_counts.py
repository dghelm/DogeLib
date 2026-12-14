#!/usr/bin/env python3
"""Self-test of scripts/auxpow_branch_counts.py (design record 0018, stage 3, exit conditions 4 and 6).

Usage: python3 -I scripts/test_auxpow_branch_counts.py

It needs no DogeLib program, no Dogecoin Core and no download. The checks:

1. Made headers. scripts/auxpow_made_blocks.py builds seven full headers with stated branch
   lengths, and one header without an AuxPoW. The expected count file is written in this file by
   hand, from those lengths: the number of headers for each length of each branch, the largest
   length of each branch with its first height, and the candidates, which are the heights with a
   coinbase branch of more than 30 hashes. The script must give that file for the headers as a
   header fixture, and the same counts for blocks with those headers as a block fixture and as a
   range request.
2. `--check` passes on the computed file, and fails on each planted fault of the committed file:
   a changed count, a changed length, a missing height, a changed candidate, a dropped candidate
   and another hash of the source file.
3. A source that the script cannot read fails: a header whose bytes end inside a branch, a header
   with a byte after its parent header, a line that is not a height and a header, a block with a
   byte after its last transaction, and heights of a range request that do not follow each other.
   A header fixture whose heights do not follow each other fails too.
4. The loader refuses each file of another form: another format name, another range, a count that
   does not have the sum of the AuxPoW headers, a largest length that is not the largest, a
   candidate of at most 30 hashes, a candidate with another expected result, and rows of lengths
   that differ from the counts.
5. The committed count files. `--check` passes on the three full-header fixtures. The file of each
   fixture has no candidate, and its rows of lengths have the heights of the fixture.
6. The loader of the impact runs. `impact_candidates.load` gives the tracked list of range B of
   this revision from `tests/proposals/auxpow-coinbase-branch-bound/`. The run check of
   scripts/impact_run.py passes on it for an unchanged response, and fails on a changed block,
   because the list has no candidate. On a made list with one candidate, a rejection by the rule
   with the length passes, and a candidate that the revision accepts fails. So does a rejection
   with another length, and a rejection by another check.
7. The lists of the earlier revisions. The path of each list of `tests/proposals/impact/` and of
   `tests/proposals/no-64-byte-transactions/` is the path that the loader gave before this
   revision. Each of the two directories holds exactly its lists, twelve and thirteen, and each
   list has the SHA-256 that this file pins from `main` at the start of design record 0018,
   stage 3. Git also reports no change of a file of those two directories against `HEAD`.
8. A list of this revision that git does not track is refused.
9. A count from a node, with a stand-in for the node. No check makes a network call. The stand-in
   answers `getblockhash`, `getblockheader` and `getnetworkinfo` for eight made headers that link
   in order. The count must be the hand-derived count, and the stand-in must get those three
   methods alone. A run that stops after one batch continues from its state file to the same
   result. A last height above 6,400,000 fails before any call. A header that does not link, a
   header with another hash than `getblockhash` gave, a hash that differs from a pinned value, and
   an answer of 80 bytes for a header with the AuxPoW flag each fail the run. The count file of
   the run has the form of the format, and a count file with a height above 6,400,000 or with
   another method in its provenance is refused.
10. The committed count of the node run, without a node. `mainnet-371337-6400000.json` has the
    form of the format. Its pinned heights are exactly the heights from 371,337 to 6,400,000 for
    which the repository has a pinned hash (`fetch_blocks.Pins`), and the twenty checkpoints of
    Dogecoin Core in those heights are among them. Its first hash is the checkpoint hash of
    height 371,337. It has no candidate, and its longest coinbase branch has 14 hashes, first at
    height 2,962,087. The check does not repeat the count: the repository holds no header of the
    run, and a pinned hash covers the 80 bytes of a header and not its AuxPoW.
"""

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import auxpow_branch_counts as counts
import fetch_blocks
import auxpow_made_blocks as made
import impact_candidates
import impact_run
import size64_candidates

failures = []
FIRST = 500000
# The lengths of the coinbase branch and of the chain branch of each made header, by hand. None is
# a header without an AuxPoW.
LENGTHS = [None, (0, 0), (1, 2), (30, 30), (31, 0), (32, 2), (31, 31), (2, 0)]
# The SHA-256 of each committed list of the earlier revisions, at the start of design record 0018, stage 3:
# the lists of `tests/proposals/impact/`, and the lists of `tests/proposals/no-64-byte-transactions/`.
EARLIER_IMPACT_LISTS = {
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
EARLIER_SIZE_LISTS = {
    "A": "562b31a7b5adcc98e5819cbab705283ff21c79854b011c5fb22725897234c430",
    "B": "422aa26040aa35ead6aa85a107f134190d9a2775c4baf7c156be51522dc38b6a",
    "C": "9458cfb2e35d4e3657f4a4bd6d3781d99ac3f3bcc2fb30941f4d4873d6ad28be",
    "D": "4b74e77ed7150faac239554bc420c57517dbb5bdb41802e27775a795eae763db",
    "E1": "576b18860293a63e7a897105a7546a715d6df13535acf927e7c4570e27967123",
    "E2": "84db54b9d7395ad00fe9e73abdf7f68786ea6488e79e0a1a5ab3a491e8be79eb",
    "F": "5fc8c0b1d47a86e21a9a287e91798c53053d7c897b9a0bc55a92e06bb067ba2f",
    "H": "2080b6eabfd14e65bf93b2c4debb009d3355d195dec693ce13f1b84efeb58f3a",
    "S": "1cfeda777fe5cd362be96fe7ceeac602a00a7e9fc4db3c09451b3832a57b89eb",
    "genesis-10000": "c37ac4ac3b13659e5c86fb0523811097630c40f10c63f9d5ec30f08325b82639",
    "range-10001-145000": "0c429e92beb958a7277f66c1ce040d81a016d8436b214773eb2163558cb44b4a",
    "rule-changes": "18d14f12894083b2acbae152133af25ba0b8b094caa380ae00993dec6be52e34",
    "short": "4eff07361f10161f393dc26e77ac2030a3198aa16a8f4c4e97b0b635a9fe5a22",
}
FIXTURES = {"mainnet-auxpow-activation-full-headers": (371320, 371340),
            "mainnet-bip66-full-headers": (1032483, 1034390),
            "mainnet-bip65-full-headers": (3464739, 3464760)}


def check(condition: bool, message: str) -> bool:
    print(("ok:   " if condition else "FAIL: ") + message)
    if not condition:
        failures.append(message)
    return condition


def full_header(lengths) -> bytes:
    """A full header with the two branch lengths, or a header of version 2 without an AuxPoW."""
    if lengths is None:
        return made.pure_header(2, bytes(32), bytes(32), made.TIME, made.BITS, 0)
    header = made.block_header()
    return header + made.auxpow(made.sha256d(header), made.branch_hashes(lengths[0]),
                                chain_branch=made.branch_hashes(lengths[1]))


def block_of(lengths) -> bytes:
    return full_header(lengths) + b"\x01" + made.COINBASE


def display_hash(header: bytes) -> str:
    return made.sha256d(header[:80])[::-1].hex()


def expected_file(name: str, source: str, sha256: str) -> dict:
    """The count file of the made headers, by hand from `LENGTHS`."""
    hash_auxpow = display_hash(made.block_header())

    def candidate(height, length):
        return {"height": height, "hash": hash_auxpow, "coinbase_branch_length": length,
                "expected": {"verdict": "rejected", "step": "headerTest", "rule": "coinbase_branch_too_long",
                             "coinbase_branch_length": length}}

    value = {"format": "dogelib-auxpow-branch-counts/1", "range": name, "source": source, "blocks_sha256": sha256,
             "first": 500000, "last": 500007, "blocks": 8,
             "counts": {"headers": 8, "auxpow_headers": 7,
                        "coinbase_branch": {"0": 1, "1": 1, "2": 1, "30": 1, "31": 2, "32": 1},
                        "chain_branch": {"0": 3, "2": 2, "30": 1, "31": 1}},
             "largest": {"coinbase_branch": {"length": 32, "first_height": 500005},
                         "chain_branch": {"length": 31, "first_height": 500006}},
             "candidate_blocks": 3,
             "candidates": [candidate(500004, 31), candidate(500005, 32), candidate(500006, 31)]}
    if source == "header fixture":
        value["lengths"] = [[500000, None, None], [500001, 0, 0], [500002, 1, 2], [500003, 30, 30], [500004, 31, 0],
                            [500005, 32, 2], [500006, 31, 31], [500007, 2, 0]]
    return value


def write_headers(directory: Path, rows: list[tuple[int, bytes]]) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    (directory / counts.HEADERS_FILE).write_text("".join(f"{height} {raw.hex()}\n" for height, raw in rows))
    return directory


def write_blocks(path: Path, blocks: list[tuple[int, bytes]]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b"".join(height.to_bytes(4, "little") + len(raw).to_bytes(4, "little") + raw
                              for height, raw in blocks))
    return path


def run_main(*args) -> int:
    return counts.main([str(a) for a in args])


def made_checks(directory: Path) -> None:
    rows = [(FIRST + i, full_header(lengths)) for i, lengths in enumerate(LENGTHS)]
    blocks = [(FIRST + i, block_of(lengths)) for i, lengths in enumerate(LENGTHS)]
    lists = directory / "lists"
    headers = write_headers(directory / "made-headers", rows)
    check(run_main("--headers", headers, "--lists", lists) == 0, "made headers: the script writes a count file")
    got = json.loads((lists / "made-headers.json").read_text())
    want = expected_file("made-headers", "header fixture", counts.file_sha256(headers / counts.HEADERS_FILE))
    check(got == want, "made headers: the count file is the hand-derived file")
    fixture = directory / "made-blocks"
    write_blocks(fixture / "blocks.bin", blocks)
    check(run_main("--blocks", fixture, "--lists", lists) == 0, "made blocks: the script writes a count file")
    got = json.loads((lists / "made-blocks.json").read_text())
    check(got == expected_file("made-blocks", "block fixture", counts.file_sha256(fixture / "blocks.bin")),
          "made blocks: the count file of a block fixture is the hand-derived file, without rows of lengths")
    request = directory / "request.json"
    request.write_text(json.dumps({"blocks_file": str(fixture / "blocks.bin")}))
    check(run_main("--range", "made-range", "--request", request, "--lists", lists) == 0 and
          json.loads((lists / "made-range.json").read_text()) ==
          expected_file("made-range", "range request", counts.file_sha256(fixture / "blocks.bin")),
          "made blocks: the count file of a range request is the hand-derived file")

    # 2. --check and the planted faults of the committed file.
    check(run_main("--headers", headers, "--lists", lists, "--check") == 0, "--check passes on the computed file")
    path = lists / "made-headers.json"
    text = path.read_text()

    def planted(what, change):
        value = json.loads(text)
        change(value)
        path.write_text(counts.text_of(value))
        check(run_main("--headers", headers, "--lists", lists, "--check") == 1, f"--check fails on {what}")
        path.write_text(text)

    planted("a changed count", lambda v: v["counts"]["coinbase_branch"].__setitem__("31", 3))
    planted("a changed length", lambda v: v["lengths"][2].__setitem__(1, 2))
    planted("a missing height", lambda v: v["lengths"].pop())
    planted("a changed candidate", lambda v: v["candidates"][0].__setitem__("coinbase_branch_length", 33))
    planted("a dropped candidate", lambda v: (v["candidates"].pop(), v.__setitem__("candidate_blocks", 2)))
    planted("another hash of the source file", lambda v: v.__setitem__("blocks_sha256", "0" * 64))
    path.unlink()
    check(run_main("--headers", headers, "--lists", lists, "--check") == 1, "--check fails without a committed file")

    # 3. Sources that the script cannot read.
    def bad_headers(what, rows_):
        source = write_headers(directory / "bad-headers", rows_)
        check(run_main("--headers", source, "--lists", directory / "bad-lists") == 1, f"a header fixture fails on {what}")

    long = full_header((31, 0))
    bad_headers("a header whose bytes end inside a branch", [(FIRST, long[:-200])])
    bad_headers("a header with a byte after its parent header", [(FIRST, long + b"\x00")])
    bad_headers("heights that do not follow each other", [(FIRST, long), (FIRST + 2, long)])
    source = directory / "bad-line"
    source.mkdir()
    (source / counts.HEADERS_FILE).write_text(f"{FIRST} {long.hex()} extra\n")
    check(run_main("--headers", source, "--lists", directory / "bad-lists") == 1,
          "a header fixture fails on a line that is not a height and a header")
    fixture = directory / "bad-blocks"
    write_blocks(fixture / "blocks.bin", [(FIRST, block_of((31, 0)) + b"\x00")])
    check(run_main("--blocks", fixture, "--lists", directory / "bad-lists") == 1,
          "a block fixture fails on a block with a byte after its last transaction")
    write_blocks(fixture / "blocks.bin", [(FIRST, block_of((1, 0))), (FIRST + 2, block_of((1, 0)))])
    request.write_text(json.dumps({"blocks_file": str(fixture / "blocks.bin")}))
    check(run_main("--range", "gap", "--request", request, "--lists", directory / "bad-lists") == 1,
          "a range request fails on heights that do not follow each other")
    check(run_main("--blocks", fixture, "--lists", directory / "bad-lists") == 0,
          "a block fixture passes on heights that do not follow each other")

    # 4. The loader.
    good = expected_file("made-headers", "header fixture", "1" * 64)
    try:
        counts.check_form(copy.deepcopy(good), "made-headers", "the made file")
        check(True, "loader: the hand-derived file has the form")
    except counts.CountError as error:
        check(False, f"loader: the hand-derived file has the form ({error})")

    def refused(what, change, name="made-headers"):
        value = copy.deepcopy(good)
        change(value)
        try:
            counts.check_form(value, name, "the made file")
            check(False, f"loader: refuses {what}")
        except counts.CountError:
            check(True, f"loader: refuses {what}")

    refused("another format name", lambda v: v.__setitem__("format", "dogelib-size64-candidates/1"))
    refused("another range", lambda v: None, name="other")
    refused("a count without the sum of the AuxPoW headers", lambda v: v["counts"]["chain_branch"].__setitem__("0", 4))
    refused("a largest length that is not the largest",
            lambda v: v["largest"]["coinbase_branch"].__setitem__("length", 31))
    refused("a candidate of at most 30 hashes", lambda v: v["candidates"][0].update(
        coinbase_branch_length=30, expected={"verdict": "rejected", "step": "headerTest",
                                             "rule": "coinbase_branch_too_long", "coinbase_branch_length": 30}))
    refused("a candidate with another expected result",
            lambda v: v["candidates"][0]["expected"].__setitem__("verdict", "accepted"))
    refused("rows of lengths that differ from the counts", lambda v: v["lengths"][1].__setitem__(1, 5))
    refused("rows of lengths that differ from the candidates",
            lambda v: (v["lengths"][4].__setitem__(1, 32), v["lengths"][5].__setitem__(1, 31)))
    refused("a missing field", lambda v: v.pop("largest"))


def committed_checks() -> None:
    for name, (first, last) in FIXTURES.items():
        check(run_main("--headers", ROOT / "tests" / "block" / name, "--check") == 0,
              f"committed: --check passes on {name}")
        value = counts.load(name)
        check(value["candidates"] == [] and [row[0] for row in value["lengths"]] == list(range(first, last + 1)),
              f"committed: {name} has no candidate, and rows for the heights {first} to {last}")


def record(height, verdict="accepted", step=None, rule=None, length=None, valid=True):
    revised = {"active": True, "verdict": verdict, "step": step, "reject_reason": None, "tx": None, "input": None,
               "script_error": None, "mandatory": None, "reason": None, "rule": rule, "coinbase_branch_length": length,
               "changes_digest_hex": "aa" if verdict == "accepted" else None}
    return {"height": height, "hash_display": f"{height:064x}", "valid": valid, "reject_reason": None,
            "changes_digest_hex": "aa", "revised": revised}


def run_outcome(records, listed, activation=0):
    answer = {"ok": {"blocks": records, "out_of_domain_at": None, "set_digest_hex": "00"}}
    revision = {"name": counts.REVISION, "variant": None, "activation_height": activation}
    blocks = [(r["height"], r["hash_display"]) for r in records]
    try:
        return impact_run.check_response(answer, {}, revision, listed, None, blocks)
    except impact_run.ImpactError as error:
        return str(error)


def loader_checks() -> None:
    name = "B"
    path = impact_candidates.list_path(name, revision=counts.REVISION)
    check(path == ROOT / "tests" / "proposals" / "auxpow-coinbase-branch-bound" / f"{name}.json",
          f"loader: the list of this revision is {path.relative_to(ROOT)}")
    check(counts.REVISION in impact_run.REVISIONS, "loader: impact_run.py names the revision")
    try:
        commit = impact_run.committed(path)
        value = impact_candidates.load(name, revision=counts.REVISION)
    except (impact_run.ImpactError, impact_candidates.CandidateError, OSError) as error:
        check(False, f"loader: the tracked list of {name} loads ({error})")
        return
    check(len(commit) == 40 and value["range"] == name and value["first"] == 370337 and value["last"] == 372336,
          f"loader: the tracked list of {name} loads through the loader of the impact runs")
    listed = impact_candidates.entry(value, counts.REVISION)
    check(set(listed) == {"candidate_blocks", "candidates"} and listed["candidates"] == value["candidates"],
          "loader: the entry of the revision holds the candidates of the list")
    plain = [record(1), record(2)]
    report = run_outcome(plain, listed)
    check(isinstance(report, dict) and report["changed_blocks"] == 0 and
          report["candidate_blocks"] == value["candidate_blocks"],
          "run check: an unchanged response passes on the tracked list")
    rejected = [record(1), record(2, "rejected", "headerTest", "coinbase_branch_too_long", 31)]
    if value["candidate_blocks"] == 0:
        check(isinstance(run_outcome(rejected, listed), str),
              "run check: a changed block fails on the tracked list, which has no candidate")
    # A made list with one candidate, as scripts/auxpow_branch_counts.py writes it.
    one = {"candidate_blocks": 1,
           "candidates": [{"height": 2, "hash": f"{2:064x}", "coinbase_branch_length": 31,
                           "expected": {"verdict": "rejected", "step": "headerTest",
                                        "rule": "coinbase_branch_too_long", "coinbase_branch_length": 31}}]}
    report = run_outcome(rejected, one)
    check(isinstance(report, dict) and report["changed_blocks"] == 1 and
          report["changed"][0]["rule"] == "coinbase_branch_too_long" and
          report["rejected_by_step"] == {"headerTest: coinbase_branch_too_long": 1},
          "run check: a rejection of the candidate by the rule passes, and the report names the rule")
    check(isinstance(run_outcome(plain, one), str), "run check: a candidate that the revision accepts fails")
    check(isinstance(run_outcome([record(1), record(2, "rejected", "headerTest", "coinbase_branch_too_long", 32)], one),
                     str), "run check: a rejection with another length fails")
    check(isinstance(run_outcome([record(1), record(2, "rejected", "ConnectBlock", None, None)], one), str),
          "run check: a rejection of the candidate by another check fails")
    check(isinstance(run_outcome([record(1, "rejected", "headerTest", "coinbase_branch_too_long", 31), rejected[1]],
                                 one), str), "run check: a changed block outside the list fails")


def earlier_checks() -> None:
    impact, size = ROOT / "tests" / "proposals" / "impact", size64_candidates.LISTS
    earlier = ("ExampleFaultyLocktime", "ExampleVersionVerify", "RelativeLockTime")
    check(all(impact_candidates.list_path(name, revision=revision) == impact / f"{name}.json"
              for name in ("short", "B") for revision in (None, *earlier)),
          "earlier revisions: the path of a list is tests/proposals/impact/<range>.json")
    check(impact_candidates.list_path("B", revision=size64_candidates.REVISION) == size / "B.json",
          "earlier revisions: the path of a list of No64ByteTransactions is in its own directory")
    for directory, pinned, what in ((impact, EARLIER_IMPACT_LISTS, "tests/proposals/impact"),
                                    (size, EARLIER_SIZE_LISTS, "tests/proposals/no-64-byte-transactions")):
        check(sorted(path.stem for path in directory.glob("*.json")) == sorted(pinned),
              f"earlier revisions: {what} holds its {len(pinned)} lists")
        for name, digest in pinned.items():
            check(hashlib.sha256((directory / f"{name}.json").read_bytes()).hexdigest() == digest,
                  f"earlier revisions: {what}/{name}.json has its bytes")
    status = subprocess.run(["git", "status", "--porcelain", "--", str(impact), str(size)], cwd=ROOT,
                            capture_output=True, text=True)
    diff = subprocess.run(["git", "diff", "--quiet", "HEAD", "--", str(impact), str(size)], cwd=ROOT)
    check(status.returncode == 0 and status.stdout == "" and diff.returncode == 0,
          "earlier revisions: git reports no change of a file of the two directories against HEAD")


def untracked_check() -> None:
    stray = counts.LISTS / "untracked-self-test.json"
    stray.write_text("{}\n")
    try:
        impact_run.committed(stray)
        check(False, "a list of this revision that git does not track is refused")
    except impact_run.ImpactError:
        check(True, "a list of this revision that git does not track is refused")
    finally:
        stray.unlink()


class StandInNode:
    """A JSON-RPC transport that answers from made headers, and records each method."""

    def __init__(self, headers: dict[int, bytes]):
        self.headers = dict(headers)
        self.by_hash = {made.sha256d(raw[:80])[::-1].hex(): raw for raw in headers.values()}
        self.hashes = {height: made.sha256d(raw[:80])[::-1].hex() for height, raw in headers.items()}
        self.methods = []

    def answer(self, call: dict):
        method, params = call["method"], call["params"]
        self.methods.append(method)
        if method == "getblockhash":
            return self.hashes[params[0]]
        if method == "getblockheader":
            assert params[1] is False
            return self.by_hash[params[0]].hex()
        if method == "getnetworkinfo":
            return {"subversion": "/StandIn:1.0/", "version": 1}
        raise AssertionError(f"the stand-in got the method {method}")

    def __call__(self, url: str, body: bytes, headers: dict) -> bytes:
        request = json.loads(body)
        if isinstance(request, list):
            return json.dumps([{"id": c["id"], "error": None, "result": self.answer(c)} for c in request]).encode()
        return json.dumps({"id": request["id"], "error": None, "result": self.answer(request)}).encode()


class StandInPins:
    def __init__(self, table: dict[int, bytes]):
        self.table = table

    def lookup(self, height: int):
        return [("stand-in", self.table[height])] if height in self.table else []


def linked_headers() -> dict[int, bytes]:
    """Eight full headers with the lengths of `LENGTHS`, each on the one below it, at the heights from `FIRST`."""
    headers, prev = {}, made.sha256d(b"the header below the first height")
    for offset, lengths in enumerate(LENGTHS):
        if lengths is None:
            raw = made.pure_header(2, prev, bytes(32), made.TIME, made.BITS, offset)
        else:
            pure = made.pure_header(made.VERSION, prev, bytes(32), made.TIME, made.BITS, offset)
            raw = pure + made.auxpow(made.sha256d(pure), made.branch_hashes(lengths[0]),
                                     chain_branch=made.branch_hashes(lengths[1]))
        headers[FIRST + offset] = raw
        prev = made.sha256d(raw[:80])
    return headers


def node_checks(directory: Path) -> None:
    headers = linked_headers()
    below = made.sha256d(b"the header below the first height")
    last = FIRST + len(LENGTHS) - 1

    def client(node):
        return fetch_blocks.Rpc("http://stand-in.invalid:1", "user", "secret-of-the-self-test", node)

    def run(node, pins, state, **options):
        return counts.node_scan(client(node), FIRST, last, pins, state, **options)

    pins = StandInPins({FIRST - 1: below, FIRST + 3: made.sha256d(headers[FIRST + 3][:80])})
    node = StandInNode(headers)
    result = run(node, pins, directory / "node.state.json", batch=3)
    want = expected_file("x", "range request", "0" * 64)
    hashes = {height: made.sha256d(raw[:80])[::-1].hex() for height, raw in headers.items()}
    candidates = [{**c, "hash": hashes[c["height"]]} for c in want["candidates"]]
    check(result is not None and result["counts"] == want["counts"] and result["largest"] == want["largest"] and
          result["candidates"] == candidates and (result["first"], result["last"], result["blocks"]) == (FIRST, last, 8),
          "node: the count of the made headers is the hand-derived count")
    check(result["previous"] == "pinned" and result["pinned_heights"] == [FIRST + 3] and
          result["first_hash"] == hashes[FIRST] and result["last_hash"] == hashes[last],
          "node: the run names its end hashes, the pinned hash below its first height and the pinned height")
    chain = bytes(32)
    for height in sorted(headers):
        chain = hashlib.sha256(chain + hashlib.sha256(headers[height]).digest()).digest()
    check(result["headers_chain_sha256"] == chain.hex(), "node: the digest of the headers is the chained SHA-256")
    check(set(node.methods) == {"getblockhash", "getblockheader"},
          "node: the scan sends getblockhash and getblockheader alone")
    # A run that stops after one batch continues to the same result.
    state = directory / "resume.state.json"
    node = StandInNode(headers)
    stopped = run(node, pins, state, batch=3, stop_after=1)
    calls = len(node.methods)
    resumed = run(node, pins, state, batch=3)
    check(stopped is None and state.exists() and resumed is not None and
          {k: v for k, v in resumed.items() if k != "seconds"} == {k: v for k, v in result.items() if k != "seconds"} and
          len(node.methods) - calls == 10,
          "node: a stopped run continues from its state file to the same result, without the first batch")
    # Without a pinned value below the first height, the node's own answer serves.
    node = StandInNode({**headers, FIRST - 1: made.pure_header(2, bytes(32), bytes(32), made.TIME, made.BITS, 99)})
    try:
        run(node, StandInPins({}), directory / "unpinned.state.json")
        check(False, "node: a header that does not link to the node's hash below the first height fails")
    except counts.CountError:
        check(True, "node: a header that does not link to the node's hash below the first height fails")
    # The height limit, before any call.
    node = StandInNode(headers)
    try:
        counts.node_scan(client(node), FIRST, counts.MAX_NODE_HEIGHT + 1, pins, directory / "limit.state.json")
        check(False, "node: a last height above 6,400,000 fails")
    except counts.CountError:
        check(node.methods == [] and counts.MAX_NODE_HEIGHT == 6400000,
              "node: a last height above 6,400,000 fails before any call")

    fault_states = iter(range(100))

    def fails(what, node, pins_=pins):
        try:
            # Each fault has a state file of its own, so that no run continues from another run.
            run(node, pins_, directory / f"fault-{next(fault_states)}.state.json", batch=3)
            check(False, f"node: {what} fails the run")
        except counts.CountError as error:
            check("secret-of-the-self-test" not in str(error), f"node: {what} fails the run")

    swapped = dict(headers)
    swapped[FIRST + 5] = headers[FIRST + 5][:4] + bytes(32) + headers[FIRST + 5][36:]
    fails("a header that does not link", StandInNode(swapped))
    wrong = StandInNode(headers)
    wrong.by_hash[wrong.hashes[FIRST + 2]] = headers[FIRST + 1]
    fails("a header with another hash than getblockhash gave", wrong)
    fails("a hash that differs from a pinned value", StandInNode(headers),
          StandInPins({FIRST - 1: below, FIRST + 4: bytes(32)}))
    short = StandInNode(headers)
    short.by_hash[short.hashes[FIRST + 4]] = headers[FIRST + 4][:80]
    fails("an answer of 80 bytes for a header with the AuxPoW flag", short)
    # The count file of a node run, and its form.
    node = StandInNode(headers)
    name = f"mainnet-{FIRST}-{last}"
    value = counts.node_listing(name, client(node), FIRST, last, pins, directory / "listing.state.json", 3)
    try:
        counts.check_form(copy.deepcopy(value), name, "the made node file")
        check(set(node.methods) == set(counts.RPC_METHODS) and node.methods.count("getnetworkinfo") == 1 and
              value["provenance"]["node_version"].startswith("/StandIn:1.0/") and "secret" not in json.dumps(value),
              "node: the count file has the form of the format, and the run sent the three methods alone")
    except counts.CountError as error:
        check(False, f"node: the count file has the form of the format ({error})")

    def refused(what, change):
        changed = copy.deepcopy(value)
        change(changed)
        try:
            counts.check_form(changed, changed["range"], "the made node file")
            check(False, f"node: the loader refuses {what}")
        except counts.CountError:
            check(True, f"node: the loader refuses {what}")

    refused("a last height above 6,400,000", lambda v: v.update(last=6400001, range=f"mainnet-{FIRST}-6400001",
                                                                 blocks=6400001 - FIRST + 1))
    refused("another method in the provenance", lambda v: v["provenance"]["methods"].append("getblock"))
    refused("a pinned height outside the run", lambda v: v["pinned_heights"].append(last + 1))
    refused("a provenance without a date", lambda v: v["provenance"].__setitem__("date", ""))
    refused("a digest of another form", lambda v: v.__setitem__("headers_chain_sha256", "0" * 63))


def committed_node_checks() -> None:
    name = "mainnet-371337-6400000"
    try:
        value = counts.load(name)
    except (counts.CountError, OSError, ValueError) as error:
        check(False, f"committed node count: the file has the form of the format ({error})")
        return
    check(value["source"] == counts.NODE_SOURCE and (value["first"], value["last"]) == (371337, 6400000) and
          value["blocks"] == 6028664 and value["last"] <= counts.MAX_NODE_HEIGHT,
          "committed node count: the file has the form of the format, for the heights 371,337 to 6,400,000")
    pins = fetch_blocks.Pins.load()
    heights = set()
    for table in pins.tables.values():
        heights.update(height for height in table if value["first"] <= height <= value["last"])
    check(len(pins.prev_hashes) // 32 <= value["first"] and value["pinned_heights"] == sorted(heights),
          f"committed node count: its {len(heights)} pinned heights are the pinned heights of the repository in the run")
    checkpoints = [height for height in fetch_blocks.CHECKPOINTS if value["first"] <= height <= value["last"]]
    check(len(checkpoints) == 20 and set(checkpoints) <= set(value["pinned_heights"]) and
          value["first_hash"] == fetch_blocks.CHECKPOINTS[371337] and value["previous"] == "pinned",
          "committed node count: the twenty checkpoints of Core are pinned heights, and the first hash is a checkpoint")
    check(value["candidates"] == [] and value["largest"]["coinbase_branch"] == {"length": 14, "first_height": 2962087} and
          value["counts"]["coinbase_branch"].get("13", 0) + value["counts"]["coinbase_branch"].get("14", 0) == 3699,
          "committed node count: no candidate, the longest coinbase branch has 14 hashes at 2,962,087, and 3,699 headers have 13 or 14")


def main() -> int:
    with tempfile.TemporaryDirectory() as name:
        made_checks(Path(name))
    with tempfile.TemporaryDirectory() as name:
        node_checks(Path(name))
    committed_checks()
    committed_node_checks()
    loader_checks()
    earlier_checks()
    untracked_check()
    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("auxpow branch counts: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
