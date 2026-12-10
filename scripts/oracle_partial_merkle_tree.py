"""Requests and independent expectations for the two operations of the partial Merkle tree.

Design record 0015, stage 7, exit conditions 2 to 4. `merkle.partial_tree_build` is
Core's constructor `CPartialMerkleTree(vTxid, vMatch)`, and `merkle.partial_tree_extract`
is `ExtractMatches` (src/merkleblock.h and src/merkleblock.cpp at the Dogecoin pin).

Three sets:

1. Fixtures. The cases of tests/block/partial-merkle-tree.json, whose README records
   the provenance: the rule of Core's `pmt_test1` on its twelve counts, `pmt_malleability`,
   the tree of a node's `gettxoutproof` result, and the hand-written trees. Two more
   built trees have 16,666 and 16,667 transaction IDs, at the bound of the extractor.
2. Mutations. One change of a built tree for each rejection of the extractor and for
   each failure of the reader, both forms of padding, and one flag byte too many.
   This file derives each expected result without either program.
   `pmt_request_errors` has the inputs of the builder outside its domain, for the oracle test.
3. Generated. Requests from `random.Random(SEED)`, with no expected result: the
   comparator requires that the two programs agree on each.

No function calls the oracle or the harness. The builder is scripts/partial_merkle_tree.py.
The reader and the extractor here are this file's own. They follow Core's
`ReadCompactSize` (src/serialize.h), the `SerializationOp` of `CPartialMerkleTree`
(src/merkleblock.h, lines 87 to 105), `TraverseAndExtract` and `ExtractMatches`
(src/merkleblock.cpp, lines 96 to 181). They give the name of the first failure in
Core's order of execution, which the oracle reports as its Lean-only `diagnostic`.
Each hash of a request is in internal order, the order of the digest bytes.
"""

import hashlib
import json
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import partial_merkle_tree as pmt

SEED = 20261211
GENERATED_SET = f"partial Merkle tree generated seed {SEED}"
MAX_SIZE = 0x02000000
MAX_TRANSACTIONS = 1000000 // 60

# The names of the fixture's `ExtractError` values, as the oracle's `diagnostic` writes them.
DIAGNOSTICS = {
    "noTransactions": "no_transactions", "tooManyTransactions": "too_many_transactions",
    "tooManyHashes": "too_many_hashes", "tooFewBits": "too_few_bits", "bitsExhausted": "bits_exhausted",
    "hashesExhausted": "hashes_exhausted", "equalChildren": "equal_children", "unusedBits": "unused_bits",
    "unusedHashes": "unused_hashes",
}


class ReadFailure(Exception):
    """A failure of Core's stream reader, with the reason that both programs report."""


def read_compact_size(data: bytes, pos: int) -> tuple[int, int]:
    if pos >= len(data):
        raise ReadFailure("truncated")
    tag, pos = data[pos], pos + 1
    if tag < 253:
        return tag, pos
    width, least = {253: (2, 253), 254: (4, 0x10000), 255: (8, 0x100000000)}[tag]
    if pos + width > len(data):
        raise ReadFailure("truncated")
    value = int.from_bytes(data[pos:pos + width], "little")
    if value < least:
        raise ReadFailure("non_canonical")
    if value > MAX_SIZE:
        raise ReadFailure("too_large")
    return value, pos + width


def read_tree(data: bytes) -> tuple[int, list[bytes], bytes, int]:
    """The count, the hashes, the flag bytes and the number of bytes that the read consumed."""
    if len(data) < 4:
        raise ReadFailure("truncated")
    count, pos = int.from_bytes(data[:4], "little"), 4
    hash_count, pos = read_compact_size(data, pos)
    if pos + 32 * hash_count > len(data):
        raise ReadFailure("truncated")
    hashes = [data[pos + 32 * i:pos + 32 * i + 32] for i in range(hash_count)]
    pos += 32 * hash_count
    flag_count, pos = read_compact_size(data, pos)
    if pos + flag_count > len(data):
        raise ReadFailure("truncated")
    return count, hashes, data[pos:pos + flag_count], pos + flag_count


class ExtractFailure(Exception):
    """A failure of `ExtractMatches`, with the name of the oracle's diagnostic."""


def extract(count: int, hashes: list[bytes], flags: bytes) -> tuple[bytes, list[tuple[bytes, int]]]:
    """The root and the matches, or the first failure in Core's order of execution."""
    bits = [(flags[i // 8] >> (i % 8)) & 1 for i in range(8 * len(flags))]
    if count == 0:
        raise ExtractFailure("no_transactions")
    if count > MAX_TRANSACTIONS:
        raise ExtractFailure("too_many_transactions")
    if len(hashes) > count:
        raise ExtractFailure("too_many_hashes")
    if len(bits) < len(hashes):
        raise ExtractFailure("too_few_bits")
    used = {"bits": 0, "hashes": 0}
    matches = []

    def walk(height: int, pos: int) -> bytes:
        if used["bits"] >= len(bits):
            raise ExtractFailure("bits_exhausted")
        parent = bits[used["bits"]]
        used["bits"] += 1
        if height == 0 or not parent:
            if used["hashes"] >= len(hashes):
                raise ExtractFailure("hashes_exhausted")
            node = hashes[used["hashes"]]
            used["hashes"] += 1
            if height == 0 and parent:
                matches.append((node, pos))
            return node
        left = walk(height - 1, 2 * pos)
        if 2 * pos + 1 < pmt.tree_width(count, height - 1):
            right = walk(height - 1, 2 * pos + 1)
            if right == left:
                raise ExtractFailure("equal_children")
        else:
            right = left
        return pmt.sha256d(left + right)

    root = walk(pmt.tree_height(count), 0)
    if (used["bits"] + 7) // 8 != (len(bits) + 7) // 8:
        raise ExtractFailure("unused_bits")
    if used["hashes"] != len(hashes):
        raise ExtractFailure("unused_hashes")
    return root, matches


def extracted(root: bytes, matches: list[tuple[bytes, int]]) -> dict:
    return {"ok": {"extracted": True, "matches": [{"txid_hex": t.hex(), "index": i} for t, i in matches],
                   "diagnostic": None, "root_hex": root.hex(), "root_display": root[::-1].hex()}}


def not_extracted(diagnostic: str) -> dict:
    return {"ok": {"extracted": False, "matches": [], "diagnostic": diagnostic}}


def expected_extract(data: bytes) -> dict:
    """The response of `merkle.partial_tree_extract` without its `id`, by this file's reader and extractor."""
    try:
        count, hashes, flags, consumed = read_tree(data)
    except ReadFailure as failure:
        return {"error": {"kind": "read", "reason": str(failure)}}
    if consumed != len(data):
        return {"error": {"kind": "trailing_bytes", "count": len(data) - consumed}}
    try:
        root, matches = extract(count, hashes, flags)
    except ExtractFailure as failure:
        return not_extracted(str(failure))
    if root == bytes(32):
        return not_extracted("null_root")
    return extracted(root, matches)


def build_request(txids: list[bytes], mask: list[bool]) -> dict:
    return {"op": "merkle.partial_tree_build", "txids_hex": [t.hex() for t in txids], "mask": list(mask)}


def extract_request(tree: bytes) -> dict:
    return {"op": "merkle.partial_tree_extract", "tree_hex": tree.hex()}


def built(tree: bytes) -> dict:
    return {"ok": {"tree_hex": tree.hex()}}


def request_error(message: str) -> dict:
    return {"error": {"kind": "request", "message": message}}


def test_txid(j: int) -> bytes:
    """The ID of transaction `j` of Core's `pmt_test1`: version 1, no inputs, no outputs, `nLockTime = j`."""
    return pmt.sha256d(bytes.fromhex("010000000000") + j.to_bytes(4, "little"))


def mask_of(mask_hex: str, count: int) -> list[bool]:
    data = bytes.fromhex(mask_hex)
    return [bool((data[i // 8] >> (i % 8)) & 1) for i in range(count)]


def pmt_fixtures() -> list[tuple[dict, dict]]:
    """Each case of the fixture file, with the expected response of the file or of the Python builder."""
    data = json.loads((ROOT / "tests/block/partial-merkle-tree.json").read_text())
    cases = []
    txids_of = {}
    for case in data["pmt_test1"]:
        count = case["count"]
        txids = txids_of.setdefault(count, [test_txid(j) for j in range(count)])
        mask = mask_of(case["mask_hex"], count)
        tree = pmt.build_serialized(txids, mask)
        assert hashlib.sha256(tree).hexdigest() == case["tree_sha256"] and len(tree) == case["tree_size"]
        cases.append((build_request(txids, mask), built(tree)))
        root = bytes.fromhex(case["root"])
        cases.append((extract_request(tree), extracted(root, [(t, i) for i, (t, m) in enumerate(zip(txids, mask)) if m])))
    assert len(cases) == 336
    # `pmt_malleability`: Core's builder gives a tree that Core's extractor rejects.
    txids = [bytes.fromhex(t) for t in data["malleability"]["txids"]]
    tree = pmt.build_serialized(txids, data["malleability"]["mask"])
    cases.append((build_request(txids, data["malleability"]["mask"]), built(tree)))
    cases.append((extract_request(tree), not_extracted("equal_children")))
    # The tree of the node's `gettxoutproof` result.
    node = data["node"]
    txids = [bytes.fromhex(t) for t in node["txids"]]
    mask = [i == node["position"] for i in range(len(txids))]
    tree = bytes.fromhex(node["tree_hex"])
    cases.append((build_request(txids, mask), built(tree)))
    cases.append((extract_request(tree), extracted(pmt.full_root(txids), [(txids[node["position"]], node["position"])])))
    for case in data["accepted"]:
        matches = [(bytes.fromhex(t), i) for t, i in case["matched"]]
        cases.append((extract_request(bytes.fromhex(case["tree_hex"])), extracted(bytes.fromhex(case["root"]), matches)))
        if "txids" in case:
            # A mask with more entries than leaves.
            cases.append((build_request([bytes.fromhex(t) for t in case["txids"]], case["mask"]),
                          built(bytes.fromhex(case["tree_hex"]))))
    for case in data["rejected"]:
        cases.append((extract_request(bytes.fromhex(case["tree_hex"])), not_extracted(DIAGNOSTICS[case["error"]])))
    # The bound of the extractor: 16,666 transaction IDs are accepted, and 16,667 are not.
    for count in (MAX_TRANSACTIONS, MAX_TRANSACTIONS + 1):
        txids = [test_txid(j) for j in range(count)]
        mask = [j == 12345 for j in range(count)]
        tree = pmt.build_serialized(txids, mask)
        cases.append((build_request(txids, mask), built(tree)))
        cases.append((extract_request(tree), extracted(pmt.full_root(txids), [(txids[12345], 12345)])
                      if count == MAX_TRANSACTIONS else not_extracted("too_many_transactions")))
    for request, expected in cases:
        if request["op"] == "merkle.partial_tree_extract":
            assert expected_extract(bytes.fromhex(request["tree_hex"])) == expected
    return cases


def made(label: str) -> bytes:
    return pmt.sha256d(label.encode())


def mutation_bases() -> list[tuple[list[bytes], list[bool]]]:
    """Small lists with masks: one match, several matches, a last leaf of an odd level, and no match."""
    bases = []
    for count, selected in ((1, [0]), (2, [1]), (3, [1]), (3, [2]), (5, [0, 4]), (7, [3]), (7, []), (12, [9, 10]),
                            (13, [0, 6, 12])):
        txids = [made(f"M{count}-{i}") for i in range(count)]
        bases.append((txids, [i in selected for i in range(count)]))
    return bases


def pmt_mutations() -> list[tuple[dict, dict]]:
    """One change of a built tree for each rejection and each reader failure, with this file's expectation."""
    cases = []

    def add(count: int, hashes: list[bytes], flags: bytes) -> None:
        tree = pmt.serialize(count, hashes, flags)
        cases.append((extract_request(tree), expected_extract(tree)))

    for txids, mask in mutation_bases():
        count = len(txids)
        bits, hashes = pmt.build(txids, mask)
        flags = pmt.flag_bytes(bits)
        tree = pmt.serialize(count, hashes, flags)
        root = pmt.full_root(txids)
        accepted = extracted(root, [(t, i) for i, (t, m) in enumerate(zip(txids, mask)) if m])
        cases.append((build_request(txids, mask), built(tree)))
        cases.append((extract_request(tree), accepted))
        # Both forms of padding: the unused bits of the last flag byte are clear in the built tree and set here.
        if len(bits) % 8:
            padded = flags[:-1] + bytes([flags[-1] | (0xff << (len(bits) % 8)) & 0xff])
            cases.append((extract_request(pmt.serialize(count, hashes, padded)), accepted))
        # One flag byte too many, clear and set.
        add(count, hashes, flags + b"\x00")
        add(count, hashes, flags + b"\xff")
        # The count tests.
        add(0, hashes, flags)
        add(MAX_TRANSACTIONS + 1, hashes, flags)
        add(MAX_TRANSACTIONS, hashes, flags)
        if len(hashes) > 1:
            add(len(hashes) - 1, hashes, flags)
        add(count + 1, hashes, flags)
        # Fewer flag bits than hashes, and no flag byte.
        add(count, hashes + [made(f"extra-{i}") for i in range(8 * len(flags))], flags)
        add(count, hashes, b"")
        # A walk that needs one more bit: every flag bit set.
        add(count, hashes, b"\xff" * len(flags))
        # A walk that needs one more hash, and a tree with one hash too many.
        add(count, hashes[:-1], flags)
        add(count, hashes + [made("unused")], flags)
        add(count + 4, hashes + [made("unused")], flags)
        # A changed hash, which gives another root or another match.
        add(count, [hashes[0][:-1] + bytes([hashes[0][-1] ^ 1])] + hashes[1:], flags)
        # A copy of a hash at the next place, which can give two equal children.
        for at in range(len(hashes) - 1):
            add(count, hashes[:at + 1] + [hashes[at]] + hashes[at + 2:], flags)
        # Reader failures: each proper prefix at a field boundary and inside a field, and bytes after the tree.
        for cut in sorted({0, 3, 4, 5, 5 + 31, len(tree) - len(flags) - 1, len(tree) - 1}):
            if 0 <= cut < len(tree):
                cases.append((extract_request(tree[:cut]), expected_extract(tree[:cut])))
        cases.append((extract_request(tree + b"\x00"), expected_extract(tree + b"\x00")))
        # A count of hashes in a longer form than it needs, and a count above MAX_SIZE.
        body = b"".join(hashes) + pmt.compact_size(len(flags)) + flags
        head = count.to_bytes(4, "little")
        for form in (b"\xfd" + len(hashes).to_bytes(2, "little"), b"\xfe" + len(hashes).to_bytes(4, "little"),
                     b"\xff" + len(hashes).to_bytes(8, "little"), b"\xfe" + (MAX_SIZE + 1).to_bytes(4, "little"),
                     b"\xff" + (1 << 32).to_bytes(8, "little")):
            cases.append((extract_request(head + form + body), expected_extract(head + form + body)))
        tail = head + pmt.compact_size(len(hashes)) + b"".join(hashes)
        for form in (b"\xfd" + len(flags).to_bytes(2, "little"), b"\xfe" + (MAX_SIZE + 1).to_bytes(4, "little")):
            cases.append((extract_request(tail + form + flags), expected_extract(tail + form + flags)))
    # Two equal children by hand: the count 2, three set bits and one hash twice.
    add(2, [made("A"), made("A")], b"\x07")
    # A root that is a stored null hash: the one leaf of a count of 1, and a root with a clear flag bit.
    # The model succeeds with the null root, and Core's caller reads the null hash as a failure.
    add(1, [bytes(32)], b"\x01")
    add(3, [bytes(32)], b"\x00")
    # Each of the nine rejections, each reader failure and the accepted padding has a case.
    seen = set()
    for _, expected in cases:
        if "ok" in expected and "extracted" in expected["ok"]:
            seen.add(expected["ok"]["diagnostic"])
        elif "error" in expected:
            seen.add(expected["error"].get("reason", expected["error"]["kind"]))
    assert seen >= set(DIAGNOSTICS.values()) | {None, "null_root", "truncated", "non_canonical", "too_large",
                                                "trailing_bytes"}, seen
    return cases


def pmt_request_errors() -> list[tuple[dict, dict]]:
    """The builder outside its domain. Both programs give these request errors.

    The stream of the comparison holds no request error, so these cases are not in a set of `pmt_sets`.
    tests/oracle/requests.jsonl holds two of them for both programs."""
    return [
        (build_request([], []), request_error("txids_hex must have at least one entry")),
        (build_request([], [True]), request_error("txids_hex must have at least one entry")),
        (build_request([made("A"), made("B")], [True]),
         request_error("mask must have an entry for each entry of txids_hex")),
        (build_request([made("A"), made("B")], []),
         request_error("mask must have an entry for each entry of txids_hex")),
    ]


def pmt_generated() -> list[dict]:
    """Seeded requests. The generator is this function's own, so no other seeded set depends on it."""
    rng = random.Random(SEED)
    requests = []
    sizes = list(range(1, 41)) + [rng.randrange(41, 400) for _ in range(12)]
    for number, count in enumerate(sizes):
        txids = [rng.randbytes(32) for _ in range(count)]
        if count >= 2 and number % 5 == 2:
            # Two equal neighbours, or the last two pairs equal, so an expanded node can have equal children.
            at = rng.randrange(count - 1)
            txids[at + 1] = txids[at]
        if count >= 4 and number % 5 == 4:
            txids[-2:] = txids[-4:-2]
        for chance in (1, 2, 4, 16):
            mask = [rng.randrange(chance) == 0 for _ in range(count + rng.randrange(3))]
            requests.append(build_request(txids, mask))
            bits, hashes = pmt.build(txids, mask)
            flags = pmt.flag_bytes(bits)
            requests.append(extract_request(pmt.serialize(count, hashes, flags)))
            for _ in range(6):
                # One random damage of the tree: a count, a hash, a flag bit, or the length of a list.
                new_count, new_hashes, new_flags = count, list(hashes), bytearray(flags)
                kind = rng.randrange(8)
                if kind == 0:
                    new_count = rng.choice([0, count - 1, count + 1, 2 * count, MAX_TRANSACTIONS, MAX_TRANSACTIONS + 1])
                elif kind == 1:
                    at = rng.randrange(len(new_hashes))
                    flipped = bytearray(new_hashes[at])
                    flipped[rng.randrange(32)] ^= 1 << rng.randrange(8)
                    new_hashes[at] = bytes(flipped)
                elif kind == 2 and new_flags:
                    new_flags[rng.randrange(len(new_flags))] ^= 1 << rng.randrange(8)
                elif kind == 3:
                    new_hashes.pop(rng.randrange(len(new_hashes)))
                elif kind == 4:
                    new_hashes.insert(rng.randrange(len(new_hashes) + 1), rng.choice(new_hashes + [rng.randbytes(32)]))
                elif kind == 5 and new_flags:
                    new_flags.pop()
                elif kind == 6:
                    new_flags.append(rng.randrange(256))
                else:
                    new_hashes[rng.randrange(len(new_hashes))] = rng.choice(new_hashes)
                tree = pmt.serialize(max(new_count, 0), new_hashes, bytes(new_flags))
                if rng.randrange(10) == 0:
                    tree = tree[:rng.randrange(len(tree) + 1)] + rng.randbytes(rng.randrange(3))
                requests.append(extract_request(tree))
    for _ in range(200):
        # Random bytes after a small count, most of which the reader or the first tests reject.
        requests.append(extract_request(rng.randrange(40).to_bytes(4, "little") + rng.randbytes(rng.randrange(200))))
    return requests


def pmt_sets() -> list[tuple[str, list[dict]]]:
    return [("partial Merkle tree fixtures", [r for r, _ in pmt_fixtures()]),
            ("partial Merkle tree mutations", [r for r, _ in pmt_mutations()]),
            (GENERATED_SET, pmt_generated())]
