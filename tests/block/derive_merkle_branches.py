#!/usr/bin/env python3
"""Write tests/block/merkle-branch.json: Merkle branches by the full-tree method.

The script uses Python's hashlib and its own readers. It does not read DogeLib,
and it does not run Dogecoin Core.

Method. The script holds every level of the tree in memory. A level with an
odd number of hashes gets a copy of its last hash. The next level is the
double SHA-256 of each pair. The branch of a position has one hash for each
level below the root: the other hash of the pair of that position. The next
position is the position divided by 2. This is the method of the function
`BlockGetMerkleBranch` in Core's test (src/test/merkle_tests.cpp, lines 42 to
55, at commit e0a1c157791544e818c901bd9341896965afbf9d), which `merkle_test`
compares with `BlockMerkleBranch` at lines 126 to 128. It is not the one-pass
method of `MerkleComputation` in src/consensus/merkle.cpp.

Inputs.

1. tests/block/merkle.json: the leaf lists of the records with `mutation` 0
   and `count` from 1 to 16. The README of tests/block gives their provenance:
   the deterministic transactions of `merkle_test`. The script checks its own
   root of each list against the root of the record.
2. tests/block/mainnet-blocks/rule-changes/blocks.bin: the mainnet block at
   height 145,000. The script reads the 80-byte header and each transaction
   with its own reader. The double SHA-256 of the header must be the hash of
   Core's checkpoint at that height (src/chainparams.cpp, line 184). Each
   transaction ID is the double SHA-256 of the transaction bytes. The expected
   root is bytes 36 to 67 of the header, not a value that the script computes.
   The script's own root of the transaction IDs must equal it.

Output. One JSON object. Each hash is in display order: the bytes reversed, in
hexadecimal. `branches[p]` is the branch of position `p`, from the leaf level
up. `depth` is the number of levels below the root.

Usage: python3 -I tests/block/derive_merkle_branches.py tests/block/merkle-branch.json
"""

import hashlib
import json
import sys
from pathlib import Path

CORE_COMMIT = "e0a1c157791544e818c901bd9341896965afbf9d"
HERE = Path(__file__).resolve().parent
MERKLE_JSON = HERE / "merkle.json"
BLOCKS_BIN = HERE / "mainnet-blocks" / "rule-changes" / "blocks.bin"
BLOCK_HEIGHT = 145000
# src/chainparams.cpp, line 184: the checkpoint at height 145000.
BLOCK_HASH = "cc47cae70d7c5c92828d3214a266331dde59087d4a39071fa76ddfff9b7bde72"
# src/primitives/pureheader.h, line 23: VERSION_AUXPOW.
VERSION_AUXPOW = 1 << 8


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def display(value: bytes) -> str:
    return value[::-1].hex()


def levels(leaves: list[bytes]) -> list[list[bytes]]:
    """Every level of the tree, from the leaves to the root, each one padded."""
    result = []
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        result.append(level)
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    result.append(level)
    return result


def branch(tree: list[list[bytes]], position: int) -> list[bytes]:
    hashes = []
    for level in tree[:-1]:
        hashes.append(level[position ^ 1])
        position //= 2
    return hashes


def record(leaves: list[bytes], root: bytes) -> dict:
    tree = levels(leaves)
    if tree[-1] != [root]:
        raise SystemExit("the root of the full tree differs from the expected root")
    return {
        "count": len(leaves),
        "depth": len(tree) - 1,
        "leaves": [display(leaf) for leaf in leaves],
        "root": display(root),
        "branches": [[display(h) for h in branch(tree, p)] for p in range(len(leaves))],
    }


def deterministic() -> list[dict]:
    rows = json.loads(MERKLE_JSON.read_text())
    chosen = [row for row in rows if row["mutation"] == 0 and 1 <= row["count"] <= 16]
    if [row["count"] for row in chosen] != list(range(1, 17)):
        raise SystemExit("merkle.json lacks an unmutated list of a size from 1 to 16")
    return [
        record([bytes.fromhex(leaf)[::-1] for leaf in row["leaves"]], bytes.fromhex(row["root"])[::-1])
        for row in chosen
    ]


class Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def take(self, size: int) -> bytes:
        if self.pos + size > len(self.data):
            raise SystemExit("truncated block")
        value = self.data[self.pos:self.pos + size]
        self.pos += size
        return value

    def compact_size(self) -> int:
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        return int.from_bytes(self.take({253: 2, 254: 4, 255: 8}[tag]), "little")


def transaction_id(reader: Reader) -> bytes:
    """Read one transaction without witness data, and return its ID."""
    start = reader.pos
    reader.take(4)
    inputs = reader.compact_size()
    if inputs == 0:
        raise SystemExit("a transaction has no input, so the reader cannot take it as the base form")
    for _ in range(inputs):
        reader.take(36)
        reader.take(reader.compact_size())
        reader.take(4)
    for _ in range(reader.compact_size()):
        reader.take(8)
        reader.take(reader.compact_size())
    reader.take(4)
    return sha256d(reader.data[start:reader.pos])


def block_bytes() -> bytes:
    data = BLOCKS_BIN.read_bytes()
    pos = 0
    while pos < len(data):
        height = int.from_bytes(data[pos:pos + 4], "little")
        length = int.from_bytes(data[pos + 4:pos + 8], "little")
        if height == BLOCK_HEIGHT:
            return data[pos + 8:pos + 8 + length]
        pos += 8 + length
    raise SystemExit(f"blocks.bin has no block at height {BLOCK_HEIGHT}")


def mainnet() -> dict:
    reader = Reader(block_bytes())
    header = reader.take(80)
    if display(sha256d(header)) != BLOCK_HASH:
        raise SystemExit("the header does not have the hash of Core's checkpoint")
    if int.from_bytes(header[:4], "little") & VERSION_AUXPOW:
        raise SystemExit("the header has the AuxPoW flag, and this reader takes no payload")
    ids = [transaction_id(reader) for _ in range(reader.compact_size())]
    if reader.pos != len(reader.data):
        raise SystemExit("bytes remain after the last transaction")
    result = record(ids, header[36:68])
    return {"height": BLOCK_HEIGHT, "hash": BLOCK_HASH, **result}


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    output = {
        "source": "tests/block/derive_merkle_branches.py",
        "method": "Full tree with padded levels, by Python hashlib. See the docstring of the source.",
        "core_commit": CORE_COMMIT,
        "deterministic": deterministic(),
        "mainnet": mainnet(),
    }
    Path(argv[1]).write_text(json.dumps(output, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
