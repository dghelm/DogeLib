#!/usr/bin/env python3
"""List the candidate blocks of the proposed revision No64ByteTransactions, and count transaction sizes
(design record 0017, section 10.3).

Usage:
  python3 -I scripts/size64_candidates.py --range NAME --request FILE [--check]
  python3 -I scripts/size64_candidates.py --blocks DIR [--name NAME] [--check]

The proposed revision forbids a block with a transaction whose base serialization has exactly 64
bytes. A *candidate block* has such a transaction. The script reads the bytes of each block and
runs no DogeLib code, so a list is an expectation that no implementation under test produced.

With `--range`, FILE is the range request of scripts/impact_run.py for the range NAME
(`impact_run.py request`). The script reads the blocks of its `blocks_file`, whose heights must
follow each other. With `--blocks`, DIR is a block fixture with a `blocks.bin` file, such as
`tests/block/mainnet-blocks/rule-changes`. Its heights need not follow each other. NAME is then
the name of the list, and the name of the directory without `--name`.

**The size.** The *base serialization* of a transaction is its serialization without witness
data: the version, the inputs, the outputs and the lock time (SOURCES.md, D4,
src/primitives/transaction.h, lines 245 to 272, with `SERIALIZE_TRANSACTION_NO_WITNESS`). For a
transaction in the base format it is the bytes of the transaction in the block. For a transaction
in the extended format, the script takes away the marker byte, the flag byte and the witness
stacks. The script finds the end of each field itself, and fails on a transaction whose bytes do
not end at its lock time.

**The list.** Without `--check`, the script writes
`tests/proposals/no-64-byte-transactions/<NAME>.json`:

| Field | Value |
| --- | --- |
| `format` | `dogelib-size64-candidates/1`. |
| `range` | NAME. |
| `source` | `range request` or `block fixture`. |
| `first`, `last`, `blocks` | The lowest height, the highest height and the number of blocks. |
| `blocks_sha256` | The SHA-256 of the blocks file. |
| `counts.transactions` | The number of transactions, coinbases included. |
| `counts.size64_transactions` | The number of transactions of 64 bytes. |
| `counts.sizes` | The number of transactions of each size from 60 to 70 bytes. |
| `candidate_blocks` | The number of candidate blocks. |
| `candidates` | For each candidate block: its height, its hash, the positions of its 64-byte transactions, and `expected`. |

`expected` holds the fields of the `revised` object of a block that the baseline accepts and the
active revision rejects: the verdict `rejected`, the step `blockTxTest`, the rule `size64` and the
position of the first 64-byte transaction. The theorem `no64ByteTransactions_eq` gives that result
for a candidate that passes the four checks before `ConnectBlock`. The run check of
scripts/impact_run.py requires each candidate to have it, so every candidate of a run is a
changed block.

With `--check`, the script fails when the committed file differs from the list that it computes.
The lane commits each list before the run of its range, and scripts/impact_run.py refuses a list
that is not committed.

A count is a statement about the blocks that the script read. It says nothing about another block
or about an unconfirmed transaction.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import fetch_blocks
from oracle_block_check import split_block

FORMAT = "dogelib-size64-candidates/1"
REVISION = "No64ByteTransactions"
LISTS = ROOT / "tests" / "proposals" / "no-64-byte-transactions"
RULE_SIZE = 64
SIZES = range(60, 71)
SOURCES = ("range request", "block fixture")


class SizeError(Exception):
    """An input that the script cannot read, or a list in another form."""


def read_size(data: bytes, pos: int) -> tuple[int, int]:
    """A CompactSize at `pos`, and the position after it."""
    if pos >= len(data):
        raise SizeError("a transaction ends inside a count")
    first = data[pos]
    if first < 0xfd:
        return first, pos + 1
    width = {0xfd: 2, 0xfe: 4, 0xff: 8}[first]
    if pos + 1 + width > len(data):
        raise SizeError("a transaction ends inside a count")
    return int.from_bytes(data[pos + 1:pos + 1 + width], "little"), pos + 1 + width


def base_size(tx: bytes) -> int:
    """The number of bytes of the base serialization of the transaction `tx`, as a block holds it."""
    if len(tx) < 10:
        raise SizeError("a transaction of fewer than 10 bytes")
    # Core reads an empty input list, then a flag byte that is not 0, as the extended format.
    extended = tx[4] == 0 and tx[5] != 0
    if extended and tx[5] != 1:
        raise SizeError("a transaction in the extended format with an unknown flag")
    inputs, pos = read_size(tx, 6 if extended else 4)
    for _ in range(inputs):
        size, pos = read_size(tx, pos + 36)
        pos += size + 4
    outputs, pos = read_size(tx, pos)
    for _ in range(outputs):
        size, pos = read_size(tx, pos + 8)
        pos += size
    witness = pos
    if extended:
        for _ in range(inputs):
            items, pos = read_size(tx, pos)
            for _ in range(items):
                size, pos = read_size(tx, pos)
                pos += size
    witness = pos - witness
    if pos + 4 != len(tx):
        raise SizeError("the bytes of a transaction do not end at its lock time")
    return len(tx) - (2 + witness if extended else 0)


def scan(blocks: Path, following: bool) -> dict:
    """The counts and the candidate blocks of the blocks file `blocks`.

    With `following`, the height of each block must be one above the height before it."""
    sizes = {size: 0 for size in SIZES}
    transactions = 0
    candidates = []
    heights = []
    for height, raw in fetch_blocks.read_blocks(blocks):
        if heights and (height != heights[-1] + 1 if following else height <= heights[-1]):
            raise SizeError(f"the block at {height} does not follow the height {heights[-1]}")
        heights.append(height)
        found = []
        for index, tx in enumerate(split_block(raw)[1]):
            size = base_size(tx)
            transactions += 1
            if size in sizes:
                sizes[size] += 1
            if size == RULE_SIZE:
                found.append(index)
        if found:
            candidates.append({"height": height, "hash": fetch_blocks.display(fetch_blocks.sha256d(raw[:80])),
                               "transactions": found,
                               "expected": {"verdict": "rejected", "step": "blockTxTest", "rule": "size64",
                                            "tx": found[0]}})
    if not heights:
        raise SizeError(f"{blocks} holds no block")
    return {"first": heights[0], "last": heights[-1], "blocks": len(heights),
            "counts": {"transactions": transactions, "size64_transactions": sizes[RULE_SIZE],
                       "sizes": {str(size): count for size, count in sizes.items()}},
            "candidate_blocks": len(candidates), "candidates": candidates}


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 24), b""):
            digest.update(chunk)
    return digest.hexdigest()


def listing(name: str, blocks: Path, source: str) -> dict:
    """The list with the name `name` of the blocks file `blocks`."""
    result = scan(blocks, following=source == "range request")
    return {"format": FORMAT, "range": name, "source": source, "blocks_sha256": file_sha256(blocks), **result}


def text_of(value: dict) -> str:
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def list_path(name: str, lists: Path = LISTS) -> Path:
    return lists / f"{name}.json"


def check_form(value, name: str, where: str) -> dict:
    """`value` when it is a list of this format for `name` whose counts agree with its candidates."""
    def fail(what: str):
        raise SizeError(f"{where}: {what}")

    def natural(x) -> bool:
        return isinstance(x, int) and not isinstance(x, bool) and x >= 0

    if not isinstance(value, dict) or value.get("format") != FORMAT or value.get("range") != name:
        fail(f"not a {FORMAT} list of the range {name}")
    if value.get("source") not in SOURCES:
        fail("an unknown source")
    if not all(natural(value.get(key)) for key in ("first", "last", "blocks", "candidate_blocks")):
        fail("a height or a count is not a natural number")
    if not isinstance(value.get("blocks_sha256"), str) or len(value["blocks_sha256"]) != 64:
        fail("no SHA-256 of the blocks file")
    counts = value.get("counts")
    if not isinstance(counts, dict) or set(counts) != {"transactions", "size64_transactions", "sizes"}:
        fail("the counts have another form")
    sizes = counts["sizes"]
    if not isinstance(sizes, dict) or set(sizes) != {str(size) for size in SIZES} or \
            not all(natural(count) for count in sizes.values()):
        fail("the sizes have another form")
    if not natural(counts["transactions"]) or counts["size64_transactions"] != sizes[str(RULE_SIZE)]:
        fail("the count of 64-byte transactions differs from the count of the size 64")
    candidates = value.get("candidates")
    if not isinstance(candidates, list) or value["candidate_blocks"] != len(candidates):
        fail("the number of candidate blocks differs from the list")
    last = -1
    total = 0
    for candidate in candidates:
        if not isinstance(candidate, dict) or set(candidate) != {"height", "hash", "transactions", "expected"}:
            fail("a candidate has another form")
        height, found = candidate["height"], candidate["transactions"]
        if not natural(height) or height <= last or not value["first"] <= height <= value["last"]:
            fail("the candidates are not in the order of their heights, inside the range")
        last = height
        if not isinstance(found, list) or not found or not all(natural(index) for index in found) or \
                found != sorted(set(found)):
            fail(f"height {height}: the positions have another form")
        if candidate["expected"] != {"verdict": "rejected", "step": "blockTxTest", "rule": "size64", "tx": found[0]}:
            fail(f"height {height}: the expected result is not the rejection at the first position")
        total += len(found)
    if total != counts["size64_transactions"]:
        fail("the positions of the candidates differ from the count of 64-byte transactions")
    return value


def load(name: str, lists: Path = LISTS) -> dict:
    """The committed list of `name`, after a check of its form."""
    path = list_path(name, lists)
    return check_form(json.loads(path.read_text()), name, str(path))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--range", metavar="NAME")
    source.add_argument("--blocks", metavar="DIR", help="a block fixture with a blocks.bin file")
    parser.add_argument("--request", metavar="FILE", help="the range request, with --range")
    parser.add_argument("--name", metavar="NAME", help="the name of the list, with --blocks")
    parser.add_argument("--check", action="store_true", help="compare with the committed list")
    parser.add_argument("--lists", default=str(LISTS), metavar="DIR")
    args = parser.parse_args(argv)
    try:
        if args.range:
            if not args.request or args.name:
                raise SizeError("--range needs --request, and takes no --name")
            name = args.range
            blocks = Path(json.loads(Path(args.request).read_text())["blocks_file"])
            value = listing(name, blocks, "range request")
        else:
            if args.request:
                raise SizeError("--blocks takes no --request")
            name = args.name or Path(args.blocks).resolve().name
            value = listing(name, Path(args.blocks) / fetch_blocks.BLOCKS_FILE, "block fixture")
        check_form(value, name, "the computed list")
    except (OSError, ValueError, KeyError, AssertionError, SizeError, fetch_blocks.FetchError) as error:
        print(f"FAIL: {error}")
        return 1
    text = text_of(value)
    path = list_path(name, Path(args.lists))
    if args.check:
        if not path.exists() or path.read_text() != text:
            print(f"FAIL: {path} differs from the list that this script computes")
            return 1
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    counts = value["counts"]
    near = ", ".join(f"{size}: {count}" for size, count in counts["sizes"].items())
    print(f"{name}: heights {value['first']} to {value['last']}, {value['blocks']} blocks, "
          f"{counts['transactions']} transactions, {counts['size64_transactions']} of 64 bytes, "
          f"{value['candidate_blocks']} candidate blocks")
    print(f"  transactions by size, 60 to 70 bytes: {near}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
