#!/usr/bin/env python3
"""Count the lengths of the two Merkle branches of the AuxPoW headers of a set of blocks or headers,
and list the candidate blocks of the proposed revision AuxPowCoinbaseBranchBound (design record 0018,
section 10.3).

Usage:
  python3 -I scripts/auxpow_branch_counts.py --range NAME --request FILE [--check]
  python3 -I scripts/auxpow_branch_counts.py --blocks DIR [--name NAME] [--check]
  python3 -I scripts/auxpow_branch_counts.py --headers DIR [--name NAME] [--check]

The proposed revision forbids a block whose header has an AuxPoW with a coinbase branch of more than
30 hashes. A *candidate* is the height of such a header. The script reads the bytes of each header
and runs no DogeLib code, so a count is an expectation that no implementation under test produced.

With `--range`, FILE is the range request of scripts/impact_run.py for the range NAME
(`impact_run.py request`). The script reads the blocks of its `blocks_file`, whose heights must
follow each other. With `--blocks`, DIR is a block fixture with a `blocks.bin` file, whose heights
need not follow each other. With `--headers`, DIR is a full-header fixture with a `headers.txt`
file, such as `tests/block/mainnet-auxpow-activation-full-headers`: each line has a height and the
bytes of one full header in hexadecimal. NAME is the name of the count file, and the name of the
directory without `--name`.

**The two branches.** A header whose version has the AuxPoW flag, bit 8, carries an AuxPoW after
its 80 bytes (src/primitives/block.h at the pin, lines 23 to 47). The AuxPoW has this layout
(src/auxpow.h, lines 81 to 84 and 157 to 160):

```text
the transaction | hashBlock, 32 bytes | the coinbase branch | nIndex, 4 bytes |
the chain branch | nChainIndex, 4 bytes | the parent header, 80 bytes
```

Each branch is a CompactSize count and that number of 32-byte hashes. The *coinbase branch* is
`vMerkleBranch`, and the *chain branch* is `vChainMerkleBranch`. The length of a branch is its
number of hashes. `fetch_blocks.read_transaction` finds the end of the transaction. The script
fails on a header whose bytes do not end at the parent header, and on a block whose bytes do not
end at its last transaction.

**The count file.** Without `--check`, the script writes
`tests/proposals/auxpow-coinbase-branch-bound/<NAME>.json`:

| Field | Value |
| --- | --- |
| `format` | `dogelib-auxpow-branch-counts/1`. |
| `range` | NAME. |
| `source` | `range request`, `block fixture` or `header fixture`. |
| `first`, `last`, `blocks` | The lowest height, the highest height and the number of headers. |
| `blocks_sha256` | The SHA-256 of the blocks file, or of `headers.txt` for a header fixture. |
| `counts.headers` | The number of headers. |
| `counts.auxpow_headers` | The number of headers with an AuxPoW. |
| `counts.coinbase_branch` | The number of headers for each length of the coinbase branch. |
| `counts.chain_branch` | The number of headers for each length of the chain branch. |
| `largest.coinbase_branch`, `largest.chain_branch` | The largest length, and the first height that has it. Null with no AuxPoW header. |
| `lengths` | Only for a header fixture: for each header in order, its height, and the lengths of its coinbase branch and of its chain branch. Both are null for a header without an AuxPoW. |
| `candidate_blocks` | The number of candidates. |
| `candidates` | For each candidate: its height, its hash, the length of its coinbase branch, and `expected`. |

`expected` holds the fields of the `revised` object of a block that the baseline accepts and the
active revision rejects: the verdict `rejected`, the step `headerTest`, the rule
`coinbase_branch_too_long` and the length. The theorem `auxPowCoinbaseBranchBound_eq` gives that
result for a candidate that passes the four checks before `ConnectBlock` and does not have the hash
of the genesis block. The run check of scripts/impact_run.py requires each candidate to have it, so
every candidate of a run is a changed block.

With `--check`, the script fails when the committed file differs from the file that it computes.
The lane commits each list before the run of its range, and scripts/impact_run.py refuses a list
that is not committed.

A count is a statement about the headers that the script read. It says nothing about another
header, and nothing about the software of a miner.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import fetch_blocks

FORMAT = "dogelib-auxpow-branch-counts/1"
REVISION = "AuxPowCoinbaseBranchBound"
LISTS = ROOT / "tests" / "proposals" / "auxpow-coinbase-branch-bound"
MAX_COINBASE_BRANCH = 30
AUXPOW_FLAG = 0x100
SOURCES = ("range request", "block fixture", "header fixture")
HEADERS_FILE = "headers.txt"


class CountError(Exception):
    """An input that the script cannot read, or a count file in another form."""


def branch_lengths(reader: fetch_blocks.Reader) -> tuple[int, int] | None:
    """Read one full header at the position of `reader`.

    The result is the lengths of the coinbase branch and of the chain branch, or None for a header
    without an AuxPoW."""
    version = int.from_bytes(reader.take(80)[:4], "little")
    if not version & AUXPOW_FLAG:
        return None
    fetch_blocks.read_transaction(reader)
    reader.take(32)
    coinbase = reader.compact_size()
    reader.take(32 * coinbase)
    reader.take(4)
    chain = reader.compact_size()
    reader.take(32 * chain)
    reader.take(4)
    reader.take(80)
    return coinbase, chain


def header_lengths(raw: bytes) -> tuple[int, int] | None:
    """The branch lengths of the full header `raw`, which must end at the end of the header."""
    reader = fetch_blocks.Reader(raw)
    result = branch_lengths(reader)
    if reader.pos != len(raw):
        raise CountError("the bytes of a header do not end at its parent header")
    return result


def block_lengths(raw: bytes) -> tuple[int, int] | None:
    """The branch lengths of the header of the block `raw`, whose transactions must end at its end."""
    reader = fetch_blocks.Reader(raw)
    result = branch_lengths(reader)
    for _ in range(reader.compact_size()):
        fetch_blocks.read_transaction(reader)
    if reader.pos != len(raw):
        raise CountError("the bytes of a block do not end at its last transaction")
    return result


def read_headers(path: Path):
    """Yield `(height, raw_bytes)` for each line of a `headers.txt` file."""
    for number, line in enumerate(path.read_text().splitlines(), 1):
        fields = line.split()
        if len(fields) != 2 or not fields[0].isdigit():
            raise CountError(f"{path}: line {number} is not a height and a header")
        yield int(fields[0]), bytes.fromhex(fields[1])


def scan(records, lengths_of, following: bool, with_lengths: bool) -> dict:
    """The counts and the candidates of the records `(height, raw_bytes)`.

    With `following`, the height of each record must be one above the height before it."""
    coinbase_counts, chain_counts = {}, {}
    largest = {"coinbase_branch": None, "chain_branch": None}
    heights, lengths, candidates = [], [], []
    auxpow_headers = 0
    for height, raw in records:
        if heights and (height != heights[-1] + 1 if following else height <= heights[-1]):
            raise CountError(f"the header at {height} does not follow the height {heights[-1]}")
        heights.append(height)
        try:
            found = lengths_of(raw)
        except (fetch_blocks.FetchError, ValueError) as error:
            raise CountError(f"height {height}: {error}") from None
        lengths.append([height, None, None] if found is None else [height, found[0], found[1]])
        if found is None:
            continue
        auxpow_headers += 1
        for key, counts, length in (("coinbase_branch", coinbase_counts, found[0]),
                                    ("chain_branch", chain_counts, found[1])):
            counts[length] = counts.get(length, 0) + 1
            if largest[key] is None or length > largest[key]["length"]:
                largest[key] = {"length": length, "first_height": height}
        if found[0] > MAX_COINBASE_BRANCH:
            candidates.append({"height": height, "hash": fetch_blocks.display(fetch_blocks.sha256d(raw[:80])),
                               "coinbase_branch_length": found[0],
                               "expected": {"verdict": "rejected", "step": "headerTest",
                                            "rule": "coinbase_branch_too_long", "coinbase_branch_length": found[0]}})
    if not heights:
        raise CountError("the source holds no header")
    result = {"first": heights[0], "last": heights[-1], "blocks": len(heights),
              "counts": {"headers": len(heights), "auxpow_headers": auxpow_headers,
                         "coinbase_branch": {str(k): coinbase_counts[k] for k in sorted(coinbase_counts)},
                         "chain_branch": {str(k): chain_counts[k] for k in sorted(chain_counts)}},
              "largest": largest, "candidate_blocks": len(candidates), "candidates": candidates}
    if with_lengths:
        result["lengths"] = lengths
    return result


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 24), b""):
            digest.update(chunk)
    return digest.hexdigest()


def listing(name: str, path: Path, source: str) -> dict:
    """The count file with the name `name` of the blocks file or the headers file `path`."""
    if source == "header fixture":
        result = scan(read_headers(path), header_lengths, following=True, with_lengths=True)
    else:
        result = scan(fetch_blocks.read_blocks(path), block_lengths, following=source == "range request",
                      with_lengths=False)
    return {"format": FORMAT, "range": name, "source": source, "blocks_sha256": file_sha256(path), **result}


def text_of(value: dict) -> str:
    head = {key: item for key, item in value.items() if key != "lengths"}
    text = json.dumps(head, indent=2, sort_keys=True)
    if "lengths" in value:
        rows = ",\n".join("    " + json.dumps(row) for row in value["lengths"])
        text = text[:-2] + ',\n  "lengths": [\n' + rows + "\n  ]\n}"
    return text + "\n"


def list_path(name: str, lists: Path = LISTS) -> Path:
    return lists / f"{name}.json"


def check_form(value, name: str, where: str) -> dict:
    """`value` when it is a count file of this format for `name` whose counts agree with each other."""
    def fail(what: str):
        raise CountError(f"{where}: {what}")

    def natural(x) -> bool:
        return isinstance(x, int) and not isinstance(x, bool) and x >= 0

    def histogram(x) -> bool:
        return isinstance(x, dict) and all(isinstance(k, str) and k.isdigit() and str(int(k)) == k and natural(v) and v
                                           for k, v in x.items())

    if not isinstance(value, dict) or value.get("format") != FORMAT or value.get("range") != name:
        fail(f"not a {FORMAT} file of the range {name}")
    source = value.get("source")
    if source not in SOURCES:
        fail("an unknown source")
    keys = {"format", "range", "source", "blocks_sha256", "first", "last", "blocks", "counts", "largest",
            "candidate_blocks", "candidates"} | ({"lengths"} if source == "header fixture" else set())
    if set(value) != keys:
        fail("the fields are not those of the format")
    if not all(natural(value[key]) for key in ("first", "last", "blocks", "candidate_blocks")):
        fail("a height or a count is not a natural number")
    if not isinstance(value["blocks_sha256"], str) or len(value["blocks_sha256"]) != 64:
        fail("no SHA-256 of the source file")
    counts = value["counts"]
    if not isinstance(counts, dict) or set(counts) != {"headers", "auxpow_headers", "coinbase_branch", "chain_branch"}:
        fail("the counts have another form")
    if not natural(counts["headers"]) or not natural(counts["auxpow_headers"]) or counts["headers"] != value["blocks"]:
        fail("the number of headers differs from the number of blocks")
    largest = value["largest"]
    if not isinstance(largest, dict) or set(largest) != {"coinbase_branch", "chain_branch"}:
        fail("the largest lengths have another form")
    for key in ("coinbase_branch", "chain_branch"):
        if not histogram(counts[key]) or sum(counts[key].values()) != counts["auxpow_headers"]:
            fail(f"the counts of the {key} do not have the sum of the AuxPoW headers")
        top = largest[key]
        if not counts[key]:
            if top is not None:
                fail(f"a largest {key} with no AuxPoW header")
            continue
        if not isinstance(top, dict) or set(top) != {"length", "first_height"} or \
                top["length"] != max(int(k) for k in counts[key]) or not natural(top["first_height"]) or \
                not value["first"] <= top["first_height"] <= value["last"]:
            fail(f"the largest {key} is not the largest length of the counts, at a height of the range")
    candidates = value["candidates"]
    if not isinstance(candidates, list) or value["candidate_blocks"] != len(candidates):
        fail("the number of candidates differs from the list")
    long = sum(count for length, count in counts["coinbase_branch"].items() if int(length) > MAX_COINBASE_BRANCH)
    if long != len(candidates):
        fail("the candidates differ from the count of coinbase branches of more than 30 hashes")
    last = -1
    for candidate in candidates:
        if not isinstance(candidate, dict) or \
                set(candidate) != {"height", "hash", "coinbase_branch_length", "expected"}:
            fail("a candidate has another form")
        height, length = candidate["height"], candidate["coinbase_branch_length"]
        if not natural(height) or height <= last or not value["first"] <= height <= value["last"]:
            fail("the candidates are not in the order of their heights, inside the range")
        last = height
        if not natural(length) or length <= MAX_COINBASE_BRANCH:
            fail(f"height {height}: the candidate has no coinbase branch of more than 30 hashes")
        if not isinstance(candidate["hash"], str) or len(candidate["hash"]) != 64:
            fail(f"height {height}: no hash")
        if candidate["expected"] != {"verdict": "rejected", "step": "headerTest", "rule": "coinbase_branch_too_long",
                                     "coinbase_branch_length": length}:
            fail(f"height {height}: the expected result is not the rejection by the rule with the length")
    if source == "header fixture":
        rows = value["lengths"]
        if not isinstance(rows, list) or len(rows) != value["blocks"]:
            fail("the lengths do not have one row for each header")
        coinbase, chain = {}, {}
        for offset, row in enumerate(rows):
            if not isinstance(row, list) or len(row) != 3 or row[0] != value["first"] + offset or \
                    (row[1] is None) != (row[2] is None) or not all(x is None or natural(x) for x in row[1:]):
                fail("a row of the lengths has another form, or its height does not follow")
            if row[1] is not None:
                coinbase[str(row[1])] = coinbase.get(str(row[1]), 0) + 1
                chain[str(row[2])] = chain.get(str(row[2]), 0) + 1
        if coinbase != counts["coinbase_branch"] or chain != counts["chain_branch"]:
            fail("the lengths differ from the counts")
        if [(row[0], row[1]) for row in rows if row[1] is not None and row[1] > MAX_COINBASE_BRANCH] != \
                [(candidate["height"], candidate["coinbase_branch_length"]) for candidate in candidates]:
            fail("the lengths differ from the candidates")
    return value


def load(name: str, lists: Path = LISTS) -> dict:
    """The committed count file of `name`, after a check of its form."""
    path = list_path(name, lists)
    return check_form(json.loads(path.read_text()), name, str(path))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--range", metavar="NAME")
    source.add_argument("--blocks", metavar="DIR", help="a block fixture with a blocks.bin file")
    source.add_argument("--headers", metavar="DIR", help="a full-header fixture with a headers.txt file")
    parser.add_argument("--request", metavar="FILE", help="the range request, with --range")
    parser.add_argument("--name", metavar="NAME", help="the name of the count file, with --blocks or --headers")
    parser.add_argument("--check", action="store_true", help="compare with the committed count file")
    parser.add_argument("--lists", default=str(LISTS), metavar="DIR")
    args = parser.parse_args(argv)
    try:
        if args.range:
            if not args.request or args.name:
                raise CountError("--range needs --request, and takes no --name")
            name = args.range
            value = listing(name, Path(json.loads(Path(args.request).read_text())["blocks_file"]), "range request")
        else:
            if args.request:
                raise CountError("--blocks and --headers take no --request")
            directory = Path(args.blocks or args.headers)
            name = args.name or directory.resolve().name
            if args.blocks:
                value = listing(name, directory / fetch_blocks.BLOCKS_FILE, "block fixture")
            else:
                value = listing(name, directory / HEADERS_FILE, "header fixture")
        check_form(value, name, "the computed count file")
    except (OSError, ValueError, KeyError, AssertionError, CountError, fetch_blocks.FetchError) as error:
        print(f"FAIL: {error}")
        return 1
    text = text_of(value)
    path = list_path(name, Path(args.lists))
    if args.check:
        if not path.exists() or path.read_text() != text:
            print(f"FAIL: {path} differs from the count file that this script computes")
            return 1
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    counts, largest = value["counts"], value["largest"]

    def top(key: str) -> str:
        return "none" if largest[key] is None else f"{largest[key]['length']} at {largest[key]['first_height']}"

    print(f"{name}: heights {value['first']} to {value['last']}, {counts['headers']} headers, "
          f"{counts['auxpow_headers']} with an AuxPoW, {value['candidate_blocks']} candidates")
    print(f"  coinbase branch, headers by length: {json.dumps(counts['coinbase_branch'])}, largest {top('coinbase_branch')}")
    print(f"  chain branch, headers by length: {json.dumps(counts['chain_branch'])}, largest {top('chain_branch')}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
