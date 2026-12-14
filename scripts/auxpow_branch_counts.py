#!/usr/bin/env python3
"""Count the lengths of the two Merkle branches of the AuxPoW headers of a set of blocks or headers,
and list the candidate blocks of the proposed revision AuxPowCoinbaseBranchBound (design record 0018,
section 10.3).

Usage:
  python3 -I scripts/auxpow_branch_counts.py --range NAME --request FILE [--check]
  python3 -I scripts/auxpow_branch_counts.py --blocks DIR [--name NAME] [--check]
  python3 -I scripts/auxpow_branch_counts.py --headers DIR [--name NAME] [--check]
  python3 -I scripts/auxpow_branch_counts.py --node FIRST LAST [--state FILE] [--batch N]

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

**A count from a node.** With `--node FIRST LAST`, the script reads the full header of each height
from FIRST to LAST from a Dogecoin Core node over JSON-RPC, and keeps no header. LAST is at most
6,400,000: the script refuses a greater height before it makes a call. It sends three read-only
methods and no other: `getblockhash <height>`, `getblockheader <hash> false` and, once,
`getnetworkinfo`. At the pin, `getblockheader` with `false` gives the header of an AuxPoW block
with its AuxPoW (src/chain.cpp, lines 14 to 36, and src/rpc/blockchain.cpp, lines 726 to 730).
The calls go in JSON-RPC batches, one request at a time. The client is the client of
scripts/fetch_blocks.py, which reads the password from the environment variable
`DOGE_RPCPASSWORD` or from `~/.config/dogelib/node-rpc.env` and never prints it.

The script checks each header before it counts it:

1. The bytes are one full header: they end at the parent header, or after 80 bytes for a header
   without the AuxPoW flag. A header with the flag and 80 bytes fails.
2. The double SHA-256 of the first 80 bytes is the hash that `getblockhash` gave.
3. The previous-hash field is the hash of the height below. For FIRST, the hash of the height below
   is a pinned value of the repository, or else the node's own `getblockhash` answer.
4. The hash equals each pinned value that the repository has for the height
   (`fetch_blocks.Pins`): the checkpoints of Dogecoin Core, the committed header fixtures and the
   hash lists of the ranges.

So the 80 bytes of the counted headers are one hash chain through each pinned height. Above the
highest pinned height the 80 bytes link to it, and nothing pins their upper end: they rest on the
node. The hash of a header covers its 80 bytes and not its AuxPoW. So no pinned value
authenticates a branch or its length, also at a pinned height: the counts are evidence about the
full headers that the node returned. The script checks no proof of work and no AuxPoW.

The count file of a node run is `<LISTS>/mainnet-FIRST-LAST.json`. It has the source `node headers`
and the fields of the format, without `blocks_sha256` and `lengths`, and with these fields:

| Field | Value |
| --- | --- |
| `headers_chain_sha256` | A digest of all full headers in height order: `d` starts as 32 zero bytes, and for each header `d` becomes the SHA-256 of `d` and the SHA-256 of the header bytes. |
| `first_hash`, `last_hash` | The hashes of the first and the last header, in display order. |
| `previous` | `pinned` or `node`: where the hash below FIRST comes from. |
| `pinned_heights` | Each height of the run where a pinned value was compared. |
| `provenance` | The SHA-256 of this script and of scripts/fetch_blocks.py, the DogeLib commit, the date, the node version of `getnetworkinfo`, the three methods, the batch size and the seconds. |

After each batch the script writes its state to FILE, by default
`build/auxpow-branch-counts/mainnet-FIRST-LAST.state.json`. A run that stopped continues from that
file, and a completed run removes it. A failed check stops the run and writes no count file.

A count is a statement about the headers that the script read. It says nothing about another
header, and nothing about the software of a miner.
"""

import argparse
import datetime
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import fetch_blocks

FORMAT = "dogelib-auxpow-branch-counts/1"
REVISION = "AuxPowCoinbaseBranchBound"
LISTS = ROOT / "tests" / "proposals" / "auxpow-coinbase-branch-bound"
MAX_COINBASE_BRANCH = 30
AUXPOW_FLAG = 0x100
SOURCES = ("range request", "block fixture", "header fixture", "node headers")
HEADERS_FILE = "headers.txt"
NODE_SOURCE = "node headers"
# The highest height that a node run may request.
MAX_NODE_HEIGHT = 6400000
# The only methods that a node run sends.
RPC_METHODS = ("getblockhash", "getblockheader", "getnetworkinfo")
DEFAULT_BATCH = 500
STATE_DIRECTORY = ROOT / "build" / "auxpow-branch-counts"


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


class Tally:
    """The counts and the candidates of a sequence of headers, one header at a time."""

    def __init__(self, with_lengths: bool):
        self.coinbase_counts, self.chain_counts = {}, {}
        self.largest = {"coinbase_branch": None, "chain_branch": None}
        self.first = self.last = None
        self.headers = self.auxpow_headers = 0
        self.candidates = []
        self.lengths = [] if with_lengths else None

    def add(self, height: int, block_hash: bytes, found: tuple[int, int] | None) -> None:
        """Count the header at `height` with the hash `block_hash` and the branch lengths `found`."""
        if self.first is None:
            self.first = height
        self.last = height
        self.headers += 1
        if self.lengths is not None:
            self.lengths.append([height, None, None] if found is None else [height, found[0], found[1]])
        if found is None:
            return
        self.auxpow_headers += 1
        for key, counts, length in (("coinbase_branch", self.coinbase_counts, found[0]),
                                    ("chain_branch", self.chain_counts, found[1])):
            counts[length] = counts.get(length, 0) + 1
            if self.largest[key] is None or length > self.largest[key]["length"]:
                self.largest[key] = {"length": length, "first_height": height}
        if found[0] > MAX_COINBASE_BRANCH:
            self.candidates.append({"height": height, "hash": fetch_blocks.display(block_hash),
                                    "coinbase_branch_length": found[0],
                                    "expected": {"verdict": "rejected", "step": "headerTest",
                                                 "rule": "coinbase_branch_too_long",
                                                 "coinbase_branch_length": found[0]}})

    def result(self) -> dict:
        if not self.headers:
            raise CountError("the source holds no header")
        result = {"first": self.first, "last": self.last, "blocks": self.headers,
                  "counts": {"headers": self.headers, "auxpow_headers": self.auxpow_headers,
                             "coinbase_branch": {str(k): self.coinbase_counts[k] for k in sorted(self.coinbase_counts)},
                             "chain_branch": {str(k): self.chain_counts[k] for k in sorted(self.chain_counts)}},
                  "largest": self.largest, "candidate_blocks": len(self.candidates), "candidates": self.candidates}
        if self.lengths is not None:
            result["lengths"] = self.lengths
        return result

    def state(self) -> dict:
        """The tally as JSON, for the state file of a node run."""
        return {"coinbase_counts": {str(k): v for k, v in self.coinbase_counts.items()},
                "chain_counts": {str(k): v for k, v in self.chain_counts.items()}, "largest": self.largest,
                "first": self.first, "last": self.last, "headers": self.headers,
                "auxpow_headers": self.auxpow_headers, "candidates": self.candidates}

    @classmethod
    def from_state(cls, value: dict) -> "Tally":
        tally = cls(with_lengths=False)
        tally.coinbase_counts = {int(k): v for k, v in value["coinbase_counts"].items()}
        tally.chain_counts = {int(k): v for k, v in value["chain_counts"].items()}
        tally.largest, tally.first, tally.last = value["largest"], value["first"], value["last"]
        tally.headers, tally.auxpow_headers = value["headers"], value["auxpow_headers"]
        tally.candidates = value["candidates"]
        return tally


def scan(records, lengths_of, following: bool, with_lengths: bool) -> dict:
    """The counts and the candidates of the records `(height, raw_bytes)`.

    With `following`, the height of each record must be one above the height before it."""
    tally = Tally(with_lengths)
    for height, raw in records:
        if tally.last is not None and (height != tally.last + 1 if following else height <= tally.last):
            raise CountError(f"the header at {height} does not follow the height {tally.last}")
        try:
            found = lengths_of(raw)
        except (fetch_blocks.FetchError, ValueError) as error:
            raise CountError(f"height {height}: {error}") from None
        tally.add(height, fetch_blocks.sha256d(raw[:80]), found)
    return tally.result()


def node_scan(rpc, first: int, last: int, pins, state_path: Path, batch: int = DEFAULT_BATCH, progress=None,
              stop_after: int | None = None) -> dict | None:
    """Count the full headers of the heights `first` to `last` of the node behind `rpc`.

    The result has the fields of a count file of a node run, without `format`, `range`, `source` and
    `provenance`. With `stop_after`, the run stops after that number of batches and returns None,
    with its state in `state_path`. A failed check raises `CountError`, and the state file keeps the
    last batch that passed."""
    if not 0 < first <= last:
        raise CountError("a node run needs 0 < FIRST <= LAST")
    if last > MAX_NODE_HEIGHT:
        raise CountError(f"a node run reads no height above {MAX_NODE_HEIGHT}")
    if batch < 1:
        raise CountError("the batch size is at least 1")
    if state_path.exists():
        state = json.loads(state_path.read_text())
        if (state.get("first"), state.get("last")) != (first, last):
            raise CountError(f"{state_path} is the state of another run")
        tally = Tally.from_state(state["tally"])
        previous_hash, chain = bytes.fromhex(state["previous_hash"]), bytes.fromhex(state["chain"])
        next_height, seconds = state["next"], state["seconds"]
        previous, first_hash, pinned_heights = state["previous"], state["first_hash"], state["pinned_heights"]
    else:
        below = pins.lookup(first - 1)
        if below:
            if len({value for _, value in below}) != 1:
                raise CountError(f"the pinned values of height {first - 1} differ")
            previous, previous_hash = "pinned", below[0][1]
        else:
            previous, previous_hash = "node", node_hashes(rpc, [first - 1])[0]
        tally, chain, next_height, seconds, first_hash, pinned_heights = Tally(False), bytes(32), first, 0.0, None, []
    batches = 0
    while next_height <= last:
        if stop_after is not None and batches >= stop_after:
            return None
        started = time.monotonic()
        heights = list(range(next_height, min(next_height + batch, last + 1)))
        hashes = node_hashes(rpc, heights)
        raws = rpc.batch("getblockheader", [[fetch_blocks.display(block_hash), False] for block_hash in hashes])
        for height, block_hash, text in zip(heights, hashes, raws):
            try:
                if not isinstance(text, str):
                    raise ValueError("the result is not hexadecimal")
                raw = bytes.fromhex(text)
                found = header_lengths(raw)
            except (fetch_blocks.FetchError, ValueError, CountError) as error:
                raise CountError(f"height {height}: getblockheader: {error}") from None
            if fetch_blocks.sha256d(raw[:80]) != block_hash:
                raise CountError(f"height {height}: the header does not have the hash of getblockhash")
            if raw[4:36] != previous_hash:
                raise CountError(f"height {height}: the header does not link to the hash of height {height - 1}")
            pinned = pins.lookup(height)
            for name, value in pinned:
                if value != block_hash:
                    raise CountError(f"height {height}: the hash differs from the pinned value of {name}")
            if pinned:
                pinned_heights.append(height)
            if first_hash is None:
                first_hash = fetch_blocks.display(block_hash)
            chain = hashlib.sha256(chain + hashlib.sha256(raw).digest()).digest()
            tally.add(height, block_hash, found)
            previous_hash = block_hash
        next_height = heights[-1] + 1
        seconds += time.monotonic() - started
        batches += 1
        write_state(state_path, {"first": first, "last": last, "next": next_height, "previous": previous,
                                 "previous_hash": previous_hash.hex(), "chain": chain.hex(), "seconds": seconds,
                                 "first_hash": first_hash, "pinned_heights": pinned_heights, "tally": tally.state()})
        if progress is not None:
            progress(first, last, next_height, seconds)
    return {"headers_chain_sha256": chain.hex(), "first_hash": first_hash,
            "last_hash": fetch_blocks.display(previous_hash), "previous": previous, "pinned_heights": pinned_heights,
            "seconds": round(seconds), **tally.result()}


def node_hashes(rpc, heights: list[int]) -> list[bytes]:
    """The node's hash of each height, in the byte order of the digest."""
    hashes = []
    for height, value in zip(heights, rpc.batch("getblockhash", [[height] for height in heights])):
        try:
            if not isinstance(value, str) or len(value) != 64:
                raise ValueError
            hashes.append(bytes.fromhex(value)[::-1])
        except ValueError:
            raise CountError(f"getblockhash {height}: the result is not a hash") from None
    return hashes


def write_state(path: Path, value: dict) -> None:
    """Write the state file, by a rename of a complete file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    partial = path.with_suffix(path.suffix + ".partial")
    partial.write_text(json.dumps(value))
    os.replace(partial, path)


def node_listing(name: str, rpc, first: int, last: int, pins, state_path: Path, batch: int, progress=None) -> dict:
    """The count file with the name `name` of a node run."""
    if last > MAX_NODE_HEIGHT:
        raise CountError(f"a node run reads no height above {MAX_NODE_HEIGHT}")
    result = node_scan(rpc, first, last, pins, state_path, batch, progress)
    seconds = result.pop("seconds")
    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    provenance = {"scripts": {"auxpow_branch_counts.py": file_sha256(Path(__file__)),
                              "fetch_blocks.py": file_sha256(ROOT / "scripts" / "fetch_blocks.py")},
                  "dogelib_commit": commit, "date": datetime.date.today().isoformat(), "node_version": rpc.version(),
                  "methods": list(RPC_METHODS), "batch": batch, "seconds": seconds,
                  "python": platform.python_version()}
    return {"format": FORMAT, "range": name, "source": NODE_SOURCE, **result, "provenance": provenance}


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
    keys = {"format", "range", "source", "first", "last", "blocks", "counts", "largest", "candidate_blocks",
            "candidates"}
    if source == NODE_SOURCE:
        keys |= {"headers_chain_sha256", "first_hash", "last_hash", "previous", "pinned_heights", "provenance"}
    else:
        keys |= {"blocks_sha256"} | ({"lengths"} if source == "header fixture" else set())
    if set(value) != keys:
        fail("the fields are not those of the format")
    if not all(natural(value[key]) for key in ("first", "last", "blocks", "candidate_blocks")):
        fail("a height or a count is not a natural number")

    def hexadecimal(text, digits: int) -> bool:
        return isinstance(text, str) and len(text) == digits and all(c in "0123456789abcdef" for c in text)

    if source == NODE_SOURCE:
        if value["range"] != f"mainnet-{value['first']}-{value['last']}" or value["last"] > MAX_NODE_HEIGHT or \
                value["blocks"] != value["last"] - value["first"] + 1:
            fail("the name, the heights and the number of headers of a node run do not agree")
        if not all(hexadecimal(value[key], 64) for key in ("headers_chain_sha256", "first_hash", "last_hash")):
            fail("a digest of a node run is not 64 hexadecimal digits")
        if value["previous"] not in ("pinned", "node"):
            fail("the source of the hash below the first height is unknown")
        pinned = value["pinned_heights"]
        if not isinstance(pinned, list) or not all(natural(h) and value["first"] <= h <= value["last"] for h in pinned) \
                or pinned != sorted(set(pinned)):
            fail("the pinned heights are not heights of the run in order")
        provenance = value["provenance"]
        if not isinstance(provenance, dict) or set(provenance) != {"scripts", "dogelib_commit", "date", "node_version",
                                                                    "methods", "batch", "seconds", "python"}:
            fail("the provenance has other fields")
        scripts = provenance["scripts"]
        if not isinstance(scripts, dict) or set(scripts) != {"auxpow_branch_counts.py", "fetch_blocks.py"} or \
                not all(hexadecimal(digest, 64) for digest in scripts.values()):
            fail("the provenance does not have the SHA-256 of the two scripts")
        if not hexadecimal(provenance["dogelib_commit"], 40) or provenance["methods"] != list(RPC_METHODS):
            fail("the provenance has another commit form or other methods")
        try:
            dated = isinstance(provenance["date"], str) and \
                datetime.date.fromisoformat(provenance["date"]).isoformat() == provenance["date"]
        except ValueError:
            dated = False
        if not dated or not all(isinstance(provenance[key], str) and provenance[key].strip()
                                for key in ("node_version", "python")) or \
                not natural(provenance["batch"]) or provenance["batch"] < 1 or not natural(provenance["seconds"]):
            fail("a value of the provenance has another form")
    elif not isinstance(value["blocks_sha256"], str) or len(value["blocks_sha256"]) != 64:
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
    source.add_argument("--node", nargs=2, type=int, metavar=("FIRST", "LAST"),
                        help=f"the heights FIRST to LAST of a node, with LAST at most {MAX_NODE_HEIGHT}")
    parser.add_argument("--state", metavar="FILE", help="the state file of a node run")
    parser.add_argument("--batch", type=int, default=DEFAULT_BATCH, help="the calls of one JSON-RPC batch, with --node")
    parser.add_argument("--url", default=fetch_blocks.DEFAULT_URL, help="the JSON-RPC URL, without credentials")
    parser.add_argument("--user", default=fetch_blocks.DEFAULT_USER)
    parser.add_argument("--timeout", type=float, default=600.0, help="the seconds for one request, with --node")
    parser.add_argument("--request", metavar="FILE", help="the range request, with --range")
    parser.add_argument("--name", metavar="NAME", help="the name of the count file, with --blocks or --headers")
    parser.add_argument("--check", action="store_true", help="compare with the committed count file")
    parser.add_argument("--lists", default=str(LISTS), metavar="DIR")
    args = parser.parse_args(argv)
    state_path = None
    try:
        if args.node:
            first, last = args.node
            if args.request or args.name or args.check:
                raise CountError("--node takes no --request, no --name and no --check")
            if last > MAX_NODE_HEIGHT:
                raise CountError(f"a node run reads no height above {MAX_NODE_HEIGHT}")
            name = f"mainnet-{first}-{last}"
            state_path = Path(args.state) if args.state else STATE_DIRECTORY / f"{name}.state.json"
            password = fetch_blocks.read_password(os.environ, fetch_blocks.PASSWORD_FILE.expanduser())
            rpc = fetch_blocks.Rpc(args.url, args.user, password, fetch_blocks.http_transport(args.timeout))

            def progress(first_, last_, next_, seconds):
                done = next_ - first_
                if done % 10000 < args.batch or next_ > last_:
                    rate = done / seconds if seconds else 0.0
                    left = (last_ + 1 - next_) / rate if rate else 0.0
                    print(f"{done} of {last_ - first_ + 1} headers, {rate:.0f} headers a second, "
                          f"about {left / 3600:.2f} hours left", flush=True)

            value = node_listing(name, rpc, first, last, fetch_blocks.Pins.load(), state_path, args.batch, progress)
        elif args.range:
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
    except (OSError, ValueError, KeyError, AssertionError, CountError, fetch_blocks.FetchError,
            fetch_blocks.PasswordMissing) as error:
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
    if state_path is not None and state_path.exists():
        state_path.unlink()
    return 0


if __name__ == "__main__":
    sys.exit(main())
