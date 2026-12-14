#!/usr/bin/env python3
"""The two mined AuxPoW blocks of design record 0018, section 10.2.

Usage:
  python3 -I scripts/mined_auxpow_block.py --build [--output FILE]
  python3 -I scripts/mined_auxpow_block.py --mine [--output FILE]
  python3 -I scripts/mined_auxpow_block.py --check [FILE]

A mainnet node accepts a header with an AuxPoW only when the scrypt digest of the parent header of
the AuxPoW meets the target of the block (src/dogecoin.cpp at the pin, lines 118 to 122). The two
blocks have such a parent header. One has an AuxPoW whose coinbase branch has 31 hashes, and the
other has 30 hashes. They are mined once, outside CI, and committed with their provenance. CI never
mines: `--check` builds each block again from its nonce and tests the digest, with no search.

scripts/auxpow_made_blocks.py fixes every byte of a block except the nonce of its parent header:

- The block is at height 371,337 on the made view of that module. Its header has the version
  `0x00620102`, the time 1,410,464,061, the `nBits` `0x1e0ffff0` and the nonce 0. Its Merkle root
  is the transaction ID of its one coinbase. Its `hashPrevBlock` is the hash of the last of the
  eleven made anchor headers (`anchor_headers`), so that a header index can hold its predecessor.
- The two blocks have the same 80 bytes, and so the same hash. Their AuxPoW differs.
- The parent coinbase holds the merged-mining marker, the hash of the block as the chain root, the
  size 1 and the nonce 0. The chain branch is empty.
- The coinbase branch is `branch_hashes(31)` or `branch_hashes(30)`. The Merkle root of the parent
  header is the fold of the transaction ID of the parent coinbase along it.
- The parent header has the version 1, and so the chain ID 0, which is not `0x62`.

The blocks are not the witness blocks of the Lean module: those have a zero `hashPrevBlock` and no
proof of work. The view and the recipe are the same.

**The proof of work.** It is the scrypt digest of the 80 bytes of the parent header with N 1024,
r 1 and p 1, as a little-endian number at most the target of the `nBits` of the block (src/pow.cpp,
`CheckProofOfWork`, and src/primitives/pureheader.cpp). `--mine` searches the nonce of each parent
header from 0 upwards and keeps the first nonce that meets the target. The target of `0x1e0ffff0`
is about 2^236, so one digest in about 2^20 meets it. The script uses `hashlib.scrypt` of the
Python standard library and runs no DogeLib code.

`--build` writes the file with the nonce 0 for each parent header and no provenance. Its blocks
have no proof of work. It serves a test of the blocks with `check_pow` false before the search.

**The file.** `tests/proposals/auxpow-coinbase-branch-bound/mined-blocks/blocks.json` has the
format `dogelib-mined-auxpow-blocks/1`: the height, the `nBits`, the hash of the block, the anchor
headers, the provenance of the mining run, and for each block the length of its coinbase branch,
the nonce of its parent header, the scrypt digest of that header in display order, the SHA-256 of
the block and its bytes. The provenance holds the command, the SHA-256 of this script and of
scripts/auxpow_made_blocks.py at the time of the run, the date, the Python version, the machine
and the seconds.

`--check` fails when a block of the file is not the block that the builder gives for its nonce,
when a digest is above the target, or when a field differs from the value that the script
computes. It also fails when the provenance lacks a field or has a field of another form: the two
script digests and the commit must be hexadecimal digests, the command a run of this script with
`--mine`, the date a date, and the seconds a positive number. The script digests stay those of
the mining run. The check does not compare them with the scripts of the checkout.

All citations refer to Dogecoin Core at e0a1c157791544e818c901bd9341896965afbf9d.
"""

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import platform
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import auxpow_made_blocks as made

FORMAT = "dogelib-mined-auxpow-blocks/1"
DEFAULT = ROOT / "tests" / "proposals" / "auxpow-coinbase-branch-bound" / "mined-blocks" / "blocks.json"
LENGTHS = (31, 30)
PROVENANCE_KEYS = {"scripts", "dogelib_commit", "command", "nice", "python", "machine", "date", "seconds"}


class MinedError(Exception):
    """A file that is not the file of the two mined blocks."""


def target_of(bits: int) -> int:
    """The target of a compact value with a positive mantissa and no overflow (src/arith_uint256.cpp, lines 204 to 222)."""
    size, word = bits >> 24, bits & 0x007fffff
    assert word and not bits & 0x00800000 and size <= 32
    return word >> 8 * (3 - size) if size <= 3 else word << 8 * (size - 3)


def scrypt_digest(header: bytes) -> bytes:
    return hashlib.scrypt(header, salt=header, n=1024, r=1, p=1, dklen=32)


def meets_target(header: bytes) -> bool:
    return int.from_bytes(scrypt_digest(header), "little") <= target_of(made.BITS)


def predecessor() -> bytes:
    """The hash of the last anchor header: the `hashPrevBlock` of both blocks."""
    return made.sha256d(made.anchor_headers()[-1])


def block_of(length: int, nonce: int) -> bytes:
    return made.made_block(length, prev=predecessor(), parent_nonce=nonce)


def parent_header(length: int, nonce: int) -> bytes:
    """The 80 bytes of the parent header of the block: the last 80 bytes of its full header."""
    block = block_of(length, nonce)
    return block[:len(block) - 1 - len(made.COINBASE)][-80:]


def search(length: int) -> int:
    """The first nonce from 0 whose parent header meets the target."""
    header = parent_header(length, 0)[:76]
    for nonce in range(1 << 32):
        if meets_target(header + nonce.to_bytes(4, "little")):
            return nonce
    raise MinedError(f"no nonce meets the target for {length} hashes")


def entry(length: int, nonce: int) -> dict:
    block = block_of(length, nonce)
    return {"coinbase_branch_length": length, "parent_nonce": nonce,
            "parent_pow_hash": scrypt_digest(parent_header(length, nonce))[::-1].hex(),
            "block_sha256": hashlib.sha256(block).hexdigest(), "block_hex": block.hex()}


def document(nonces: dict[int, int], provenance: dict | None) -> dict:
    return {"format": FORMAT, "network": "mainnet", "height": made.HEIGHT, "bits": made.BITS,
            "block_hash": made.sha256d(made.block_header(predecessor()))[::-1].hex(),
            "anchor_headers": [header.hex() for header in made.anchor_headers()],
            "provenance": provenance, "blocks": [entry(length, nonces[length]) for length in LENGTHS]}


def text_of(value: dict) -> str:
    return json.dumps(value, indent=1) + "\n"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_provenance(provenance) -> None:
    """Raise `MinedError` unless `provenance` has the form of the record of a mining run.

    The two script digests are those of the mining run. The check does not compare them with the
    scripts of the checkout, because a later edit of a script must not change the record of the run.
    `check` builds the blocks again with the scripts of the checkout instead."""
    def fail(what: str):
        raise MinedError(f"the provenance of the mining run: {what}")

    def hexadecimal(text, digits: int) -> bool:
        return isinstance(text, str) and len(text) == digits and all(c in "0123456789abcdef" for c in text)

    def natural(x) -> bool:
        return isinstance(x, int) and not isinstance(x, bool) and x >= 0

    if not isinstance(provenance, dict) or set(provenance) != PROVENANCE_KEYS:
        fail("the file has no provenance with the fields of a run")
    scripts = provenance["scripts"]
    if not isinstance(scripts, dict) or set(scripts) != {"mined_auxpow_block.py", "auxpow_made_blocks.py"} or \
            not all(hexadecimal(digest, 64) for digest in scripts.values()):
        fail("the scripts are not the two scripts with a SHA-256 each")
    if not hexadecimal(provenance["dogelib_commit"], 40):
        fail("the commit is not a commit hash of 40 hexadecimal digits")
    command = provenance["command"]
    if not isinstance(command, str) or "scripts/mined_auxpow_block.py --mine" not in command:
        fail("the command is not a run of this script with --mine")
    for key in ("python", "machine"):
        if not isinstance(provenance[key], str) or not provenance[key].strip():
            fail(f"{key} is not a text")
    try:
        if not isinstance(provenance["date"], str) or \
                datetime.date.fromisoformat(provenance["date"]).isoformat() != provenance["date"]:
            fail("the date is not a date of the form YYYY-MM-DD")
    except ValueError:
        fail("the date is not a date of the form YYYY-MM-DD")
    if not natural(provenance["seconds"]) or provenance["seconds"] == 0:
        fail("the seconds are not a positive number")
    if not isinstance(provenance["nice"], int) or isinstance(provenance["nice"], bool) or not 0 <= provenance["nice"] <= 19:
        fail("nice is not a number from 0 to 19")


def check(path: pathlib.Path) -> dict:
    """The file at `path`, after the checks of `--check`."""
    value = json.loads(path.read_text())
    if not isinstance(value, dict) or value.get("format") != FORMAT:
        raise MinedError(f"{path}: not a {FORMAT} file")
    blocks = value.get("blocks")
    if not isinstance(blocks, list) or [b.get("coinbase_branch_length") for b in blocks] != list(LENGTHS):
        raise MinedError("the file does not hold the block with 31 hashes and then the block with 30 hashes")
    nonces = {}
    for block in blocks:
        nonce = block.get("parent_nonce")
        if not isinstance(nonce, int) or isinstance(nonce, bool) or not 0 <= nonce < 1 << 32:
            raise MinedError("a nonce is not a number below 2^32")
        nonces[block["coinbase_branch_length"]] = nonce
    check_provenance(value.get("provenance"))
    provenance = value["provenance"]
    if value != document(nonces, provenance):
        raise MinedError("a field of the file differs from the value that the builder gives for the nonces")
    for length in LENGTHS:
        if not meets_target(parent_header(length, nonces[length])):
            raise MinedError(f"the parent header of the block with {length} hashes does not meet the target")
    return value


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--build", action="store_true", help="write the blocks with the nonce 0, without a proof of work")
    mode.add_argument("--mine", action="store_true", help="search the two nonces and write the file")
    mode.add_argument("--check", nargs="?", const=str(DEFAULT), metavar="FILE")
    parser.add_argument("--output", default=str(DEFAULT), metavar="FILE")
    args = parser.parse_args(argv)
    try:
        if args.check:
            value = check(pathlib.Path(args.check))
            print(f"mined AuxPoW blocks: 2 blocks at height {value['height']} with the hash {value['block_hash']}, "
                  f"31 and 30 hashes, both parent headers meet the target of {value['bits']:#x}")
            return 0
        output = pathlib.Path(args.output)
        if args.build:
            value = document({length: 0 for length in LENGTHS}, None)
        else:
            started = time.time()
            nonces = {length: search(length) for length in LENGTHS}
            commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
            provenance = {"scripts": {"mined_auxpow_block.py": sha256_file(pathlib.Path(__file__)),
                                      "auxpow_made_blocks.py": sha256_file(ROOT / "scripts" / "auxpow_made_blocks.py")},
                          "dogelib_commit": commit,
                          "command": "nice -n 19 python3 -I scripts/mined_auxpow_block.py --mine",
                          "nice": os.nice(0), "python": platform.python_version(), "machine": platform.machine(),
                          "date": datetime.date.today().isoformat(), "seconds": round(time.time() - started)}
            value = document(nonces, provenance)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text_of(value))
        print(f"wrote {output}: nonces {[b['parent_nonce'] for b in value['blocks']]}")
        return 0
    except (OSError, ValueError, KeyError, AssertionError, MinedError) as error:
        print(f"FAIL: {error}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
