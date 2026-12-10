#!/usr/bin/env python3
"""Sum the work of one mainnet header path above an anchor, without DogeLib code.

The script writes the expected values of the path check of `lake test`
(`checkMainnetPathWork` in `tests/KnownAnswers/HeaderSequence.lean`). The check is exit
condition 2 of design record 0015, stage 3.

Input
    tests/block/mainnet-bip66-full-headers/headers.txt, which SHA256SUMS pins. Each line
    holds a height and the bytes of one full header. The script reads only the first 80
    bytes of each header, the pure header. The README of the fixture records the source
    of the bytes.

The path
    The anchor is the first header of the fixture: height 1032483, display hash
    80d1364201e5df97e696c03bdd24dc885e8617b9de51e453c10a4f629b1e797a.
    The entries that the test supplies are the anchor and the ten headers above it,
    heights 1032483 to 1032493. The entry at 1032493 is the tip of the path.
    The path is the headers at heights 1032494 to 1032593.

Method
    For each header of the path, the script computes three values with Python integers
    and hashlib:

    1. The block hash: the double SHA-256 of the 80 bytes, in display order.
    2. The target of `nBits`, bytes 72 to 75 in little-endian order, by the rule of
       Core's `arith_uint256::SetCompact` (src/arith_uint256.cpp, lines 204 to 222, at
       revision e0a1c157791544e818c901bd9341896965afbf9d). The script requires a target
       that is not negative, does not overflow and is not zero.
    3. The block proof, by the closed form of Core's `GetBlockProof` (src/chain.cpp,
       lines 150 to 163): the floor of 2^256 / (target + 1).

    The work of a header is the sum of the block proofs from the first header of the
    path to that header, with no reduction modulo 2^256. It does not include the chain
    work of the tip, which the test supplies.

    The script also requires that each header's `hashPrevBlock` is the hash of the header
    before it, and that the anchor has its display hash.

Output
    tests/block/mainnet-bip66-full-headers/path-work.txt. Each line holds the height,
    the display hash and the decimal work of one header of the path.

With `--check`, the script writes nothing. It fails unless the committed file equals
the output.
"""

import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'tests/block/mainnet-bip66-full-headers'
ANCHOR_HEIGHT = 1032483
ANCHOR_HASH = '80d1364201e5df97e696c03bdd24dc885e8617b9de51e453c10a4f629b1e797a'
TIP_HEIGHT = 1032493
LAST_HEIGHT = 1032593


def display_hash(header):
    return hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()


def target_of(bits):
    """The target of a compact value, or None when it is negative, too large or zero."""
    size, word = bits >> 24, bits & 0x007fffff
    if word != 0 and bits & 0x00800000:
        return None
    if word != 0 and (size > 34 or (word > 0xff and size > 33) or (word > 0xffff and size > 32)):
        return None
    target = word >> (8 * (3 - size)) if size <= 3 else word << (8 * (size - 3))
    return target if target != 0 else None


def path_lines():
    headers = {}
    for line in (FIXTURE / 'headers.txt').read_text().splitlines():
        height, data = line.split(' ')
        headers[int(height)] = bytes.fromhex(data)[:80]
    if display_hash(headers[ANCHOR_HEIGHT]) != ANCHOR_HASH:
        raise ValueError('the anchor does not have its hash')
    for height in range(ANCHOR_HEIGHT + 1, LAST_HEIGHT + 1):
        if headers[height][4:36][::-1].hex() != display_hash(headers[height - 1]):
            raise ValueError(f'height {height}: predecessor link')
    lines, work = [], 0
    for height in range(TIP_HEIGHT + 1, LAST_HEIGHT + 1):
        target = target_of(int.from_bytes(headers[height][72:76], 'little'))
        if target is None:
            raise ValueError(f'height {height}: invalid target')
        work += 2 ** 256 // (target + 1)
        lines.append(f'{height} {display_hash(headers[height])} {work}\n')
    return ''.join(lines)


def main():
    output = FIXTURE / 'path-work.txt'
    text = path_lines()
    if sys.argv[1:] == ['--check']:
        if not output.exists() or output.read_text() != text:
            print(f'FAIL: {output.relative_to(ROOT)} is not the output of this script', file=sys.stderr)
            return 1
        print(f'{output.relative_to(ROOT)}: {len(text.splitlines())} headers, equal to the computed sums')
        return 0
    if sys.argv[1:]:
        print('usage: path_chain_work.py [--check]', file=sys.stderr)
        return 2
    output.write_text(text)
    print(f'wrote {output.relative_to(ROOT)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
