#!/usr/bin/env python3
"""A partial Merkle tree in Python, without DogeLib code.

The module follows Core's `CPartialMerkleTree` at revision
e0a1c157791544e818c901bd9341896965afbf9d: `CalcTreeWidth` (src/merkleblock.h,
lines 66 to 68), `CalcHash` and `TraverseAndBuild` (src/merkleblock.cpp, lines
61 to 94), and the serialization (src/merkleblock.h, lines 87 to 105).

`scripts/test_txoutproof_branch.py` and `tests/block/derive_partial_merkle_trees.py`
import it. It uses hashlib and Python integers only.
"""

import hashlib


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def tree_width(count, height):
    """`CalcTreeWidth`: the number of nodes at a height."""
    return (count + (1 << height) - 1) >> height


def tree_height(count):
    """The least height whose width is at most 1."""
    height = 0
    while tree_width(count, height) > 1:
        height += 1
    return height


def node_hash(txids, height, pos):
    """`CalcHash`: the hash of one node, from the level of the transaction IDs up."""
    level = list(txids[pos << height:(pos + 1) << height])
    for _ in range(height):
        if len(level) % 2:
            level.append(level[-1])
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def full_root(txids):
    """The root by the full tree: every level, with a copy of the last hash of an odd level."""
    level = list(txids)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def build(txids, matches):
    """`TraverseAndBuild` from the root: the flag bits and the hashes, in the order of the walk."""
    count = len(txids)
    bits, hashes = [], []

    def walk(height, pos):
        parent = any(matches[pos << height:min((pos + 1) << height, count)])
        bits.append(1 if parent else 0)
        if height == 0 or not parent:
            hashes.append(node_hash(txids, height, pos))
        else:
            walk(height - 1, 2 * pos)
            if 2 * pos + 1 < tree_width(count, height - 1):
                walk(height - 1, 2 * pos + 1)

    walk(tree_height(count), 0)
    return bits, hashes


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def flag_bytes(bits):
    """The flag bits, eight to a byte from the low bit. The unused bits of the last byte are clear."""
    data = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        data[i // 8] |= bit << (i % 8)
    return bytes(data)


def serialize(count, hashes, flags):
    """The serialization: the 32-bit count, the hashes after their count, the flag bytes after theirs."""
    return (count.to_bytes(4, 'little') + compact_size(len(hashes)) + b''.join(hashes)
            + compact_size(len(flags)) + flags)


def build_serialized(txids, matches):
    """The serialized tree of Core's constructor for a list of IDs and a match mask."""
    bits, hashes = build(txids, matches)
    return serialize(len(txids), hashes, flag_bytes(bits))
