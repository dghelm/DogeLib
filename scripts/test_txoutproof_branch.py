#!/usr/bin/env python3
"""Self-test of scripts/txoutproof_branch.py, without a node and without DogeLib code.

1. Made trees. For each count from 1 to 9 and each position, the test builds a
   partial Merkle tree with one match, in the order of Core's `TraverseAndBuild`
   (src/merkleblock.cpp, lines 78 to 94). The derived branch must be the
   branch of the full tree, and its fold must give the root. A tree with two
   matches and a tree with no match must fail.
2. The committed proof. `branch_fixture` accepts it. Each planted fault must
   fail: a changed tree hash, a changed flag bit, another count, a missing
   hash, bytes after the tree, a changed header byte, and a record that names
   another transaction.
3. The committed derived files are current, as `--check` requires.
"""

import copy
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import txoutproof_branch as tb


def compact_size(n):
    assert n < 253
    return bytes([n])


def build_tree(txids, matches):
    """A serialized partial Merkle tree, with a made 80-byte header before it."""
    count = len(txids)
    height = 0
    while tb.tree_width(count, height) > 1:
        height += 1
    bits, hashes = [], []

    def node(level, pos):
        ids = txids[pos << level:(pos + 1) << level]
        level_hashes = list(ids)
        for _ in range(level):
            if len(level_hashes) % 2:
                level_hashes.append(level_hashes[-1])
            level_hashes = [tb.sha256d(level_hashes[i] + level_hashes[i + 1]) for i in range(0, len(level_hashes), 2)]
        return level_hashes[0]

    def build(level, pos):
        parent = any(matches[pos << level:(pos + 1) << level])
        bits.append(1 if parent else 0)
        if level == 0 or not parent:
            hashes.append(node(level, pos))
        else:
            build(level - 1, 2 * pos)
            if 2 * pos + 1 < tb.tree_width(count, level - 1):
                build(level - 1, 2 * pos + 1)

    build(height, 0)
    flags = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        flags[i // 8] |= bit << (i % 8)
    header = bytes(80)
    return (header + count.to_bytes(4, 'little') + compact_size(len(hashes)) + b''.join(hashes)
            + compact_size(len(flags)) + bytes(flags))


def fails(action):
    try:
        action()
    except (tb.ProofError, KeyError, ValueError):
        return True
    return False


def main():
    failures = []

    def require(label, ok):
        if not ok:
            failures.append(label)

    cases = 0
    for count in range(1, 10):
        txids = [tb.sha256d(bytes([count, i])) for i in range(count)]
        for position in range(count):
            matches = [i == position for i in range(count)]
            found = tb.extract_branch(build_tree(txids, matches))
            expected = tb.full_tree_branch(txids, position)
            cases += 1
            require(f'made tree {count}/{position}: branch', found['branch'] == expected)
            require(f'made tree {count}/{position}: match', (found['txid'], found['position']) == (txids[position], position))
            require(f'made tree {count}/{position}: fold',
                    tb.fold(txids[position], found['branch'], position) == found['root'])
        if count >= 2:
            two = [i < 2 for i in range(count)]
            require(f'made tree {count}: two matches fail', fails(lambda: tb.extract_branch(build_tree(txids, two))))
        require(f'made tree {count}: no match fails',
                fails(lambda: tb.extract_branch(build_tree(txids, [False] * count))))

    record = json.loads((tb.FIXTURE / 'proof.json').read_text())
    require('the committed proof passes', not fails(lambda: tb.branch_fixture(record)))
    proof = bytes.fromhex(record['proof_hex'])
    header_length = len(tb.Reader(proof).full_header())
    tree = header_length  # the offset of the transaction count

    def with_proof(data):
        changed = copy.deepcopy(record)
        changed['proof_hex'] = bytes(data).hex()
        return changed

    def flip(offset, mask=1):
        data = bytearray(proof)
        data[offset] ^= mask
        return with_proof(data)

    hash_count = proof[tree + 4]
    flags_offset = tree + 5 + 32 * hash_count
    faults = {
        'a changed tree hash': flip(tree + 5 + 3),
        'a changed hash of the match': flip(tree + 5 + 32 * (hash_count - 2)),
        'a changed flag bit': flip(flags_offset + 1),
        'another count': flip(tree, 2),
        'a missing hash': with_proof(proof[:tree + 4] + bytes([hash_count - 1])
                                     + proof[tree + 5:flags_offset - 32] + proof[flags_offset:]),
        'bytes after the tree': with_proof(proof + b'\x00'),
        'a changed header byte': flip(70),
        'a changed payload byte': flip(100),
    }
    other = copy.deepcopy(record)
    other['txid'] = '00' * 32
    faults['a record of another transaction'] = other
    for label, changed in faults.items():
        require(f'planted fault: {label}', fails(lambda: tb.branch_fixture(changed)))

    stale = [str(path) for path, text in tb.outputs().items() if not path.exists() or path.read_text() != text]
    require(f'the derived files are current: {stale}', not stale)

    for label in failures:
        print(f'FAIL {label}', file=sys.stderr)
    print(f'txoutproof branch self-test: {cases} made trees, {len(faults)} planted faults, {len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
