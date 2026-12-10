#!/usr/bin/env python3
"""Write tests/block/partial-merkle-tree.json: known answers for the partial Merkle tree.

The script uses Python's hashlib, its own reader of a block and the builder of
scripts/partial_merkle_tree.py. It does not read DogeLib, and it does not run
Dogecoin Core. Core references are at commit
e0a1c157791544e818c901bd9341896965afbf9d.

Usage:
  python3 -I tests/block/derive_partial_merkle_trees.py           write the file
  python3 -I tests/block/derive_partial_merkle_trees.py --check   compare it, write nothing

The file has five parts.

1. `pmt_test1`: the rule of Core's test `pmt_test1` (src/test/pmt_tests.cpp,
   lines 33 to 109). The counts are Core's: 1, 4, 7, 17, 56, 100, 127, 256,
   312, 513, 1000 and 4095. Transaction `j` of a count is Core's: an empty
   transaction of version 1 with `nLockTime = j`, whose 10 bytes are
   `01000000 00 00` and `j` in little-endian order. Its ID is the double
   SHA-256 of those bytes. The file does not hold the IDs.

   Core takes 14 random masks for each count from `insecure_rand`, with the
   inclusion chances 1, 1/2, 1/2, 1/4, 1/4 and so on to 1/128 (line 66). The
   file does not reproduce that generator. It takes 14 masks with the same
   chances from Python's `random.Random` with the seed 20261210, and records
   each mask as flag bytes, low bit first.

   For each mask the file holds the expected values of Core's assertions:
   the root of the full tree (lines 50 and 93), the size and the SHA-256 of
   the serialized tree, and the bound `10 + (258 * n + 7) / 8` on that size
   (lines 80 and 81). The matched IDs are the IDs that the mask selects, in
   order (line 97). For the counts up to 56 the file also holds the bytes of
   the serialized tree. Four pairs of a hash number and a bit number say
   which bit of the tree a check flips, as `Damage` does (lines 24 to 28 and
   100 to 106). After a flip the extractor must not give the root.

2. `malleability`: the twelve IDs and the mask of Core's test
   `pmt_malleability` (lines 111 to 125). The IDs are the 256-bit numbers 1 to
   10, then 9 and 10 again, in little-endian order. Core requires that
   `ExtractMatches` of the built tree fails.

3. `node`: the five transaction IDs of the mainnet block at height 1034383,
   from tests/block/mainnet-blocks/rule-changes/blocks.bin, and the position 2.
   The tree of that mask must be the tree in the `gettxoutproof` result of
   tests/block/mainnet-txoutproof/proof.json, which a node at v1.14.9 wrote.
   The script requires that equality for its own builder.

4. `accepted` and `rejected`: trees that the script writes by hand from made
   hashes, each with the result that Core's code gives by the reading below.
   The made hash `A` is the double SHA-256 of the one byte `A`, and so on.

   The base tree has the count 3 and the match of position 1. Its walk reads
   the bits 1, 1, 0, 1, 0 and the hashes A, B and the pair of C with itself.
   So its flag byte is 0x0b. The root is the root of the full tree of A, B, C.

   - `base`: accepted, with the match (B, 1).
   - `padding-set`: the flag byte 0xeb, with the three unused bits set.
     Accepted with the same result: line 175 compares numbers of bytes.
   - `long-mask`: the count 1 and the hash A, as the builder gives for the
     list [A] and the mask [true, false]. Accepted, with the match (A, 0).
   - `count-zero`: the base tree with the count 0. `noTransactions` (line 153).
   - `count-16667`: the base tree with the count 16667, above
     `MAX_BLOCK_BASE_SIZE / 60`. `tooManyTransactions` (line 156).
   - `more-hashes-than-count`: the base tree with the count 2.
     `tooManyHashes` (line 159).
   - `no-flag-bytes`: the base tree with no flag byte, so 0 bits and 3 hashes.
     `tooFewBits` (line 162).
   - `bits-run-out`: the count 16, eight hashes and the flag byte 0xff. The
     walk reads set bits down to the first leaves, and needs a ninth bit.
     `bitsExhausted` (line 97).
   - `hashes-run-out`: the base tree without its third hash.
     `hashesExhausted` (line 105).
   - `equal-children`: the count 2, the bits 1, 1, 1 and the hashes A and A.
     `equalChildren` (line 121).
   - `extra-flag-byte`: the base tree with a second flag byte 0x00. The walk
     reads 5 bits, which fill 1 byte, and the tree holds 2. `unusedBits`
     (line 175).
   - `extra-hash`: the count 4, the base bits, and the hashes A, B, X and D.
     The walk reads three hashes. `unusedHashes` (line 178).

5. `builder_errors`: the two inputs of the builder outside its domain that a
   test can hold: an empty list, and a mask that is shorter than the list.

Every hash in the file is in internal byte order, as the tree stores it.
"""

import hashlib
import json
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
import partial_merkle_tree as pmt

OUTPUT = ROOT / 'tests/block/partial-merkle-tree.json'
BLOCKS = ROOT / 'tests/block/mainnet-blocks/rule-changes/blocks.bin'
PROOF = ROOT / 'tests/block/mainnet-txoutproof/proof.json'
COUNTS = [1, 4, 7, 17, 56, 100, 127, 256, 312, 513, 1000, 4095]
BYTES_UP_TO = 56
SEED = 20261210
NODE_HEIGHT = 1034383
NODE_POSITION = 2


def test_txid(j):
    return pmt.sha256d(bytes.fromhex('01000000' + '00' + '00') + j.to_bytes(4, 'little'))


def pmt_test1_cases():
    rng = random.Random(SEED)
    cases = []
    for count in COUNTS:
        txids = [test_txid(j) for j in range(count)]
        root = pmt.full_root(txids)
        tree_height = 1
        n = count
        while n > 1:
            n = (n + 1) // 2
            tree_height += 1
        for att in range(1, 15):
            mask = [rng.getrandbits(att // 2) == 0 if att // 2 else True for _ in range(count)]
            bits, hashes = pmt.build(txids, mask)
            data = pmt.serialize(count, hashes, pmt.flag_bytes(bits))
            bound_n = min(count, 1 + sum(mask) * tree_height)
            bound = 10 + (258 * bound_n + 7) // 8
            if len(data) > bound:
                raise ValueError(f'count {count}, attempt {att}: the size is above the bound')
            case = dict(count=count, attempt=att, mask_hex=pmt.flag_bytes([int(m) for m in mask]).hex(),
                        matched=sum(mask), root=root.hex(), tree_size=len(data), size_bound=bound,
                        tree_sha256=hashlib.sha256(data).hexdigest(),
                        damage=[[rng.randrange(len(hashes)), rng.randrange(256)] for _ in range(4)])
            if count <= BYTES_UP_TO:
                case['tree_hex'] = data.hex()
            cases.append(case)
    return cases


def malleability():
    numbers = list(range(1, 11)) + [9, 10]
    return dict(txids=[n.to_bytes(32, 'little').hex() for n in numbers],
                mask=[False] * 9 + [True, True, False])


def block_txids(height):
    data, pos = BLOCKS.read_bytes(), 0
    while pos < len(data):
        record, length = int.from_bytes(data[pos:pos + 4], 'little'), int.from_bytes(data[pos + 4:pos + 8], 'little')
        raw, pos = data[pos + 8:pos + 8 + length], pos + 8 + length
        if record != height:
            continue
        sys.path.insert(0, str(ROOT / 'scripts'))
        import txoutproof_branch as tb
        reader = tb.Reader(raw)
        reader.full_header()
        return [pmt.sha256d(reader.transaction()) for _ in range(reader.compact_size())]
    raise ValueError(f'no block at height {height}')


def node_case():
    txids = block_txids(NODE_HEIGHT)
    mask = [i == NODE_POSITION for i in range(len(txids))]
    tree = pmt.build_serialized(txids, mask)
    proof = bytes.fromhex(json.loads(PROOF.read_text())['proof_hex'])
    if not proof.endswith(tree):
        raise ValueError('the built tree is not the tree of the node')
    return dict(block_height=NODE_HEIGHT, txids=[t.hex() for t in txids], position=NODE_POSITION,
                tree_hex=tree.hex(), proof='tests/block/mainnet-txoutproof/proof.json')


def made(label):
    return pmt.sha256d(label.encode())


def hand_cases():
    a, b, c, d, x = (made(label) for label in 'ABCDX')
    pair_cc = pmt.sha256d(c + c)
    root = pmt.full_root([a, b, c])
    base = [a, b, pair_cc]
    if pmt.build([a, b, c], [False, True, False]) != ([1, 1, 0, 1, 0], base):
        raise ValueError('the base tree is not the tree of the builder')
    if pmt.build([a], [True, False]) != ([1], [a]):
        raise ValueError('the tree of the long mask is not the tree of the builder')
    eight = [made(f'H{i}') for i in range(8)]

    def tree(count, hashes, flags):
        return pmt.serialize(count, hashes, bytes(flags)).hex()

    matched_b = [[b.hex(), 1]]
    accepted = [
        dict(name='base', tree_hex=tree(3, base, [0x0b]), root=root.hex(), matched=matched_b),
        dict(name='padding-set', tree_hex=tree(3, base, [0xeb]), root=root.hex(), matched=matched_b),
        dict(name='long-mask', tree_hex=tree(1, [a], [0x01]), root=a.hex(), matched=[[a.hex(), 0]],
             txids=[a.hex()], mask=[True, False]),
    ]
    rejected = [
        dict(name='count-zero', tree_hex=tree(0, base, [0x0b]), error='noTransactions'),
        dict(name='count-16667', tree_hex=tree(16667, base, [0x0b]), error='tooManyTransactions'),
        dict(name='more-hashes-than-count', tree_hex=tree(2, base, [0x0b]), error='tooManyHashes'),
        dict(name='no-flag-bytes', tree_hex=tree(3, base, []), error='tooFewBits'),
        dict(name='bits-run-out', tree_hex=tree(16, eight, [0xff]), error='bitsExhausted'),
        dict(name='hashes-run-out', tree_hex=tree(3, [a, b], [0x0b]), error='hashesExhausted'),
        dict(name='equal-children', tree_hex=tree(2, [a, a], [0x07]), error='equalChildren'),
        dict(name='extra-flag-byte', tree_hex=tree(3, base, [0x0b, 0x00]), error='unusedBits'),
        dict(name='extra-hash', tree_hex=tree(4, [a, b, x, d], [0x0b]), error='unusedHashes'),
    ]
    builder_errors = [
        dict(name='no-leaves', txids=[], mask=[], error='noLeaves'),
        dict(name='short-mask', txids=[a.hex(), b.hex()], mask=[True], error='shortMask'),
    ]
    return accepted, rejected, builder_errors


def fixture():
    accepted, rejected, builder_errors = hand_cases()
    return dict(
        source='tests/block/derive_partial_merkle_trees.py',
        method='hashlib and scripts/partial_merkle_tree.py, without DogeLib and without Dogecoin Core',
        core_commit='e0a1c157791544e818c901bd9341896965afbf9d',
        seed=SEED,
        pmt_test1=pmt_test1_cases(),
        malleability=malleability(),
        node=node_case(),
        accepted=accepted,
        rejected=rejected,
        builder_errors=builder_errors,
    )


def main(argv):
    text = json.dumps(fixture(), indent=1) + '\n'
    if argv == ['--check']:
        if not OUTPUT.exists() or OUTPUT.read_text() != text:
            print(f'FAIL: {OUTPUT.relative_to(ROOT)} is not the output of this script', file=sys.stderr)
            return 1
        print(f'{OUTPUT.relative_to(ROOT)}: equal to the output of the script')
        return 0
    if argv:
        print('usage: derive_partial_merkle_trees.py [--check]', file=sys.stderr)
        return 2
    OUTPUT.write_text(text)
    print(f'wrote {OUTPUT.relative_to(ROOT)}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
