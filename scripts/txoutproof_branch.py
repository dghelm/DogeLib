#!/usr/bin/env python3
"""Derive the fixtures of the light-client example, without DogeLib code.

The example is stage 5 of design record 0015: one mainnet transaction, its
Merkle branch, its header and a header path above an anchor. This script
writes the derived fixtures and the Lean data module of the example from
committed bytes.

Usage:
  python3 -I scripts/txoutproof_branch.py           write the derived files
  python3 -I scripts/txoutproof_branch.py --check   compare them, write nothing
  python3 -I scripts/txoutproof_branch.py fetch     read the proof from a node

Inputs
  tests/block/mainnet-txoutproof/proof.json
      The result of `gettxoutproof` from a Dogecoin Core node, with the command
      that made it and the version that the node reported. `fetch` writes it.
  tests/block/mainnet-blocks/rule-changes/blocks.bin
      The committed block at height 1034383, for the independent branch.
  tests/block/mainnet-bip66-full-headers/headers.txt
      The committed full headers at heights 1032483 to 1034390 (D81).
  tests/block/mainnet-blocks/ranges/D/hashes.txt
      The committed block hashes of heights 1033383 to 1034383. The script
      requires the hash of the anchor to be the hash of its line.

The example
  The block is at height 1034383. The transaction is at position 2 of its 5
  transactions. The anchor is the header at height 1034352, and the supplied
  entries are the headers at heights 1034352 to 1034362. The entry at 1034362
  is the tip. The path is the 27 full headers at heights 1034363 to 1034389,
  and the header of the block is at position 20 of the path.

Method of the branch
  `gettxoutproof` returns a serialized `CMerkleBlock` (src/merkleblock.h at
  revision e0a1c157791544e818c901bd9341896965afbf9d): a full block header, then
  a `CPartialMerkleTree`. The full header is the 80-byte header and, when bit 8
  of the version is set, the AuxPoW payload. The tree is a 32-bit transaction
  count, a list of hashes and a list of flag bits, eight to a byte from the
  low bit.

  The script walks the tree in the order of `TraverseAndExtract`
  (src/merkleblock.cpp, lines 96 to 132), with the failures of
  `ExtractMatches` (lines 150 to 181). It requires exactly one matched leaf.
  Where the walk returns from the subtree that holds the match, it records the
  hash of the other subtree. Without a right subtree, that hash is the hash of
  the left one. The recorded hashes from the leaf up are the single branch.
  The position of the matched leaf is the index.

  Then the script computes the branch a second time from the committed block,
  by the full tree: it hashes each transaction, builds every level, and takes
  the neighbour of the position at each level. It requires that the two
  branches are equal. It also requires the header of the proof to be the
  header of the block, and the fold of the transaction ID along the branch to
  be the Merkle root field of the header.

Method of the path
  For each header of the path the script computes the block hash and the
  block proof, as `scripts/path_chain_work.py` does: the target of `nBits` by
  the rule of Core's `SetCompact` (src/arith_uint256.cpp, lines 204 to 222),
  and the floor of 2^256 / (target + 1) (src/chain.cpp, lines 150 to 163).
  The work of a header is the sum of the block proofs from the first header
  of the path to that header, with no reduction. It does not include the
  chain work of the tip.

Outputs
  tests/block/mainnet-txoutproof/branch.json   the branch and its transaction
  tests/block/mainnet-txoutproof/path.json     the anchor, the tip and the path
  tests/downstream/LightClient/Data.lean       the same data for the example

Every hash in the JSON files is in display order, as Core's RPC prints it.

`fetch` makes two read-only calls, `getnetworkinfo` and `gettxoutproof`. It
takes the password as `scripts/fetch_blocks.py` does: from the environment
variable DOGE_RPCPASSWORD, or from ~/.config/dogelib/node-rpc.env. It does not
print the password, and it writes no host, user or password to the fixture.
"""

import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'tests/block/mainnet-txoutproof'
BLOCKS = ROOT / 'tests/block/mainnet-blocks/rule-changes/blocks.bin'
HEADERS = ROOT / 'tests/block/mainnet-bip66-full-headers/headers.txt'
RANGE_HASHES = ROOT / 'tests/block/mainnet-blocks/ranges/D/hashes.txt'
DATA_MODULE = ROOT / 'tests/downstream/LightClient/Data.lean'

BLOCK_HEIGHT = 1034383
BLOCK_HASH = '251f53c3e66f122347b7667c45aaadfffb52c2a05b8c80edcce68450b639f7f6'
TXID = '7e484c7941232fd4c15b2fa39a681e72762c0f7f5679b44513f3d07ad62f596c'
ANCHOR_HEIGHT = 1034352
TIP_HEIGHT = 1034362
LAST_HEIGHT = 1034389
AUXPOW_FLAG = 0x100
MAX_BLOCK_SIZE = 1000000


class ProofError(Exception):
    """The proof or a fixture does not have the required form."""


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def display(digest):
    return digest[::-1].hex()


class Reader:
    """A cursor over bytes, with the readers of Core's serialization."""

    def __init__(self, data):
        self.data, self.pos = data, 0

    def take(self, size):
        end = self.pos + size
        if end > len(self.data):
            raise ProofError('truncated input')
        value, self.pos = self.data[self.pos:end], end
        return value

    def number(self, size):
        return int.from_bytes(self.take(size), 'little')

    def compact_size(self):
        tag = self.number(1)
        return tag if tag < 253 else self.number({253: 2, 254: 4, 255: 8}[tag])

    def transaction(self):
        """Skip one transaction in the base format, and return its bytes."""
        start = self.pos
        self.take(4)
        for _ in range(self.compact_size()):
            self.take(36)
            self.take(self.compact_size())
            self.take(4)
        for _ in range(self.compact_size()):
            self.take(8)
            self.take(self.compact_size())
        self.take(4)
        return self.data[start:self.pos]

    def full_header(self):
        """Skip one full header, and return its bytes."""
        start = self.pos
        version = int.from_bytes(self.take(80)[:4], 'little')
        if version & AUXPOW_FLAG:
            # CAuxPow (src/auxpow.h): the coinbase transaction, the block hash,
            # the coinbase branch and its index, the chain branch and its
            # index, and the parent header.
            self.transaction()
            self.take(32)
            self.take(32 * self.compact_size())
            self.take(4)
            self.take(32 * self.compact_size())
            self.take(4)
            self.take(80)
        return self.data[start:self.pos]


def tree_width(count, height):
    return (count + (1 << height) - 1) >> height


def extract_branch(proof):
    """The full header, the count, the matched ID, its position and its branch."""
    reader = Reader(proof)
    header = reader.full_header()
    count = reader.number(4)
    hashes = [reader.take(32) for _ in range(reader.compact_size())]
    flag_bytes = reader.take(reader.compact_size())
    if reader.pos != len(proof):
        raise ProofError('bytes after the partial Merkle tree')
    bits = [(flag_bytes[i // 8] >> (i % 8)) & 1 for i in range(8 * len(flag_bytes))]
    if count == 0 or count > MAX_BLOCK_SIZE // 60:
        raise ProofError('transaction count out of range')
    if len(hashes) > count or len(bits) < len(hashes):
        raise ProofError('too many hashes or too few flag bits')
    height = 0
    while tree_width(count, height) > 1:
        height += 1
    used = dict(bits=0, hashes=0)
    matches = []

    def walk(level, pos):
        """The hash of a node, and the branch of the match below it or None."""
        if used['bits'] >= len(bits):
            raise ProofError('the walk needs more flag bits')
        parent = bits[used['bits']]
        used['bits'] += 1
        if level == 0 or not parent:
            if used['hashes'] >= len(hashes):
                raise ProofError('the walk needs more hashes')
            node = hashes[used['hashes']]
            used['hashes'] += 1
            if level == 0 and parent:
                matches.append((node, pos))
                return node, []
            return node, None
        left, left_branch = walk(level - 1, 2 * pos)
        if 2 * pos + 1 < tree_width(count, level - 1):
            right, right_branch = walk(level - 1, 2 * pos + 1)
            if right == left:
                raise ProofError('two equal children')
        else:
            right, right_branch = left, None
        if left_branch is not None and right_branch is not None:
            raise ProofError('more than one match')
        if left_branch is not None:
            branch = left_branch + [right]
        elif right_branch is not None:
            branch = right_branch + [left]
        else:
            branch = None
        return sha256d(left + right), branch

    root, branch = walk(height, 0)
    if (used['bits'] + 7) // 8 != (len(bits) + 7) // 8 or used['hashes'] != len(hashes):
        raise ProofError('unused flag bits or hashes')
    if len(matches) != 1 or branch is None:
        raise ProofError('the proof must match exactly one transaction')
    txid, position = matches[0]
    return dict(header=header, count=count, root=root, txid=txid, position=position, branch=branch)


def fold(leaf, branch, index):
    """Core's `ComputeMerkleRootFromBranch` (src/consensus/merkle.cpp, lines 145 to 156)."""
    for sibling in branch:
        leaf = sha256d(sibling + leaf) if index & 1 else sha256d(leaf + sibling)
        index >>= 1
    return leaf


def read_block(height):
    """The raw block of a height from the `dogelib-blocks/1` file."""
    data, pos = BLOCKS.read_bytes(), 0
    while pos < len(data):
        record, length = int.from_bytes(data[pos:pos + 4], 'little'), int.from_bytes(data[pos + 4:pos + 8], 'little')
        if record == height:
            return data[pos + 8:pos + 8 + length]
        pos += 8 + length
    raise ProofError(f'no block at height {height}')


def full_tree_branch(txids, position):
    """The branch of a position from every level of the tree."""
    branch, level = [], list(txids)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        branch.append(level[position ^ 1])
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        position >>= 1
    return branch


def branch_fixture(proof_record):
    if proof_record.get('block_hash') != BLOCK_HASH or proof_record.get('txid') != TXID:
        raise ProofError('proof.json names another block or transaction')
    found = extract_branch(bytes.fromhex(proof_record['proof_hex']))
    block = Reader(read_block(BLOCK_HEIGHT))
    header = block.full_header()
    transactions = [block.transaction() for _ in range(block.compact_size())]
    if block.pos != len(block.data):
        raise ProofError('bytes after the last transaction of the block')
    txids = [sha256d(tx) for tx in transactions]
    position = found['position']
    checks = [
        ('the header of the proof is the header of the block', found['header'] == header),
        ('the header has the block hash', display(sha256d(header[:80])) == BLOCK_HASH),
        ('the count is the number of transactions', found['count'] == len(transactions)),
        ('the matched ID is the transaction ID', display(found['txid']) == TXID),
        ('the block has the transaction at the position', position < len(txids) and txids[position] == found['txid']),
        ('the branch is the branch of the full tree', found['branch'] == full_tree_branch(txids, position)),
        ('the root of the walk is the Merkle root of the header', found['root'] == header[36:68]),
        ('the fold gives the Merkle root of the header', fold(found['txid'], found['branch'], position) == header[36:68]),
        ('the transaction is not 64 bytes', len(transactions[position]) != 64),
    ]
    for label, ok in checks:
        if not ok:
            raise ProofError(f'check failed: {label}')
    return dict(
        format='dogelib-txoutproof-branch/1',
        network='mainnet',
        block_height=BLOCK_HEIGHT,
        block_hash=BLOCK_HASH,
        merkle_root=display(header[36:68]),
        transaction_count=found['count'],
        txid=TXID,
        index=position,
        branch=[display(sibling) for sibling in found['branch']],
        transaction_hex=transactions[position].hex(),
    )


def target_of(bits):
    """The target of a compact value, or None when it is negative, too large or zero."""
    size, word = bits >> 24, bits & 0x007fffff
    if word != 0 and bits & 0x00800000:
        return None
    if word != 0 and (size > 34 or (word > 0xff and size > 33) or (word > 0xffff and size > 32)):
        return None
    target = word >> (8 * (3 - size)) if size <= 3 else word << (8 * (size - 3))
    return target if target != 0 else None


def read_headers():
    headers = {}
    for line in HEADERS.read_text().splitlines():
        height, data = line.split(' ')
        headers[int(height)] = bytes.fromhex(data)
    return headers


def path_fixture(headers):
    for height in range(ANCHOR_HEIGHT + 1, LAST_HEIGHT + 1):
        if headers[height][4:36] != sha256d(headers[height - 1][:80]):
            raise ProofError(f'height {height}: predecessor link')
    if display(sha256d(headers[BLOCK_HEIGHT][:80])) != BLOCK_HASH:
        raise ProofError('the path does not hold the header of the block')
    pinned = dict(line.split(' ') for line in RANGE_HASHES.read_text().splitlines())
    if pinned.get(str(ANCHOR_HEIGHT)) != display(sha256d(headers[ANCHOR_HEIGHT][:80])):
        raise ProofError('the anchor does not have the hash of the range fixture')
    path, work = [], 0
    for height in range(TIP_HEIGHT + 1, LAST_HEIGHT + 1):
        target = target_of(int.from_bytes(headers[height][72:76], 'little'))
        if target is None:
            raise ProofError(f'height {height}: invalid target')
        work += 2 ** 256 // (target + 1)
        path.append(dict(height=height, hash=display(sha256d(headers[height][:80])), work=str(work)))
    return dict(
        format='dogelib-header-path/1',
        network='mainnet',
        source='tests/block/mainnet-bip66-full-headers/headers.txt',
        anchor_source='tests/block/mainnet-blocks/ranges/D/hashes.txt',
        anchor_height=ANCHOR_HEIGHT,
        anchor_hash=display(sha256d(headers[ANCHOR_HEIGHT][:80])),
        tip_height=TIP_HEIGHT,
        tip_hash=display(sha256d(headers[TIP_HEIGHT][:80])),
        block_position=BLOCK_HEIGHT - TIP_HEIGHT - 1,
        path=path,
    )


def lean_strings(name, doc, values):
    lines = [f'/-- {doc} -/', f'def {name} : List String := [']
    lines += [f'  "{value}"' + (',' if i + 1 < len(values) else '') for i, value in enumerate(values)]
    return '\n'.join(lines + [']'])


def lean_module(branch, path, headers):
    supplied = [headers[h].hex() for h in range(ANCHOR_HEIGHT, TIP_HEIGHT + 1)]
    full = [headers[h].hex() for h in range(TIP_HEIGHT + 1, LAST_HEIGHT + 1)]
    parts = [
        'module',
        '',
        '/-!',
        '# The data of the light-client example',
        '',
        '`scripts/txoutproof_branch.py` writes this module from committed fixtures. Do not edit it.',
        '`python3 -I scripts/txoutproof_branch.py --check` fails when the module is not the output of the script.',
        '',
        'The values come from `tests/block/mainnet-txoutproof/branch.json` and `path.json`, and from the full headers D81.',
        'The script computes each hash, the branch and each work sum with `hashlib` and Python integers, without DogeLib code.',
        'Every string holds lowercase hexadecimal digits. A hash is in display order, and other bytes are in wire order.',
        '-/',
        '',
        '@[expose] public section',
        '',
        'namespace LightClient.Data',
        '',
        '/-- The height of the anchor, the first supplied entry. -/',
        f'def anchorHeight : Nat := {path["anchor_height"]}',
        '',
        '/-- The display hash of the anchor. It is the trusted fact of the example. -/',
        f'def anchorHash : String := "{path["anchor_hash"]}"',
        '',
        lean_strings('suppliedHeaders', 'The full headers of the supplied entries, from the anchor up to the tip. The example reads only their first 80 bytes.', supplied),
        '',
        lean_strings('pathHeaders', 'The full headers of the path, each with its AuxPoW payload, from the header above the tip.', full),
        '',
        lean_strings('pathHashes', 'The display hash of each header of the path.', [entry['hash'] for entry in path['path']]),
        '',
        '/-- The work of each header of the path: the sum of the block proofs from the first header of the path to it. -/',
        'def pathWork : List Nat := [',
        ',\n'.join(f'  {entry["work"]}' for entry in path['path']),
        ']',
        '',
        '/-- The position in the path of the header of the block that holds the transaction. -/',
        f'def blockPosition : Nat := {path["block_position"]}',
        '',
        '/-- The bytes of the transaction, in the base format. -/',
        f'def transaction : String := "{branch["transaction_hex"]}"',
        '',
        '/-- The display hash of the transaction. -/',
        f'def txid : String := "{branch["txid"]}"',
        '',
        lean_strings('branch', 'The Merkle branch of the transaction, from the leaf up, each hash in display order.', branch['branch']),
        '',
        '/-- The index of the branch: the position of the transaction in its block. -/',
        f'def branchIndex : Nat := {branch["index"]}',
        '',
        'end LightClient.Data',
        '',
    ]
    return '\n'.join(parts)


def json_text(value):
    return json.dumps(value, indent=2) + '\n'


def outputs():
    proof_record = json.loads((FIXTURE / 'proof.json').read_text())
    headers = read_headers()
    branch = branch_fixture(proof_record)
    path = path_fixture(headers)
    return {
        FIXTURE / 'branch.json': json_text(branch),
        FIXTURE / 'path.json': json_text(path),
        DATA_MODULE: lean_module(branch, path, headers),
    }


def fetch():
    sys.path.insert(0, str(ROOT / 'scripts'))
    import os
    import fetch_blocks
    password = fetch_blocks.read_password(os.environ, fetch_blocks.PASSWORD_FILE.expanduser())
    rpc = fetch_blocks.Rpc(fetch_blocks.DEFAULT_URL, fetch_blocks.DEFAULT_USER, password,
                           fetch_blocks.http_transport(30))
    info = rpc.call('getnetworkinfo')
    proof_hex = rpc.call('gettxoutproof', [TXID], BLOCK_HASH)
    record = dict(
        format='dogelib-txoutproof/1',
        network='mainnet',
        node_version=f'{info["subversion"]} ({info["version"]})',
        fetch_date=datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        command=f'gettxoutproof ["{TXID}"] "{BLOCK_HASH}"',
        block_height=BLOCK_HEIGHT,
        block_hash=BLOCK_HASH,
        txid=TXID,
        proof_hex=proof_hex,
    )
    extract_branch(bytes.fromhex(proof_hex))
    FIXTURE.mkdir(parents=True, exist_ok=True)
    (FIXTURE / 'proof.json').write_text(json_text(record))
    print(f'wrote {(FIXTURE / "proof.json").relative_to(ROOT)}: {len(proof_hex) // 2} bytes from {record["node_version"]}')
    return 0


def main(argv):
    if argv == ['fetch']:
        return fetch()
    if argv not in ([], ['--check']):
        print('usage: txoutproof_branch.py [--check | fetch]', file=sys.stderr)
        return 2
    try:
        files = outputs()
    except (ProofError, KeyError, ValueError, OSError) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        return 1
    if argv == ['--check']:
        stale = [path for path, text in files.items() if not path.exists() or path.read_text() != text]
        for path in stale:
            print(f'FAIL: {path.relative_to(ROOT)} is not the output of this script', file=sys.stderr)
        if not stale:
            print('light-client example: the proof gives the branch of the full tree, and 3 derived files are current')
        return 1 if stale else 0
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        print(f'wrote {path.relative_to(ROOT)}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
