"""Made blocks whose header has an AuxPoW with a coinbase branch of a chosen length.

The blocks are the two witness blocks of design record 0018, section 9.3, and blocks of the same
form. `DogeLib/Proposals/AuxPowCoinbaseBranchBound/Proofs/SoftFork.lean` describes them, and this
module builds their bytes from that description and from Core's serialization, without DogeLib
code. No block here is a block of mainnet, and no parent header has a proof of work.

The layout of the AuxPoW follows `CAuxPow` and `CMerkleTx` (src/auxpow.h at the pin, lines 81 to
84 and 157 to 160): the transaction, `hashBlock`, the coinbase branch, `nIndex`, the chain branch,
`nChainIndex` and the 80 bytes of the parent header.

The parent coinbase has the form that `CAuxPow::check` requires (src/auxpow.cpp, lines 80 to 161).
Its one input script holds the merged-mining marker, the hash of the block in display order, the
size 1 and the nonce 0. The chain branch is empty, so the chain root is the hash of the block, and
the expected chain index is 0. The Merkle root of the parent header is the fold of the transaction
ID of the parent coinbase along the coinbase branch at index 0 (`CheckMerkleBranch`, lines 189 to
206): each step is the double SHA-256 of the running hash and then the branch hash.
"""

import hashlib

HEIGHT = 371337                 # the first height where a mainnet header can carry an AuxPoW
BITS = 0x1e0ffff0
TIME = 1410464000               # the time of each of the ten ancestors of the predecessor
VERSION = 0x00620102            # the AuxPoW flag, the chain ID 0x62 and the base version 2
MARKER = bytes.fromhex("fabe6d6d")
NULL_PREVOUT = bytes(32) + b"\xff" * 4
MAX_COINBASE_BRANCH = 30        # the bound of the rule


def le(n: int, size: int) -> bytes:
    return n.to_bytes(size, "little")


def compact_size(n: int) -> bytes:
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b"\xfd" + le(n, 2)
    return b"\xfe" + le(n, 4)


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def transaction(script_sig: bytes) -> bytes:
    """A coinbase in the base format: version 1, one input with the script, one output of 0 with an empty script."""
    return (le(1, 4) + b"\x01" + NULL_PREVOUT + compact_size(len(script_sig)) + script_sig + le(0xffffffff, 4) +
            b"\x01" + le(0, 8) + b"\x00" + le(0, 4))


def pure_header(version: int, prev: bytes, root: bytes, time: int, bits: int, nonce: int) -> bytes:
    return le(version, 4) + prev + root + le(time, 4) + le(bits, 4) + le(nonce, 4)


PERIOD = 10080                  # the version-bits period of mainnet (`nMinerConfirmationWindow`)


def chain() -> list[dict]:
    """The made view, newest first.

    The predecessor at 371,336 is 60 seconds after its parent, and every entry below it has one time.
    The witness context of the Lean module has the first eleven entries. A `block.validate` request
    needs the view down to the last period boundary of the version bits and its ten predecessors
    (docs/oracle.md), so the view continues to height 362,869 with the same time and target value."""
    low = (HEIGHT - 1) - (HEIGHT % PERIOD) - 10
    return ([{"height": HEIGHT - 1, "time": TIME + 60, "bits": BITS}] +
            [{"height": height, "time": TIME, "bits": BITS} for height in range(HEIGHT - 2, low - 1, -1)])


def branch_hashes(length: int) -> list[bytes]:
    """Hash `i` has `i` modulo 256 as its first byte and 31 zero bytes."""
    return [bytes([i % 256]) + bytes(31) for i in range(length)]


def fold(leaf: bytes, branch: list[bytes]) -> bytes:
    """The fold of `CheckMerkleBranch` at index 0."""
    for sibling in branch:
        leaf = sha256d(leaf + sibling)
    return leaf


COINBASE = transaction(b"\x51\x51")


def block_header(prev: bytes = bytes(32)) -> bytes:
    """The 80 bytes of a made block: its Merkle root is the transaction ID of its one coinbase."""
    return pure_header(VERSION, prev, sha256d(COINBASE), TIME + 61, BITS, 0)


def auxpow(block_hash: bytes, branch: list[bytes], parent_nonce: int = 0, chain_branch: list[bytes] = ()) -> bytes:
    """An AuxPoW for the block hash, with the coinbase branch `branch`.

    Without `chain_branch` the chain branch is empty, and the AuxPoW has the form that
    `CAuxPow::check` requires. With a `chain_branch` the AuxPoW has the layout alone: the parent
    coinbase still holds the block hash as the chain root and the size 1, so the check rejects it.
    Such an AuxPoW serves a reader of the two lengths."""
    parent_coinbase = transaction(MARKER + block_hash[::-1] + le(1, 4) + le(0, 4))
    parent = pure_header(1, bytes(32), fold(sha256d(parent_coinbase), branch), TIME, BITS, parent_nonce)
    return (parent_coinbase + bytes(32) + compact_size(len(branch)) + b"".join(branch) + le(0, 4) +
            compact_size(len(chain_branch)) + b"".join(chain_branch) + le(0, 4) + parent)


def made_block(length: int, prev: bytes = bytes(32), parent_nonce: int = 0) -> bytes:
    """A block with one coinbase, whose header has an AuxPoW with a coinbase branch of `length` hashes.

    With the default arguments it is the witness block `branchBlock length` of the Lean module."""
    header = block_header(prev)
    return header + auxpow(sha256d(header), branch_hashes(length), parent_nonce) + b"\x01" + COINBASE


def request(blocks: list[bytes], check_pow: bool = False) -> dict:
    """A `block.validate` request for blocks at height 371,337 on the made view, from the empty coin set."""
    return {"op": "block.validate", "mode": "base", "check_pow": check_pow, "check_merkle_root": True,
            "adjusted_time": TIME + 61, "chain": chain(), "bip34_ancestor_hex": None, "coins": [],
            "blocks_hex": [b.hex() for b in blocks]}


def anchor_headers() -> list[bytes]:
    """Eleven made headers at heights 371,326 to 371,336, oldest first, each on the one below it.

    They have the times and the target value of the first eleven entries of `chain`: ten headers
    with the time `TIME`, and the header at 371,336 with the time `TIME + 60`. The first one has a
    zero `hashPrevBlock`. Each has the version of a made block, a zero Merkle root and the nonce 0.
    No header has a proof of work or an AuxPoW. They serve as supplied entries of a header index,
    which no check judges, so that a made block can name the hash of the last one as its predecessor."""
    headers, prev = [], bytes(32)
    for offset in range(11):
        header = pure_header(VERSION, prev, bytes(32), TIME + (60 if offset == 10 else 0), BITS, 0)
        headers.append(header)
        prev = sha256d(header)
    return headers
