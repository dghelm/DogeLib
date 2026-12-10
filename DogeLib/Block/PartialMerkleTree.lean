module

public import DogeLib.Block.AuxPow
public import DogeLib.Block.Merkle
public import DogeLib.Transaction.Check

/-!
# The partial Merkle tree

A *partial Merkle tree* is the evidence that Core gives a light client for some transactions of a block (design record 0015, sections 3.2 and 5.6).
It holds a transaction count, a list of hashes and a list of flag bits.
The source is `CPartialMerkleTree` and `CMerkleBlock` at the Dogecoin pin in SOURCES.md: `src/merkleblock.h` (D121) and `src/merkleblock.cpp` (D120).
The RPC `gettxoutproof` writes a `CMerkleBlock`, and `verifytxoutproof` reads one (D122).

The module specifies four parts:

- The reader and the writer of the tree, and of `CMerkleBlock` (D121, lines 87 to 105 and 150 to 154).
- `treeWidth` and `treeHeight`: `CalcTreeWidth` and the height loop (D121, lines 66 to 68, and D120, lines 140 to 142).
- `PartialMerkleTree.build`: the constructor from a list of transaction IDs and a match mask (D120, lines 61 to 94 and 134 to 146).
- `PartialMerkleTree.extractMatches`: `ExtractMatches` (D120, lines 96 to 132 and 150 to 181).

## The walk

Both the builder and the extractor walk the tree from the root, depth first, left child before right child.
Each visited node has one flag bit: whether it is a matched leaf or an ancestor of one.
A leaf, and a node whose bit is clear, has its hash in the list, and the walk does not go below it.
A node at height `h` and position `pos` has the children `2 * pos` and `2 * pos + 1` at height `h - 1`.
The right child exists only when `2 * pos + 1` is below the width of that level.
Without it, the node hashes its left child with itself.

## The domain of the builder

`build` returns an adapter error for an input outside the domain of the model.
An adapter error is a result of this model, not a failure of Core's extractor.

- `noLeaves`: the list is empty. Core's walk then reads `vTxid[0]` of an empty vector (D120, lines 62 to 64).
- `tooManyLeaves`: the list has more than 2^30 entries.
  The bound is a conservative limit of the model, not the limit of Core's defined behaviour.
  `CalcTreeWidth` computes `(nTransactions + (1 << height) - 1) >> height` in 32-bit unsigned arithmetic, and `1 << height` is a shift of an `int` (D121, line 67).
  With at most 2^30 leaves, the height loop reads heights up to 30. No sum reaches 2^32 and no shift reaches the sign bit.
  So every language version that Core's build allows gives the mathematical width there.
  From 2^30 + 1 to 2^31 leaves the loop reads `1 << 31`. The first wording of C++11 leaves that shift undefined, and the corrected rule of C++14 and later defines it.
  Above 2^31 leaves the sum wraps modulo 2^32, and Core's width is not the mathematical width.
  Section 16.1 of the record gives the cases.
  No valid block reaches the bound: the extractor rejects a count above 16,666.
- `shortMask`: the mask has fewer entries than the list. Core reads one entry for each leaf (D120, lines 81 and 82).

A mask with more entries than the list is in the domain, and the walk reads only one entry for each leaf.

Core's builder can make a tree that Core's extractor rejects.
The builder does not compare the two children of a node, and the extractor does (D120, lines 119 to 125).
Core's test `pmt_malleability` builds such a tree.

## Where the extractor differs from Core's code

- Core returns the null hash for every failure. `extractMatches` returns an `ExtractError`: the first failure in Core's order of execution.
  Core's walk continues after it sets `fBad`. The model stops at that point, and the verdict is the same.
- Core's caller cannot tell a root that is the null hash from a failure. In the model such a root is a success.
- Core clears `vMatch`, and it appends to the caller's `vnIndex` without a clear (D120, line 151).
  The model returns the matches and the positions of this call only.
- Core holds the two counters `nBitsUsed` and `nHashUsed`. The walk of the model takes the rest of each list and returns the rest that it did not read.
- `fBad` is not a field of `PartialMerkleTree`. It is state of one call, and the error of the result carries it.

Source review connects these definitions to Core, without an all-input equivalence theorem to C++.
No theorem of this module says that a matched transaction is in a block.

The source is MIT-licensed, with its licence in `LICENSES/dogecoin-core-MIT.txt`.
Original notice from `src/merkleblock.cpp`:

Copyright (c) 2009-2010 Satoshi Nakamoto
Copyright (c) 2009-2016 The Bitcoin Core developers
Distributed under the MIT software license, see the accompanying
file COPYING or http://www.opensource.org/licenses/mit-license.php.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Serialization DogeLib.Transaction
open CompactSize (ReadError)

/--
The serialized fields of Core's `CPartialMerkleTree` (D121, lines 54 to 60).

Core holds each list in a vector, whose size is a `size_t`.
So Core has no tree with 2^64 or more hashes or flag bits, and the writer of this model follows Core's only below that size.
-/
structure PartialMerkleTree where
  /-- `nTransactions`: the number of transactions of the block, as the sender states it. -/
  count : UInt32
  /-- `vHash`: transaction IDs and hashes of inner nodes, in the order of the walk. -/
  hashes : List Hash256
  /-- `vBits`: one flag bit for each node of the walk, in the order of the walk. -/
  bits : List Bool
  deriving DecidableEq

/-! ## Flag bits and flag bytes -/

/-- The eight bits of a byte, lowest bit first (D121, line 97). -/
def bitsOfByte (b : UInt8) : List Bool :=
  (List.range 8).map fun i => b.toNat.testBit i

/-- The bits of a list of bytes: eight for each byte, lowest bit first, as Core's reader fills `vBits` (D121, lines 95 to 97). -/
def bitsOfBytes (bytes : List UInt8) : List Bool :=
  bytes.flatMap bitsOfByte

/-- The byte of the first eight bits of a list, lowest bit first. A missing bit counts as clear. -/
def byteOfBits (bits : List Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc i => if bits.getD i false then acc + 2 ^ i else acc) 0)

/--
The flag bytes of a list of bits, as Core's writer packs them (D121, lines 100 to 102).
The list has `(bits.length + 7) / 8` bytes, and the unused bits of the last byte are clear.
-/
def bytesOfBits (bits : List Bool) : List UInt8 :=
  (List.range ((bits.length + 7) / 8)).map fun k => byteOfBits (bits.drop (8 * k))

/-! ## The codec -/

/--
Core's read of a `CPartialMerkleTree` (D121, lines 87 to 98).

It reads the 32-bit count, then the vector of hashes, then a vector of bytes.
Each vector starts with a canonical CompactSize count of at most `MAX_SIZE`.
The tree gets eight flag bits for each byte.
The result is the first error in this order, or the tree and the remainder.
The reader accepts a count of 0 and any combination of the three fields, as Core's reader does.
-/
def PartialMerkleTree.read (bs : List UInt8) : Except ReadError (PartialMerkleTree × List UInt8) :=
  match readFixed (α := UInt32) bs with
  | .error e => .error e
  | .ok (count, rest) =>
    match readHashes rest with
    | .error e => .error e
    | .ok (hashes, rest') =>
      match CountedList.decodeBoundedBytes rest' with
      | .error e => .error e
      | .ok (bytes, rest'') => .ok (⟨count, hashes.val, bitsOfBytes bytes.val⟩, rest'')

/--
Core's write of a `CPartialMerkleTree` (D121, lines 87 to 91 and 99 to 104).

It writes the count, the hashes after their CompactSize count, and the flag bytes of `bytesOfBits` after theirs.
Core's writer has no size limit, so a tree with more than `MAX_SIZE` hashes has an encoding that the reader rejects.
The encoding follows Core's for a tree with fewer than 2^64 hashes and flag bytes.
-/
def PartialMerkleTree.encode (t : PartialMerkleTree) : List UInt8 :=
  Codec.encode t.count ++
    (CompactSize.encode (UInt64.ofNat t.hashes.length) ++ CountedList.encodeElems t.hashes) ++
    (CompactSize.encode (UInt64.ofNat (bytesOfBits t.bits).length) ++ bytesOfBits t.bits)

/-- The reasons that `PartialMerkleTree.decodeComplete` rejects an input. -/
inductive CompleteTreeReadError where
  /-- `PartialMerkleTree.read` rejects the input with this error. -/
  | read (e : ReadError)
  /-- The input has this many bytes after the tree. -/
  | trailingBytes (count : Nat)
  deriving DecidableEq, Repr

/-- A tree that is the whole input: `PartialMerkleTree.read`, then a check that no bytes remain. -/
def PartialMerkleTree.decodeComplete (bs : List UInt8) : Except CompleteTreeReadError PartialMerkleTree :=
  match PartialMerkleTree.read bs with
  | .error e => .error (.read e)
  | .ok (t, []) => .ok t
  | .ok (_, rest) => .error (.trailingBytes rest.length)

/-! ## Width and height -/

/--
Core's `CalcTreeWidth` (D121, lines 66 to 68): the number of nodes at a height of the tree of `count` leaves.

The value is `⌈count / 2 ^ height⌉`, in natural-number arithmetic.
Core computes the sum in 32 bits. The two agree where the sum is below 2^32 and the height is at most 30.
`build` and `extractMatches` call it only there.
-/
def treeWidth (count height : Nat) : Nat :=
  (count + 2 ^ height - 1) >>> height

/-- Core's height loop from `height`, with at most `fuel` steps: `while (CalcTreeWidth(nHeight) > 1) nHeight++`. -/
def treeHeightFrom (count : Nat) : Nat → Nat → Nat
  | 0, height => height
  | fuel + 1, height => if treeWidth count height > 1 then treeHeightFrom count fuel (height + 1) else height

/--
The height of the tree of `count` leaves (D120, lines 140 to 142 and 165 to 167): the least height whose width is at most 1.
A count of 0 or 1 gives the height 0.
The loop has `count` steps of fuel, which is more than it needs, because a step from `height` needs `count > 2 ^ height`.
-/
def treeHeight (count : Nat) : Nat :=
  treeHeightFrom count count 0

/-! ## The builder -/

/--
Core's `CalcHash` (D120, lines 61 to 76): the hash of the node at `height` and `pos` of the tree of `txids`.

At height 0 it is the transaction ID at `pos`.
Above, it is `merklePair` of the two children, and a node without a right child pairs its left child with itself.
A position outside the list gives the null hash. `build` reads no such position.
-/
def calcHash (txids : List Hash256) : Nat → Nat → Hash256
  | 0, pos => txids.getD pos Hash256.zero
  | height + 1, pos =>
    let left := calcHash txids height (2 * pos)
    let right := if 2 * pos + 1 < treeWidth txids.length height then calcHash txids height (2 * pos + 1) else left
    merklePair left right

/--
The flag bit of a node (D120, lines 80 to 82): whether the mask selects a leaf below the node at `height` and `pos`.
The leaves below the node are the positions from `pos * 2 ^ height` up to `(pos + 1) * 2 ^ height`, and below `count`.
An entry that the mask lacks counts as clear. `build` reads no such entry.
-/
def parentOfMatch (count : Nat) (mask : List Bool) (height pos : Nat) : Bool :=
  (List.range (min ((pos + 1) * 2 ^ height) count - pos * 2 ^ height)).any fun k =>
    mask.getD (pos * 2 ^ height + k) false

/--
Core's `TraverseAndBuild` (D120, lines 78 to 94), as the flag bits and the hashes that the walk of one node adds.

The walk adds the flag bit of the node.
At height 0, or with a clear bit, it adds the hash of the node and stops.
Otherwise it walks the left child, and then the right child if the node has one.
The node has no test of equal children.
-/
def buildWalk (txids : List Hash256) (mask : List Bool) : Nat → Nat → List Bool × List Hash256
  | 0, pos => ([parentOfMatch txids.length mask 0 pos], [calcHash txids 0 pos])
  | height + 1, pos =>
    if parentOfMatch txids.length mask (height + 1) pos then
      let left := buildWalk txids mask height (2 * pos)
      if 2 * pos + 1 < treeWidth txids.length height then
        let right := buildWalk txids mask height (2 * pos + 1)
        (true :: (left.1 ++ right.1), left.2 ++ right.2)
      else (true :: left.1, left.2)
    else ([false], [calcHash txids (height + 1) pos])

/-- The greatest number of leaves of `PartialMerkleTree.build`: 2^30. -/
def maxBuildLeaves : Nat := 2 ^ 30

/-- An input outside the domain of `PartialMerkleTree.build`. An adapter error is not a result of Core. -/
inductive BuildError where
  /-- The list of transaction IDs is empty. -/
  | noLeaves
  /-- The list has more than `maxBuildLeaves` entries. -/
  | tooManyLeaves
  /-- The mask has fewer entries than the list. -/
  | shortMask
  deriving DecidableEq, Repr

/--
Core's constructor `CPartialMerkleTree(vTxid, vMatch)` (D120, lines 134 to 146).

The tree has the number of IDs as its count.
Its bits and hashes are those of `buildWalk` from the root, at `treeHeight` of the count and position 0.
An input outside the domain gives a `BuildError`, in the order `noLeaves`, `tooManyLeaves`, `shortMask`.
-/
def PartialMerkleTree.build (txids : List Hash256) (mask : List Bool) : Except BuildError PartialMerkleTree :=
  if txids.isEmpty then .error .noLeaves
  else if maxBuildLeaves < txids.length then .error .tooManyLeaves
  else if mask.length < txids.length then .error .shortMask
  else
    let walk := buildWalk txids mask (treeHeight txids.length) 0
    .ok ⟨UInt32.ofNat txids.length, walk.2, walk.1⟩

/-! ## The extractor -/

/-- The reasons that `PartialMerkleTree.extractMatches` fails. Core returns the null hash for each of them. -/
inductive ExtractError where
  /-- The count is 0 (D120, lines 153 and 154). -/
  | noTransactions
  /-- The count is above `MAX_BLOCK_BASE_SIZE / 60`, which is 16,666 (lines 156 and 157). -/
  | tooManyTransactions
  /-- The tree holds more hashes than the count (lines 159 and 160). -/
  | tooManyHashes
  /-- The tree holds fewer flag bits than hashes (lines 162 and 163). -/
  | tooFewBits
  /-- The walk needs a flag bit, and none is left (lines 97 to 101). -/
  | bitsExhausted
  /-- The walk needs a hash, and none is left (lines 105 to 109). -/
  | hashesExhausted
  /-- A node with a right child has two equal children (lines 119 to 125). -/
  | equalChildren
  /-- The flag bits that the walk read do not fill the bytes that the tree holds (lines 175 and 176). -/
  | unusedBits
  /-- The walk did not read every hash (lines 178 and 179). -/
  | unusedHashes
  deriving DecidableEq, Repr

/-- The result of a successful `PartialMerkleTree.extractMatches`. -/
structure Extracted where
  /-- The hash of the root of the walk, which Core returns. -/
  root : Hash256
  /-- Each matched transaction ID with its position, in the order of the walk: Core's `vMatch` with `vnIndex`. -/
  matched : List (Hash256 × UInt32)
  deriving DecidableEq

/--
Core's `TraverseAndExtract` (D120, lines 96 to 132) for the node at `height` and `pos` of a tree of `count` leaves.

The walk reads one flag bit.
At height 0, or with a clear bit, it reads one hash, which is the hash of the node.
A leaf with a set bit is a match, with its position.
Otherwise the walk reads the left child, and then the right child if the node has one.
A right child that equals the left child is the failure `equalChildren`.
The hash of the node is `merklePair` of the two children, or of the left child with itself.

The result holds the hash, the matches below the node, and the bits and the hashes that the walk did not read.
-/
def extractWalk (count : Nat) :
    Nat → Nat → List Bool → List Hash256 →
      Except ExtractError (Hash256 × List (Hash256 × UInt32) × List Bool × List Hash256)
  | height, pos, bits, hashes =>
    match bits with
    | [] => .error .bitsExhausted
    | parent :: bits =>
      match height with
      | 0 =>
        match hashes with
        | [] => .error .hashesExhausted
        | hash :: hashes => .ok (hash, if parent then [(hash, UInt32.ofNat pos)] else [], bits, hashes)
      | height + 1 =>
        if parent then
          match extractWalk count height (2 * pos) bits hashes with
          | .error e => .error e
          | .ok (left, leftMatched, bits, hashes) =>
            if 2 * pos + 1 < treeWidth count height then
              match extractWalk count height (2 * pos + 1) bits hashes with
              | .error e => .error e
              | .ok (right, rightMatched, bits, hashes) =>
                if right = left then .error .equalChildren
                else .ok (merklePair left right, leftMatched ++ rightMatched, bits, hashes)
            else .ok (merklePair left left, leftMatched, bits, hashes)
        else
          match hashes with
          | [] => .error .hashesExhausted
          | hash :: hashes => .ok (hash, [], bits, hashes)

/--
Core's `ExtractMatches` (D120, lines 150 to 181).

The tests run in Core's order:

1. The count is not 0, and it is at most `maxBlockBaseSize / 60`.
2. The tree holds at most as many hashes as the count, and at least as many flag bits as hashes.
3. The walk from the root, at `treeHeight` of the count, has no failure.
4. Let `used` be the number of flag bits that the walk read. `(used + 7) / 8` equals `(bits.length + 7) / 8`.
   So the walk read a bit of the last flag byte, and the bits after it are padding of any value.
5. The walk read every hash.

The result is the first failure, or the root and the matches.
-/
def PartialMerkleTree.extractMatches (t : PartialMerkleTree) : Except ExtractError Extracted :=
  let count := t.count.toNat
  if count = 0 then .error .noTransactions
  else if maxBlockBaseSize / 60 < count then .error .tooManyTransactions
  else if count < t.hashes.length then .error .tooManyHashes
  else if t.bits.length < t.hashes.length then .error .tooFewBits
  else
    match extractWalk count (treeHeight count) 0 t.bits t.hashes with
    | .error e => .error e
    | .ok (root, matched, restBits, restHashes) =>
      if (t.bits.length - restBits.length + 7) / 8 ≠ (t.bits.length + 7) / 8 then .error .unusedBits
      else if restHashes ≠ [] then .error .unusedHashes
      else .ok ⟨root, matched⟩

/-! ## `CMerkleBlock` -/

/--
The serialized fields of Core's `CMerkleBlock` (D121, lines 129 and 130): a full header and a partial Merkle tree.
`vMatchedTxn` is not serialized, and the model omits it.
-/
structure MerkleBlock where
  /-- `header`: the full header, with its AuxPoW payload when the version has the flag. -/
  header : BlockHeader
  /-- `txn`: the partial Merkle tree. -/
  tree : PartialMerkleTree
  deriving DecidableEq

/--
Core's read of a `CMerkleBlock` (D121, lines 150 to 154): the full header with `BlockHeader.read mode`, then the tree.
The RPCs `gettxoutproof` and `verifytxoutproof` use a stream without witnesses, which is the base mode (D122, lines 313 and 333).
An error of the tree is wrapped in `WitnessReadError.read`.
-/
def MerkleBlock.read (mode : TxReadMode) (bs : List UInt8) :
    Except WitnessReadError (MerkleBlock × List UInt8) :=
  match BlockHeader.read mode bs with
  | .error e => .error e
  | .ok (header, rest) =>
    match PartialMerkleTree.read rest with
    | .error e => .error (.read e)
    | .ok (tree, rest') => .ok (⟨header, tree⟩, rest')

/-- Core's write of a `CMerkleBlock`: the full header with `BlockHeader.encode mode`, then the tree. -/
def MerkleBlock.encode (mode : TxReadMode) (b : MerkleBlock) : List UInt8 :=
  BlockHeader.encode mode b.header ++ b.tree.encode

/-- A `CMerkleBlock` that is the whole input: `MerkleBlock.read mode`, then a check that no bytes remain. -/
def MerkleBlock.decodeComplete (mode : TxReadMode) (bs : List UInt8) :
    Except CompleteHeaderReadError MerkleBlock :=
  match MerkleBlock.read mode bs with
  | .error e => .error (.read e)
  | .ok (b, []) => .ok b
  | .ok (_, rest) => .error (.trailingBytes rest.length)

end DogeLib.Block
