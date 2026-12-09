module

public import DogeLib.Block.Merkle

/-!
# Merkle branches

A Merkle branch holds the hashes that lead from one leaf to the Merkle root: one neighbour for each level.
`merkleBranch` builds the branch of a position, and `merkleRootFromBranch` folds a leaf along a branch.
The source is `src/consensus/merkle.cpp` at the Dogecoin pin in SOURCES.md (D42, lines 139 to 156).

Core builds a branch during its one pass over the leaves (`MerkleComputation`, D42, lines 46 to 131).
`merkleBranch` takes the neighbour from each level of `merkleLevel`, as `merkleRoot` takes the root.
Source review connects these definitions to Core, without an all-input equivalence theorem to C++.

The Core compatibility domain has at most 2^31 leaves, as for `computeMerkleRoot`.
The Lean definitions are total on all finite lists.

The fold never rejects.
It reads one bit of the index for each branch hash, and it ignores the higher bits.
A result that equals a Merkle root shows an equality of computed hashes.
It does not show which transaction list has that root (design record 0015, section 5).

The source is MIT-licensed, with its licence in `LICENSES/dogecoin-core-MIT.txt`.
Original notice from `src/consensus/merkle.cpp`:

Copyright (c) 2015-2016 The Bitcoin Core developers
Distributed under the MIT software license, see the accompanying
file COPYING or http://www.opensource.org/licenses/mit-license.php.
-/

@[expose] public section
namespace DogeLib.Block

/--
Core's `ComputeMerkleRootFromBranch` (D42, lines 145 to 156): the fold of a leaf along a branch.

Each step combines the running hash with one branch hash by `merklePair`.
If the low bit of the index is set, the branch hash is on the left.
Otherwise the running hash is on the left.
The index then shifts right by one bit.
So step `k` reads bit `k` of the index, and no step reads a bit at or above the length of the branch.
-/
def merkleRootFromBranch (leaf : Hash256) : List Hash256 → UInt32 → Hash256
  | [], _ => leaf
  | b :: bs, index =>
    merkleRootFromBranch (if index &&& 1 != 0 then merklePair b leaf else merklePair leaf b) bs (index >>> 1)

/--
The branch of the position `p` in the list `xs`, over the levels of `merkleLevel`.

Each level gives the neighbour of the node at the position.
The neighbour is the node at `p + 1` for an even `p`, and at `p - 1` for an odd `p`.
The last node of an odd level has no neighbour, and its entry is the node itself, because `merkleLevel` pairs it with itself.
The position of the next level is `p / 2`.
A list of fewer than two hashes gives the empty branch.
-/
def merkleBranchAt (xs : List Hash256) (p : Nat) : List Hash256 :=
  match xs with
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    (a :: b :: rest).getD (if p % 2 = 0 then p + 1 else p - 1) ((a :: b :: rest).getD p Hash256.zero) ::
      merkleBranchAt (merklePair a b :: merkleLevel rest) (p / 2)
termination_by xs.length
decreasing_by
  have := merkleLevel_length_le rest
  simp only [List.length_cons]
  omega

/--
Core's `ComputeMerkleBranch` (D42, lines 139 to 143): the branch of one position of a list of leaves.

For a position at or above the number of leaves, the result is the empty branch.
Core's loop compares the position with the number of each leaf, and adds a hash only after a match (D42, lines 67 and 74 to 81).
-/
def merkleBranch (leaves : List Hash256) (position : UInt32) : List Hash256 :=
  if position.toNat < leaves.length then merkleBranchAt leaves position.toNat else []

end DogeLib.Block
