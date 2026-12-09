module

public import DogeLib.Block.MerkleBranch
public import DogeLib.Block.Proofs.AuxPowCheck
public import DogeLib.Block.Proofs.Merkle
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Properties of Merkle branches

The theorems are the targets of stage 1 of design record 0015 (sections 5.1 to 5.3).
They concern the Lean definitions on every finite list of leaves.

- `merkleRootFromBranch_merkleBranch`: the fold of a leaf along its built branch gives the root of the list.
- `merkleBranch_length` and `merkleDepth_le_iff`: a built branch has the depth of the list, the least `d` with `n ≤ 2 ^ d`.
- `merkleBranch_of_length_le`: a position outside the list gives the empty branch.
- `merkleRootFromBranch_index_mod`: two indexes that agree modulo `2 ^ length` give one result, so the fold ignores the higher bits.
- `checkMerkleBranch_eq_merkleRootFromBranch`: the fold of the AuxPoW check equals this fold for an index that is not negative.
- `merkleRootFromBranch_duplicate`: the branch of the last of three leaves folds to the root with index 2 and with index 3.

These theorems state equalities of computed hashes, and none needs a hypothesis about the hash.
No theorem here says that a leaf whose fold gives a root is a leaf of a list with that root.
That statement needs alternatives for a collision and for a branch of another depth, which stage 2 of the record states.
The theorems do not establish an all-input equivalence to Core's C++ implementation.
-/

@[expose] public section
namespace DogeLib.Block

/-! ## The fold over a natural number -/

/-- The low-bit test of `merkleRootFromBranch` reads the parity of the index. -/
private theorem and_one_ne_zero (x : UInt32) : (x &&& 1 != 0) = decide (x.toNat % 2 = 1) := by
  have : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← UInt32.toNat_inj, this]; simp

/-- The shift of `merkleRootFromBranch` halves the index. -/
private theorem toNat_shiftRight_one (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]; rfl

/-- The fold of `merkleRootFromBranch` with a natural number as its index. -/
private def branchFoldNat (leaf : Hash256) : List Hash256 → Nat → Hash256
  | [], _ => leaf
  | b :: bs, i => branchFoldNat (if i % 2 = 1 then merklePair b leaf else merklePair leaf b) bs (i / 2)

private theorem merkleRootFromBranch_eq_branchFoldNat (leaf : Hash256) (branch : List Hash256) (index : UInt32) :
    merkleRootFromBranch leaf branch index = branchFoldNat leaf branch index.toNat := by
  induction branch generalizing leaf index with
  | nil => rfl
  | cons b bs ih =>
    simp only [merkleRootFromBranch, branchFoldNat, and_one_ne_zero, ih, toNat_shiftRight_one, decide_eq_true_eq]

private theorem branchFoldNat_mod (leaf : Hash256) (branch : List Hash256) (i j : Nat)
    (h : i % 2 ^ branch.length = j % 2 ^ branch.length) :
    branchFoldNat leaf branch i = branchFoldNat leaf branch j := by
  induction branch generalizing leaf i j with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul] at h
    have h2 : i % 2 = j % 2 := by omega
    have h3 : i / 2 % 2 ^ bs.length = j / 2 % 2 ^ bs.length := by omega
    simp only [branchFoldNat, h2]
    exact ih _ _ _ h3

/--
The fold reads only the bits of the index below the length of the branch (design record 0015, section 5.3).
For every leaf and branch, two indexes that agree modulo `2 ^ branch.length` give the same result.
So an index is a position only for a caller that also checks `index < 2 ^ branch.length`.
-/
theorem merkleRootFromBranch_index_mod (leaf : Hash256) (branch : List Hash256) (i j : UInt32)
    (h : i.toNat % 2 ^ branch.length = j.toNat % 2 ^ branch.length) :
    merkleRootFromBranch leaf branch i = merkleRootFromBranch leaf branch j := by
  rw [merkleRootFromBranch_eq_branchFoldNat, merkleRootFromBranch_eq_branchFoldNat]
  exact branchFoldNat_mod leaf branch _ _ h

/-! ## Levels -/

/-- A padded level of `n` hashes has `(n + 1) / 2` hashes. -/
theorem merkleLevel_length_eq : ∀ xs : List Hash256, (merkleLevel xs).length = (xs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [merkleLevel]
  | a :: b :: rest => by
    simp only [merkleLevel, List.length_cons, merkleLevel_length_eq rest]; omega

/--
One step of the fold at the position `p` gives the entry `p / 2` of the next level.
The neighbour is the entry of `merkleBranchAt` for this level.
-/
private theorem merkleLevel_getElem?_half : ∀ (xs : List Hash256) (p : Nat) (lt : p < xs.length),
    (merkleLevel xs)[p / 2]? = some
      (if p % 2 = 1 then
        merklePair (xs.getD (if p % 2 = 0 then p + 1 else p - 1) (xs.getD p Hash256.zero)) xs[p]
      else merklePair xs[p] (xs.getD (if p % 2 = 0 then p + 1 else p - 1) (xs.getD p Hash256.zero)))
  | [], p, lt => by simp at lt
  | [a], p, lt => by
    have : p = 0 := by simpa using lt
    subst this; simp [merkleLevel]
  | a :: b :: rest, 0, _ => by simp [merkleLevel]
  | a :: b :: rest, 1, _ => by simp [merkleLevel]
  | a :: b :: rest, q + 2, lt => by
    have lt' : q < rest.length := by simpa using lt
    have ih := merkleLevel_getElem?_half rest q lt'
    have e1 : (q + 2) / 2 = q / 2 + 1 := by omega
    have e2 : (q + 2) % 2 = q % 2 := by omega
    have e3 : (if q % 2 = 0 then q + 2 + 1 else q + 2 - 1) = (if q % 2 = 0 then q + 1 else q - 1) + 2 := by
      split <;> omega
    simp only [merkleLevel, e1, e2, e3, List.getElem?_cons_succ, ih, List.getD_cons_succ, List.getElem_cons_succ]

/-! ## Completeness -/

private theorem branchFoldNat_merkleBranchAt (xs : List Hash256) (p : Nat) (lt : p < xs.length) :
    branchFoldNat xs[p] (merkleBranchAt xs p) p = merkleRoot xs := by
  induction xs, p using merkleBranchAt.induct with
  | case1 p => simp at lt
  | case2 p a =>
    have : p = 0 := by simpa using lt
    subst this; simp [merkleBranchAt, branchFoldNat, merkleRoot]
  | case3 p a b rest ih =>
    have d := merkleLevel_getElem?_half (a :: b :: rest) p lt
    have len : p / 2 < (merklePair a b :: merkleLevel rest).length := by
      have := merkleLevel_length_eq (a :: b :: rest)
      simp only [merkleLevel, List.length_cons] at this lt ⊢; omega
    rw [merkleBranchAt, branchFoldNat, merkleRoot, ← ih len]
    congr 1
    simp only [merkleLevel] at d
    rw [List.getElem?_eq_getElem len] at d
    exact (Option.some.inj d).symm

/--
Completeness of a branch from real leaves (design record 0015, section 5.2).
Take a list of leaves and a position below its length.
The fold of the leaf at that position along `merkleBranch`, with the position as its index, gives the root of `computeMerkleRoot`.
The theorem needs no hypothesis about the hash.
A position is a `UInt32`, so it is below 2^32.
-/
@[theorem_tag property]
theorem merkleRootFromBranch_merkleBranch (leaves : List Hash256) (position : UInt32)
    (lt : position.toNat < leaves.length) :
    merkleRootFromBranch leaves[position.toNat] (merkleBranch leaves position) position =
      (computeMerkleRoot leaves).root := by
  simp only [merkleRootFromBranch_eq_branchFoldNat, merkleBranch, lt, ↓reduceIte]
  exact branchFoldNat_merkleBranchAt leaves position.toNat lt

/-- For every list of leaves, a position at or above its length gives the empty branch, as Core's loop does (D42, lines 67 and 74 to 81). -/
theorem merkleBranch_of_length_le (leaves : List Hash256) (position : UInt32)
    (le : leaves.length ≤ position.toNat) : merkleBranch leaves position = [] := by
  have : ¬ position.toNat < leaves.length := by omega
  simp only [merkleBranch, this, ↓reduceIte]

/-! ## The length of a branch -/

/--
The depth of a list of `n` leaves: the number of levels between the leaves and the root.
A list of at most one leaf has depth 0.
`merkleDepth_le_iff` gives it as the least `d` with `n ≤ 2 ^ d`.
-/
def merkleDepth (n : Nat) : Nat := if n ≤ 1 then 0 else merkleDepth ((n + 1) / 2) + 1

/-- For every `n` and `d`, `merkleDepth n` is at most `d` exactly when `n ≤ 2 ^ d`. So it is the least such `d`. -/
theorem merkleDepth_le_iff (n d : Nat) : merkleDepth n ≤ d ↔ n ≤ 2 ^ d := by
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    rw [merkleDepth]
    split
    · have := Nat.one_le_two_pow (n := d); constructor <;> intro <;> omega
    · cases d with
      | zero => simp; omega
      | succ e =>
        have := ih ((n + 1) / 2) (by omega) e
        rw [Nat.pow_succ]; omega

private theorem merkleBranchAt_length (xs : List Hash256) (p : Nat) :
    (merkleBranchAt xs p).length = merkleDepth xs.length := by
  induction xs, p using merkleBranchAt.induct with
  | case1 p => simp [merkleBranchAt, merkleDepth]
  | case2 p a => simp [merkleBranchAt, merkleDepth]
  | case3 p a b rest ih =>
    rw [merkleBranchAt, List.length_cons, ih, merkleDepth.eq_1 (a :: b :: rest).length]
    have := merkleLevel_length_eq rest
    simp only [List.length_cons, this]
    split
    · omega
    · congr 2; omega

/--
The length of a built branch (design record 0015, section 5.2).
For every list of leaves and every position below its length, `merkleBranch` has `merkleDepth leaves.length` hashes.
The length depends on the number of leaves alone, not on the position.
-/
theorem merkleBranch_length (leaves : List Hash256) (position : UInt32)
    (lt : position.toNat < leaves.length) :
    (merkleBranch leaves position).length = merkleDepth leaves.length := by
  simp only [merkleBranch, lt, ↓reduceIte, merkleBranchAt_length]

/-! ## The fold of the AuxPoW check -/

private theorem int32_shiftRight_one (x : Int32) : (x >>> 1).toBitVec = x.toBitVec.sshiftRight 1 := by
  simp only [Int32.toBitVec_shiftRight, BitVec.sshiftRight_eq']
  rfl

private theorem uint32_shiftRight_one (x : UInt32) : (x >>> 1).toBitVec = x.toBitVec >>> 1 := by
  simp only [UInt32.toBitVec_shiftRight]
  rfl

/-- An `Int32` that is not negative has a clear sign bit. -/
private theorem msb_of_nonneg (i : Int32) (h : 0 ≤ i) : i.toBitVec.msb = false := by
  rw [Int32.le_iff_toBitVec_sle] at h
  cases hm : i.toBitVec.msb with
  | false => rfl
  | true =>
    have lt := i.toBitVec.isLt
    simp [BitVec.sle, BitVec.toInt_eq_msb_cond, hm] at h
    omega

private theorem go_eq_merkleRootFromBranch (hash : Hash256) (branch : List Hash256) (index : Int32)
    (msb : index.toBitVec.msb = false) :
    checkMerkleBranch.go hash branch index = merkleRootFromBranch hash branch index.toUInt32 := by
  induction branch generalizing hash index with
  | nil => rfl
  | cons b bs ih =>
    have bit : (index &&& 1 != 0) = (index.toUInt32 &&& 1 != 0) := by
      rw [Int32.and_one_ne_zero, and_one_ne_zero, BitVec.getLsbD, Nat.testBit_zero]
      rfl
    have sh : (index >>> 1).toUInt32 = index.toUInt32 >>> 1 := by
      apply UInt32.toBitVec_inj.mp
      rw [Int32.toBitVec_toUInt32, int32_shiftRight_one, uint32_shiftRight_one, Int32.toBitVec_toUInt32,
        BitVec.sshiftRight_eq_of_msb_false msb]
    have nn : (index >>> 1).toBitVec.msb = false := by
      rw [int32_shiftRight_one, BitVec.sshiftRight_eq_of_msb_false msb]
      simp [BitVec.msb_ushiftRight]
    simp only [checkMerkleBranch.go, merkleRootFromBranch, bit]
    rw [ih _ _ nn, sh]

/--
The fold of `CAuxPow::CheckMerkleBranch` equals `merkleRootFromBranch` (design record 0015, section 5.1).
The theorem holds for every hash and branch, and for every signed index from 0 to 2^31 − 1.
The index of the right side is the same 32 bits as an unsigned number.
The theorem does not cover a negative index, where the two can differ.
There −1 gives the zero hash, and the arithmetic shift of the AuxPoW fold copies the sign bit.
-/
theorem checkMerkleBranch_eq_merkleRootFromBranch (hash : Hash256) (branch : List Hash256) (index : Int32)
    (nonneg : 0 ≤ index) :
    checkMerkleBranch hash branch index = merkleRootFromBranch hash branch index.toUInt32 := by
  have ne : index ≠ -1 := by
    intro h; rw [h] at nonneg; exact absurd nonneg (by decide)
  simp only [checkMerkleBranch, ne, ↓reduceIte]
  exact go_eq_merkleRootFromBranch hash branch index (msb_of_nonneg index nonneg)

/-! ## Odd duplication -/

/--
A position is known only up to odd duplication (design record 0015, section 5.3).
For every three leaves `a`, `b` and `c`, the branch of position 2 is `c` itself and the pair of `a` and `b`.
The fold of `c` along that branch gives the root with index 2, the real position, and also with index 3.
Index 3 names no leaf of the list: it is the position of the copy of `c` that pads the odd level.
-/
theorem merkleRootFromBranch_duplicate (a b c : Hash256) :
    merkleBranch [a, b, c] 2 = [c, merklePair a b] ∧
    merkleRootFromBranch c (merkleBranch [a, b, c] 2) 2 = (computeMerkleRoot [a, b, c]).root ∧
    merkleRootFromBranch c (merkleBranch [a, b, c] 2) 3 = (computeMerkleRoot [a, b, c]).root := by
  have branch : merkleBranch [a, b, c] 2 = [c, merklePair a b] := by
    simp [merkleBranch, merkleBranchAt, merkleLevel]
  have root : (computeMerkleRoot [a, b, c]).root = merklePair (merklePair a b) (merklePair c c) := by
    simp [computeMerkleRoot, merkleRoot, merkleLevel]
  refine ⟨branch, ?_, ?_⟩ <;> rw [branch, root, merkleRootFromBranch_eq_branchFoldNat] <;> rfl

end DogeLib.Block
