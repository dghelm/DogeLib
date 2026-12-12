module

public import DogeLib.Block.Check
public import DogeLib.Block.Proofs.Check
public import DogeLib.Block.Proofs.MerkleBranch
public import DogeLib.Block.Proofs.MerkleLeafList
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Soundness of a Merkle branch

A client holds a transaction `t`, a branch and an index.
The fold of the ID of `t` along the branch gives a Merkle root.
This module states what that equality shows about a transaction list `ts` with that root.
The theorems are the targets of stage 2 of design record 0015 (sections 5.3 to 5.5).

## The result

`branch_sound` takes a nonempty list `ts` whose root is the result of the fold.
It concludes one of four statements:

1. *Membership.* The branch has the depth of `ts`, and `t` is the transaction of `ts` at `realPosition`.
2. `BranchCollision`: two different inputs of the tree or of the fold have one double SHA-256 digest.
3. `EncodesInnerNode`: the branch is shorter than the depth, and the 64 bytes of `t` are two nodes of the tree.
4. `LeafEncodesBranchStep`: the branch is longer than the depth.
   A transaction of `ts` has the 64 bytes of one step of the fold.

The theorem quantifies over every such list.
It does not say that a list with that root exists, or that Core accepts a block with it.
The proofs assume no property of SHA-256, and DogeLib does not assume that statement 2, 3 or 4 is false.
Each of the three names its byte strings among the inputs of the theorem.
Each is false on a small example: `not_branchCollision_singleton`, `not_encodesInnerNode_singleton` and `not_leafEncodesBranchStep_nil`.

## What the client checks

The fold reads one bit of the index for each branch hash (`merkleRootFromBranch_index_mod`).
`realPosition` reads the same bits (`realPosition_mod`), so `branch_sound` needs no bound on the index.
Its statement 1 is then about the low bits of the index.
A client that uses the index as a position has two obligations:

- It checks that the index is below `2 ^ branch.length`.
- It treats the index as a position only up to the duplication of an odd level.
  `realPosition` is the position that the index reaches in `ts`, and an index below the length of `ts` is its own real position (`realPosition_of_lt`).
  The client does not know that length.

`branch_position_exact` adds a second check, which the client may make with `branchCopyStep`.
If no step with index bit 1 has a branch hash equal to the running hash, statement 1 has the index itself as the position.
That theorem has the bound on the index as a hypothesis.

`branch_sound_of_length_ne_64` is for a client that accepts a branch only for a transaction that is not 64 bytes.
Statement 3 is then false.
That restriction is a client domain and not a consensus rule.
Statement 4 stays, because its 64 bytes belong to a transaction of the list, which the client does not hold.

`checkBlock_branch_sound` states `branch_sound` for the transaction list of a block that `checkBlock` accepts with the Merkle check.
`leafEncodesBranchStep_example` gives transactions with statement 4, with no assumption about the hash.

## The argument

`branchFold_cases_position` compares the fold with the tree from the root down.
One step of the fold and one node of the tree have the same digest.
So their 64-byte inputs are equal, or they are a collision of two named inputs (`merklePair_eq_or_collision`).
If the branch and the tree end together, the leaf of the fold is a leaf of the tree.
If the branch ends first, the leaf of the fold is an inner node.
If the tree ends first, a leaf of the tree is the digest of a step of the fold.

The module adds no definition to the specification.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction DogeLib.Serialization
open DogeLib.Cryptography.Hash

/-! ## The steps of the fold -/

/-- The low-bit test of the fold reads the parity of the index. -/
private theorem and_one_ne_zero' (x : UInt32) : (x &&& 1 != 0) = decide (x.toNat % 2 = 1) := by
  have : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← UInt32.toNat_inj, this]; simp

/-- The shift of the fold halves the index. -/
private theorem toNat_shiftRight_one' (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]; rfl

/--
The two hashes of one step of `merkleRootFromBranch`, left then right.
`b` is the branch hash, and `leaf` is the running hash.
If the low bit of the index is set, the branch hash is on the left.
Otherwise the running hash is on the left.
-/
def branchStep (leaf b : Hash256) (index : UInt32) : Hash256 × Hash256 :=
  if index &&& 1 != 0 then (b, leaf) else (leaf, b)

/--
The steps of `merkleRootFromBranch leaf branch index`, first step first.
Each entry holds the two hashes that the step gives to `merklePair`, so their 64 bytes are the input of one digest of the fold.
The running hash of a step is the result of the step before it.
-/
def branchSteps (leaf : Hash256) : List Hash256 → UInt32 → List (Hash256 × Hash256)
  | [], _ => []
  | b :: bs, index =>
    branchStep leaf b index ::
      branchSteps (merklePair (branchStep leaf b index).1 (branchStep leaf b index).2) bs (index >>> 1)

/--
One step of the fold.
The fold along `b :: bs` is the fold of `merklePair` of the first step along `bs`.
The index of that fold is shifted right by one bit.
-/
theorem merkleRootFromBranch_cons (leaf b : Hash256) (bs : List Hash256) (index : UInt32) :
    merkleRootFromBranch leaf (b :: bs) index =
      merkleRootFromBranch (merklePair (branchStep leaf b index).1 (branchStep leaf b index).2) bs
        (index >>> 1) := by
  simp only [merkleRootFromBranch, branchStep]
  split <;> rfl

/--
Whether some step of `merkleRootFromBranch leaf branch index` has index bit 1 and a branch hash that equals its running hash.

A client may call this function as its second check (design record 0015, section 5.3), and reject a branch for which it is `true`.
`branch_position_exact` states what the result `false` gives.

The function does not count a branch hash that equals the running hash at a step with index bit 0.
That equality can come from the ordinary duplication of an odd level, where `merkleLevel` pairs the last node with itself.
So the check allows it.
The equality does not show that origin: two equal nodes of an even level give it too.
Core has no function for this check, so the definition is not in the specification.
-/
def branchCopyStep (leaf : Hash256) : List Hash256 → UInt32 → Bool
  | [], _ => false
  | b :: bs, index =>
    (index &&& 1 != 0 && decide (b = leaf)) ||
      branchCopyStep (merklePair (branchStep leaf b index).1 (branchStep leaf b index).2) bs
        (index >>> 1)

/--
The real position of the index `i` in a list of `n` leaves, for a branch of `d` hashes.

It is the position that a walk from the root reaches.
The walk reads bit `d - 1` of the index first and bit 0 last.
A level of `n` nodes has `(n + 1) / 2` nodes above it.
A bit can name the right child of a node that has only a left child.
The walk then takes the left child, which is the last node of its level.
`merkleLevel` pairs that node with itself.

The function reads only the low `d` bits of `i` (`realPosition_mod`).
-/
def realPosition (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, i => min (2 * realPosition ((n + 1) / 2) d (i / 2) + i % 2) (n - 1)

/--
An index below the number of leaves is its own real position.
The theorem holds for every depth `d` with `n ≤ 2 ^ d`.
-/
theorem realPosition_of_lt : ∀ (d n i : Nat), n ≤ 2 ^ d → i < n → realPosition n d i = i
  | 0, n, i, le, lt => by simp only [Nat.pow_zero] at le; simp only [realPosition]; omega
  | d + 1, n, i, le, lt => by
    have ih := realPosition_of_lt d ((n + 1) / 2) (i / 2) (by rw [Nat.pow_succ] at le; omega) (by omega)
    simp only [realPosition, ih]
    omega

/--
For every `n`, `d` and `i`, the real position of `i` is the real position of `i % 2 ^ d`.
So the bits of the index at and above `d` have no effect, as in the fold.
-/
theorem realPosition_mod (n d i : Nat) : realPosition n d (i % 2 ^ d) = realPosition n d i := by
  induction d generalizing n i with
  | zero => rfl
  | succ d ih =>
    have e := Nat.mod_mul (x := i) (a := 2) (b := 2 ^ d)
    have e1 : i % 2 ^ (d + 1) / 2 = (i / 2) % 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]; omega
    have e2 : i % 2 ^ (d + 1) % 2 = i % 2 := by rw [Nat.pow_succ, Nat.mul_comm]; omega
    simp only [realPosition, e1, e2, ih]

/-! ## Levels and the depth -/

/--
Each entry `q` of a padded level is `merklePair l r`.
`l` is the entry `2 * q` of the list below, and `r` is the entry `2 * q + 1`, or `l` when the list ends there.
-/
private theorem merkleLevel_getElem?_children : ∀ (xs : List Hash256) (q : Nat),
    q < (merkleLevel xs).length →
    ∃ l r, (merkleLevel xs)[q]? = some (merklePair l r) ∧ xs[2 * q]? = some l ∧
      r = (xs[2 * q + 1]?).getD l
  | [], q, h => by simp [merkleLevel] at h
  | [a], q, h => by
    have : q = 0 := by simpa [merkleLevel] using h
    subst this
    exact ⟨a, a, by simp [merkleLevel], by simp, by simp⟩
  | a :: b :: rest, 0, _ => ⟨a, b, by simp [merkleLevel], by simp, by simp⟩
  | a :: b :: rest, q + 1, h => by
    have h' : q < (merkleLevel rest).length := by simpa [merkleLevel] using h
    obtain ⟨l, r, h1, h2, h3⟩ := merkleLevel_getElem?_children rest q h'
    refine ⟨l, r, ?_, ?_, ?_⟩
    · simpa [merkleLevel] using h1
    · have : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
      rw [this]; simpa using h2
    · have : 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 := by omega
      rw [this]; simpa using h3

/--
Let level `k` of a hash list have one entry, and let each level below `k` have at least two.
Then `k` is the depth of the list.
-/
theorem merkleDepth_of_levels : ∀ (k : Nat) (xs : List Hash256),
    (merkleLevels k xs).length = 1 → (∀ j, j < k → 2 ≤ (merkleLevels j xs).length) →
    merkleDepth xs.length = k
  | 0, xs, h1, _ => by
    simp only [merkleLevels] at h1
    rw [merkleDepth, h1]; simp
  | k + 1, xs, h1, hlt => by
    have h2 : 2 ≤ xs.length := hlt 0 (by omega)
    have ih := merkleDepth_of_levels k (merkleLevel xs) h1 (fun j hj => hlt (j + 1) (by omega))
    rw [merkleLevel_length_eq] at ih
    rw [merkleDepth, ih]
    simp only [ite_eq_right_iff]
    omega

/-! ## The comparison of the fold with the tree -/

/--
The comparison of a fold with a tree, over hash lists.

Let level `d` of `xs` be the root, and let each level below `d` have at least two entries.
Let `S` hold for the 64 bytes of each two nodes of each such level (`LevelPairsIn`).
Let `S` also hold for the 64 bytes of each step of the fold.
Let the fold of `leaf` along `bs` give `merkleRoot xs`.
Then one of these holds:

- There is a `Sha256dCollisionIn S`.
- `bs` has at most `d` hashes, and `leaf` is the node of level `d - bs.length` at the real position of the index.
  If `branchCopyStep` is `false`, that position is the index modulo `2 ^ bs.length`.
- `bs` has more than `d` hashes, and a leaf of `xs` is `merklePair` of the two hashes of step `bs.length - d - 1`.
  That leaf is at the real position of the index without its low `bs.length - d` bits.

The theorem assumes nothing about the hash function.
-/
theorem branchFold_cases_position {S : List UInt8 → Prop} (xs : List Hash256) (d : Nat)
    (hd : merkleLevels d xs = [merkleRoot xs])
    (hlt : ∀ j, j < d → 2 ≤ (merkleLevels j xs).length) (hS : LevelPairsIn S xs) :
    ∀ (bs : List Hash256) (leaf : Hash256) (index : UInt32),
      (∀ s ∈ branchSteps leaf bs index, S (s.1.val ++ s.2.val)) →
      merkleRootFromBranch leaf bs index = merkleRoot xs →
      Sha256dCollisionIn S ∨
        (∃ k, k + bs.length = d ∧
          (merkleLevels k xs)[realPosition (merkleLevels k xs).length bs.length index.toNat]? =
            some leaf ∧
          (branchCopyStep leaf bs index = false →
            realPosition (merkleLevels k xs).length bs.length index.toNat =
              index.toNat % 2 ^ bs.length)) ∨
        (d < bs.length ∧ ∃ j s, j + d + 1 = bs.length ∧ (branchSteps leaf bs index)[j]? = some s ∧
          xs[realPosition xs.length d (index.toNat / 2 ^ (j + 1))]? = some (merklePair s.1 s.2)) := by
  intro bs
  induction bs with
  | nil =>
    intro leaf index _ h
    refine Or.inr (Or.inl ⟨d, by simp, ?_, fun _ => by simp [realPosition, Nat.mod_one]⟩)
    simp only [merkleRootFromBranch] at h
    simp [hd, realPosition, h]
  | cons b bs ih =>
    intro leaf index hsteps h
    rw [merkleRootFromBranch_cons] at h
    have hs0 : S ((branchStep leaf b index).1.val ++ (branchStep leaf b index).2.val) :=
      hsteps _ (by simp [branchSteps])
    rcases ih _ _ (fun s hs => hsteps s (by simp [branchSteps, hs])) h with
      hc | ⟨k', hk', hget, hcopy⟩ | ⟨hlen, j, s, hj, hs, hpos⟩
    · exact Or.inl hc
    · cases k' with
      | zero =>
        refine Or.inr (Or.inr ⟨by simp only [List.length_cons]; omega, 0, branchStep leaf b index,
          by simp only [List.length_cons]; omega, by simp [branchSteps], ?_⟩)
        have hd' : bs.length = d := by omega
        rw [toNat_shiftRight_one', hd'] at hget
        simpa [merkleLevels] using hget
      | succ k =>
        rw [merkleLevels_succ] at hget hcopy
        generalize hL : merkleLevels k xs = L at hget hcopy
        have hL2 : 2 ≤ L.length := by rw [← hL]; exact hlt k (by omega)
        rw [toNat_shiftRight_one'] at hget hcopy
        generalize hp : realPosition (merkleLevel L).length bs.length (index.toNat / 2) = p'
          at hget hcopy
        have hp' : p' < (merkleLevel L).length := (List.getElem?_eq_some_iff.mp hget).1
        obtain ⟨l, r, h1, h2, h3⟩ := merkleLevel_getElem?_children L p' hp'
        have e : merklePair (branchStep leaf b index).1 (branchStep leaf b index).2 =
            merklePair l r := Option.some.inj (hget.symm.trans h1)
        have hl : l ∈ L := List.mem_of_getElem? h2
        have hr : r ∈ L := by
          rw [h3]
          cases h4 : L[2 * p' + 1]? with
          | none => simpa using hl
          | some x => simpa using List.mem_of_getElem? h4
        have h2' : 2 * p' < L.length := (List.getElem?_eq_some_iff.mp h2).1
        rcases merklePair_eq_or_collision e hs0 (by rw [← hL] at hl hr; exact hS k (by rw [hL]; exact hL2) l hl r hr) with
          ⟨e1, e2⟩ | hc
        · refine Or.inr (Or.inl ⟨k, by simp only [List.length_cons]; omega, ?_⟩)
          rw [hL]
          have hrp : realPosition L.length (bs.length + 1) index.toNat =
              min (2 * p' + index.toNat % 2) (L.length - 1) := by
            rw [realPosition, ← merkleLevel_length_eq, hp]
          have hmod := Nat.mod_mul (x := index.toNat) (a := 2) (b := 2 ^ bs.length)
          have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
          simp only [List.length_cons, hrp, hpow, hmod]
          have hcs : branchCopyStep leaf (b :: bs) index =
              ((index &&& 1 != 0 && decide (b = leaf)) ||
                branchCopyStep (merklePair (branchStep leaf b index).1 (branchStep leaf b index).2)
                  bs (index >>> 1)) := rfl
          rw [hcs, and_one_ne_zero']
          by_cases hb : index.toNat % 2 = 1
          · have hstep : branchStep leaf b index = (b, leaf) := by
              simp [branchStep, and_one_ne_zero', hb]
            rw [hstep] at e1 e2
            simp only at e1 e2
            cases h4 : L[2 * p' + 1]? with
            | none =>
              have hn : L.length ≤ 2 * p' + 1 := List.getElem?_eq_none_iff.mp h4
              rw [h4] at h3
              simp only [Option.getD_none] at h3
              have hm : min (2 * p' + index.toNat % 2) (L.length - 1) = 2 * p' := by omega
              refine ⟨by rw [hm, h2, e2, h3], ?_⟩
              intro hno
              have : b = leaf := by rw [e1, e2, h3]
              simp [hb, this] at hno
            | some x =>
              have hn : 2 * p' + 1 < L.length := (List.getElem?_eq_some_iff.mp h4).1
              rw [h4] at h3
              simp only [Option.getD_some] at h3
              have hm : min (2 * p' + index.toNat % 2) (L.length - 1) = 2 * p' + 1 := by omega
              refine ⟨by rw [hm, h4, e2, h3], ?_⟩
              intro hno
              simp only [Bool.or_eq_false_iff] at hno
              have := hcopy hno.2
              rw [hm]; omega
          · have hstep : branchStep leaf b index = (leaf, b) := by
              simp [branchStep, and_one_ne_zero', hb]
            rw [hstep] at e1
            simp only at e1
            have hm : min (2 * p' + index.toNat % 2) (L.length - 1) = 2 * p' := by omega
            refine ⟨by rw [hm, h2, e1], ?_⟩
            intro hno
            simp only [Bool.or_eq_false_iff] at hno
            have := hcopy hno.2
            rw [hm]; omega
        · exact Or.inl hc
    · refine Or.inr (Or.inr ⟨by simp only [List.length_cons]; omega, j + 1, s,
        by simp only [List.length_cons]; omega, by simpa [branchSteps] using hs, ?_⟩)
      rw [toNat_shiftRight_one', Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at hpos
      exact hpos

/--
The comparison of a fold with a tree, over hash lists, without the position of the leaf in its third case.
It has the hypotheses and the first two cases of `branchFold_cases_position`.
In its third case `bs` has more than `d` hashes, and a leaf of `xs` is `merklePair` of the two hashes of one step.
-/
theorem branchFold_cases {S : List UInt8 → Prop} (xs : List Hash256) (d : Nat)
    (hd : merkleLevels d xs = [merkleRoot xs])
    (hlt : ∀ j, j < d → 2 ≤ (merkleLevels j xs).length) (hS : LevelPairsIn S xs)
    (bs : List Hash256) (leaf : Hash256) (index : UInt32)
    (hsteps : ∀ s ∈ branchSteps leaf bs index, S (s.1.val ++ s.2.val))
    (h : merkleRootFromBranch leaf bs index = merkleRoot xs) :
    Sha256dCollisionIn S ∨
      (∃ k, k + bs.length = d ∧
        (merkleLevels k xs)[realPosition (merkleLevels k xs).length bs.length index.toNat]? =
          some leaf ∧
        (branchCopyStep leaf bs index = false →
          realPosition (merkleLevels k xs).length bs.length index.toNat =
            index.toNat % 2 ^ bs.length)) ∨
      (d < bs.length ∧ ∃ x ∈ xs, ∃ s ∈ branchSteps leaf bs index, x = merklePair s.1 s.2) := by
  rcases branchFold_cases_position xs d hd hlt hS bs leaf index hsteps h with
    hc | hk | ⟨hlen, j, s, _, hs, hpos⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr ⟨hlen, _, List.mem_of_getElem? hpos, s, List.mem_of_getElem? hs, rfl⟩)

/-! ## Transactions at the leaves -/

/--
An input of the fold of the ID of `t` along `branch`, one of these byte strings:

- the base serialization of `t`, whose digest is the leaf of the fold, or
- the 64 bytes of one step of the fold (`branchSteps`).

A branch of `m` hashes has at most `m + 1` such byte strings.
-/
def BranchInput (t : Transaction) (branch : List Hash256) (index : UInt32) (p : List UInt8) : Prop :=
  p = Codec.encode t ∨ ∃ s ∈ branchSteps t.txid branch index, p = s.1.val ++ s.2.val

/--
Two different byte strings have the same double SHA-256 digest.
Each is a `MerkleInput` of `ts` or a `BranchInput` of `t`, `branch` and `index`.

The statement is about the tree over `ts` and the fold.
It names two of their inputs, such as the serializations of two transactions, or a node input and the 64 bytes of a step.
It is false for some arguments, for example for a list of one transaction and its empty branch (`not_branchCollision_singleton`).
DogeLib does not assume that it is false for all arguments.
-/
def BranchCollision (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) : Prop :=
  Sha256dCollisionIn (fun p => MerkleInput ts p ∨ BranchInput t branch index p)

/--
Some transaction `u` of `ts` has a base serialization of 64 bytes.
They are the two hashes of one step of the fold of the ID of `t`.
The two hashes are the running hash and the branch hash of that step, in the order of its index bit (`branchStep`).
Then the ID of `u` is the result of that step (`txid_eq_merklePair_of_encode`).

The statement is not a collision.
The 64 bytes belong to a transaction of the list, and a client that holds only `t` and the branch cannot test that transaction.
`leafEncodesBranchStep_example` gives transactions with this property.
The statement is false for the empty branch (`not_leafEncodesBranchStep_nil`).
DogeLib does not assume that it is false for all arguments.
-/
def LeafEncodesBranchStep (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) : Prop :=
  ∃ u ∈ ts, ∃ s ∈ branchSteps t.txid branch index, Codec.encode u = s.1.val ++ s.2.val

/--
The common form of `branch_sound` and `branch_position_exact`.
It has the hypotheses and the four statements of `branch_sound`.
Statement 1 also says that, if `branchCopyStep` is `false`, the real position is the index modulo `2 ^ branch.length`.
-/
theorem branch_cases (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) (ne : ts ≠ [])
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root) :
    (branch.length = merkleDepth ts.length ∧
        ts[realPosition ts.length branch.length index.toNat]? = some t ∧
        (branchCopyStep t.txid branch index = false →
          realPosition ts.length branch.length index.toNat = index.toNat % 2 ^ branch.length)) ∨
      BranchCollision ts t branch index ∨
      (branch.length < merkleDepth ts.length ∧ EncodesInnerNode t ts) ∨
      (merkleDepth ts.length < branch.length ∧ LeafEncodesBranchStep ts t branch index) := by
  let S : List UInt8 → Prop := fun p => MerkleInput ts p ∨ BranchInput t branch index p
  have hne : ts.map Transaction.txid ≠ [] := by simpa using ne
  obtain ⟨d, hd, hlt⟩ := exists_merkleLevels_eq_root (ts.map Transaction.txid) hne
  have hdepth : merkleDepth ts.length = d := by
    have := merkleDepth_of_levels d _ (by rw [hd]; rfl) hlt
    simpa using this
  have hS : LevelPairsIn S (ts.map Transaction.txid) :=
    fun k h2 l hl r hr => Or.inl (Or.inr ⟨k, l, r, h2, hl, hr, rfl⟩)
  have hroot : merkleRootFromBranch t.txid branch index = merkleRoot (ts.map Transaction.txid) :=
    root
  rcases branchFold_cases (S := S) _ d hd hlt hS branch t.txid index
      (fun s hs => Or.inr (Or.inr ⟨s, hs, rfl⟩)) hroot with
    hc | ⟨k, hk, hget, hcopy⟩ | ⟨hlen, x, hx, s, hs, hxs⟩
  · exact Or.inr (Or.inl hc)
  · cases k with
    | zero =>
      simp only [merkleLevels, List.length_map] at hget hcopy
      rw [List.getElem?_map] at hget
      obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hget
      rcases txid_eq_or_collision (S := S) (Or.inl (Or.inl ⟨u, List.mem_of_getElem? hu, rfl⟩))
          (Or.inr (Or.inl rfl)) hut with rfl | hc
      · exact Or.inl ⟨by omega, hu, hcopy⟩
      · exact Or.inr (Or.inl hc)
    | succ k =>
      rw [merkleLevels_succ] at hget
      obtain ⟨a, b, hab, ha, hb⟩ := mem_merkleLevel _ _ (List.mem_of_getElem? hget)
      have h2 := hlt k (by omega)
      rcases txid_eq_merklePair_cases (S := S) (Or.inr (Or.inl rfl))
          (Or.inl (Or.inr ⟨k, a, b, h2, ha, hb, rfl⟩)) hab with he | hc
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, k, a, b, h2, ha, hb, he⟩))
      · exact Or.inr (Or.inl hc)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rcases txid_eq_merklePair_cases (S := S) (Or.inl (Or.inl ⟨u, hu, rfl⟩))
        (Or.inr (Or.inr ⟨s, hs, rfl⟩)) hxs with he | hc
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, u, hu, s, hs, he⟩))
    · exact Or.inr (Or.inl hc)

/--
Soundness of a Merkle branch (design record 0015, section 5.4).

Let `ts` be a nonempty list of transactions, and let `t` be a transaction.
Let the fold of the ID of `t` along `branch` with `index` give the Merkle root of `ts`.
Then one of four statements holds:

1. The branch has `merkleDepth ts.length` hashes, and `t` is the transaction of `ts` at `realPosition ts.length branch.length index.toNat`.
2. `BranchCollision ts t branch index`.
3. The branch is shorter than the depth, and `EncodesInnerNode t ts`.
4. The branch is longer than the depth, and `LeafEncodesBranchStep ts t branch index`.

The theorem holds for every index.
The real position reads only the low `branch.length` bits of the index, so statement 1 does not make a larger index a position.
A client that uses the index as a position checks that it is below `2 ^ branch.length`.
The real position can differ from the index when a level of the tree has an odd length (`branch_position_exact`).

The theorem does not say that such a list exists.
It assumes no property of SHA-256, and DogeLib does not assume that statement 2, 3 or 4 is false.
-/
@[theorem_tag property]
theorem branch_sound (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) (ne : ts ≠ [])
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root) :
    (branch.length = merkleDepth ts.length ∧
        ts[realPosition ts.length branch.length index.toNat]? = some t) ∨
      BranchCollision ts t branch index ∨
      (branch.length < merkleDepth ts.length ∧ EncodesInnerNode t ts) ∨
      (merkleDepth ts.length < branch.length ∧ LeafEncodesBranchStep ts t branch index) := by
  rcases branch_cases ts t branch index ne root with ⟨h1, h2, _⟩ | h | h | h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/--
The exact position of a branch (design record 0015, section 5.4).

Take the hypotheses of `branch_sound`.
Let the index be below `2 ^ branch.length`, and let `branchCopyStep` be `false`.
So no step with index bit 1 has a branch hash that equals its running hash.
Then statement 1 gives the index itself: it is below the length of `ts`, and `t` is the transaction of `ts` at the index.
Statements 2, 3 and 4 are those of `branch_sound`, and `BranchCollision` stays in the conclusion.
-/
@[theorem_tag property]
theorem branch_position_exact (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) (ne : ts ≠ []) (lt : index.toNat < 2 ^ branch.length)
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root)
    (noCopy : branchCopyStep t.txid branch index = false) :
    (branch.length = merkleDepth ts.length ∧ index.toNat < ts.length ∧
        ts[index.toNat]? = some t) ∨
      BranchCollision ts t branch index ∨
      (branch.length < merkleDepth ts.length ∧ EncodesInnerNode t ts) ∨
      (merkleDepth ts.length < branch.length ∧ LeafEncodesBranchStep ts t branch index) := by
  rcases branch_cases ts t branch index ne root with ⟨h1, h2, h3⟩ | h | h | h
  · have e := h3 noCopy
    rw [Nat.mod_eq_of_lt lt] at e
    rw [e] at h2
    exact Or.inl ⟨h1, (List.getElem?_eq_some_iff.mp h2).1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/--
For a transaction `t` whose base serialization is not 64 bytes, `EncodesInnerNode t ts` is false for every list `ts`.
-/
theorem not_encodesInnerNode_of_length_ne_64 (t : Transaction) (ts : List Transaction)
    (len : (Codec.encode t).length ≠ 64) : ¬ EncodesInnerNode t ts := by
  rintro ⟨k, l, r, _, _, _, he⟩
  rw [he] at len
  simp at len

/--
The target `not_leafEncodesBranchStep_of_length_ne_64` of design record 0017, section 9.4.
Let no transaction of the list `ts` have a base serialization of 64 bytes.
Then `LeafEncodesBranchStep ts t branch index` is false, for every transaction `t`, branch and index.
The 64 bytes of that statement belong to a transaction of `ts`.

The hypothesis is about the list, which a client with one branch does not hold.
It holds for a list in which each transaction was tested, for example by a rule of block validity.
At the pin, no rule of Core gives it.
-/
theorem not_leafEncodesBranchStep_of_length_ne_64 (ts : List Transaction) (t : Transaction)
    (branch : List Hash256) (index : UInt32) (len : ∀ u ∈ ts, (Codec.encode u).length ≠ 64) :
    ¬ LeafEncodesBranchStep ts t branch index := by
  rintro ⟨u, hu, s, _, he⟩
  have h := len u hu
  rw [he] at h
  simp at h

/--
`branch_sound` on the client domain of transactions that are not 64 bytes (design record 0015, section 5.5).

Take the hypotheses of `branch_sound`, and let the base serialization of `t` not have 64 bytes.
Then statement 1, 2 or 4 of `branch_sound` holds.
Statement 3 is false, because `EncodesInnerNode` gives `t` a serialization of 64 bytes.

The hypothesis restricts the transactions for which a client accepts a branch.
It is not a consensus rule, and DogeLib makes no claim about which transactions a chain holds.
Statement 4 stays in the conclusion.
Its 64 bytes belong to a transaction of `ts`, and `t` can have any length.
-/
@[theorem_tag property]
theorem branch_sound_of_length_ne_64 (ts : List Transaction) (t : Transaction)
    (branch : List Hash256) (index : UInt32) (ne : ts ≠ [])
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root)
    (len : (Codec.encode t).length ≠ 64) :
    (branch.length = merkleDepth ts.length ∧
        ts[realPosition ts.length branch.length index.toNat]? = some t) ∨
      BranchCollision ts t branch index ∨
      (merkleDepth ts.length < branch.length ∧ LeafEncodesBranchStep ts t branch index) := by
  rcases branch_sound ts t branch index ne root with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h.2 (not_encodesInnerNode_of_length_ne_64 t ts len)
  · exact Or.inr (Or.inr h)

/--
`branch_sound` for a block (design record 0015, section 5.4).

Let `checkBlock` accept the block `b` with the Merkle check, for any network and any `fCheckPOW`.
Let the fold of the ID of `t` along `branch` with `index` give `hashMerkleRoot` of the header of `b`.
Then one of the four statements of `branch_sound` holds for the transaction list of `b`.
`checkBlock_ok_merkle` gives the root of the list and that the list is not empty.
The theorem is about the Lean definitions, and it is not a statement about a block that a client does not hold.
-/
@[theorem_tag property]
theorem checkBlock_branch_sound (network : Work.WorkNetwork) (fCheckPOW : Bool) (b : Block)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (ok : checkBlock network fCheckPOW true b = .ok ())
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot) :
    (branch.length = merkleDepth b.transactions.length ∧
        b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t) ∨
      BranchCollision b.transactions t branch index ∨
      (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) ∨
      (merkleDepth b.transactions.length < branch.length ∧
        LeafEncodesBranchStep b.transactions t branch index) := by
  obtain ⟨c, rest, heq, _, hr, _⟩ := checkBlock_ok_merkle network fCheckPOW b ok
  exact branch_sound b.transactions t branch index (by rw [heq]; simp) (root.trans hr.symm)

/-! ## Examples -/

/--
Transactions with statement 4 of `branch_sound`, with no assumption about the hash.

Let the base serialization of `u` be the 64 bytes of the ID of `t` and then a hash `b`.
Then the fold of the ID of `t` along the branch `[b]` with index 0 gives the Merkle root of the list `[u]`.
The list has depth 0 and the branch has one hash, and `LeafEncodesBranchStep [u] t [b] 0` holds.
So the fold gives the root of a list that does not hold `t`, when `t` is not `u`.
The known answer `merkleBranchAlternatives` of `lake test` gives made transactions `t` and `u` with this hypothesis.
-/
theorem leafEncodesBranchStep_example (t u : Transaction) (b : Hash256)
    (h : Codec.encode u = t.txid.val ++ b.val) :
    merkleRootFromBranch t.txid [b] 0 = (blockMerkleRoot [u]).root ∧
      merkleDepth [u].length < [b].length ∧ LeafEncodesBranchStep [u] t [b] 0 := by
  have hs : branchStep t.txid b 0 = (t.txid, b) := by
    rw [branchStep, and_one_ne_zero']; simp
  refine ⟨?_, by simp [merkleDepth], u, by simp, (t.txid, b), by simp [branchSteps, hs], h⟩
  rw [merkleRootFromBranch_cons, hs]
  show merklePair t.txid b = merkleRoot [u.txid]
  rw [merkleRoot, txid_eq_merklePair_of_encode h]

/--
For every transaction `c`, `BranchCollision [c] c [] 0` is false.
The tree and the fold have one input, the serialization of `c`, so no two different inputs exist.
So `BranchCollision` is a statement about its arguments, and it does not hold for all of them.
-/
theorem not_branchCollision_singleton (c : Transaction) : ¬ BranchCollision [c] c [] 0 := by
  have key : ∀ p, (MerkleInput [c] p ∨ BranchInput c [] 0 p) → p = Codec.encode c := by
    rintro p ((⟨t, ht, rfl⟩ | hn) | (rfl | ⟨s, hs, _⟩))
    · rw [List.mem_singleton.mp ht]
    · exact absurd hn (not_merkleNodeInput_singleton _ _)
    · rfl
    · simp [branchSteps] at hs
  rintro ⟨p, q, hp, hq, hne, _⟩
  exact hne ((key p hp).trans (key q hq).symm)

/--
For every list `ts`, transaction `t` and index, `LeafEncodesBranchStep ts t [] index` is false: the empty branch has no step.
-/
theorem not_leafEncodesBranchStep_nil (ts : List Transaction) (t : Transaction) (index : UInt32) :
    ¬ LeafEncodesBranchStep ts t [] index := by
  rintro ⟨_, _, s, hs, _⟩
  simp [branchSteps] at hs

end DogeLib.Block
