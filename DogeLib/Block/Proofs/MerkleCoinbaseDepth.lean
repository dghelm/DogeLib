module

public import DogeLib.Block.Proofs.MerkleBranchSound
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# The depth of a transaction list from a coinbase branch

`branch_sound` leaves one alternative that a client with a single branch cannot test.
In `LeafEncodesBranchStep` the branch is longer than the depth of the list.
Its 64 bytes belong to a transaction that the client does not hold.
A second branch, for the coinbase of the block at index 0, gives the client the depth.
This module states what that second branch shows.
The theorems are the targets of stage 6 of design record 0015 (section 5.5).

## The result

`branch_depth_of_coinbase` takes a list `ts` whose first transaction is a coinbase `u`.
A coinbase `c` has a branch that folds to the Merkle root of `ts` at index 0.
Then one of four statements holds:

1. The branch has the depth of `ts`, and `c` is `u`.
2. `BranchCollision`: two different inputs of the tree or of the fold have one double SHA-256 digest.
3. The branch is shorter than the depth. `EncodesInnerNode c ts` and `MerkleCoinbasePattern ts` hold.
4. The branch is longer than the depth, and `CoinbaseEncodesBranchStep u c branch` holds.

Statements 3 and 4 are conditions on digests, not collisions.
In statement 3, two digests of inputs of the tree hold the start of a coinbase, which fixes 296 bits of them.
In statement 4, the running hash of a step of the fold ends with the byte 1 and 27 zero bytes.
They are 224 bits of one digest.
The branch hash of that step starts with 5 zero bytes and 4 bytes `0xff`, and the sender of the branch can choose those bytes.
The proofs assume no property of SHA-256, and DogeLib does not assume that statement 2, 3 or 4 is false.

## The test of the client

The client holds every hash of statement 4, so it can test it.
`branchCoinbaseStep` is `true` when some step of a fold has `coinbasePattern` at bytes 4 to 40 of its 64 bytes.
`branch_depth_of_coinbase_checked` has the result `false` of that test as a hypothesis, and its conclusion has statements 1, 2 and 3.

`branch_sound_with_coinbase` joins the two branches.
The client holds a transaction `t` with a branch, and a coinbase `c` with a branch of the same length.
Both fold to one root, and the test of the coinbase fold gives `false`.
Then `t` is the transaction of `ts` at the real position of its index, or one of three statements holds.

Two are a `BranchCollision`, of the fold of `t` or of the fold of `c`.
The third is statement 3 above, for the coinbase branch.
`LeafEncodesBranchStep` and `EncodesInnerNode t ts` are not in the conclusion.

## Each alternative depends on its arguments

`not_coinbaseEncodesBranchStep_nil` and `not_merkleCoinbasePattern_nil` give small examples.
`merkleCoinbasePatternCheck` computes `MerkleCoinbasePattern` (`merkleCoinbasePatternCheck_iff`).
The known answer `merkleCoinbasePattern` of `lake test` runs it on real mainnet blocks, where it is `false`.

The module adds no definition to the specification.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction DogeLib.Serialization
open DogeLib.Cryptography.Hash

/-! ## The leaf of a branch that is longer than the depth -/

/--
For every depth and every number of leaves, the real position of index 0 is 0.
-/
theorem realPosition_zero : ∀ (d n : Nat), realPosition n d 0 = 0
  | 0, _ => rfl
  | d + 1, n => by simp [realPosition, realPosition_zero d]

/--
The leaf of a branch that is longer than the depth.

Take the hypotheses of `branch_sound`, and let the branch have more hashes than the depth `d` of `ts`.
Then `BranchCollision` holds, or a transaction `u` of `ts` has the 64 bytes of step `branch.length - d - 1` of the fold.
`u` is at the real position of the index without its low `branch.length - d` bits.
So this form of statement 4 of `branch_sound` names the step and the position.
-/
theorem branch_longer_cases (ts : List Transaction) (t : Transaction) (branch : List Hash256)
    (index : UInt32) (ne : ts ≠ [])
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root)
    (long : merkleDepth ts.length < branch.length) :
    BranchCollision ts t branch index ∨
      ∃ j s u, j + merkleDepth ts.length + 1 = branch.length ∧
        (branchSteps t.txid branch index)[j]? = some s ∧
        ts[realPosition ts.length (merkleDepth ts.length) (index.toNat / 2 ^ (j + 1))]? = some u ∧
        Codec.encode u = s.1.val ++ s.2.val := by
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
  rcases branchFold_cases_position (S := S) _ d hd hlt hS branch t.txid index
      (fun s hs => Or.inr (Or.inr ⟨s, hs, rfl⟩)) hroot with
    hc | ⟨k, hk, _⟩ | ⟨_, j, s, hj, hs, hpos⟩
  · exact Or.inl hc
  · omega
  · rw [List.length_map, List.getElem?_map] at hpos
    obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hpos
    rcases txid_eq_merklePair_cases (S := S) (Or.inl (Or.inl ⟨u, List.mem_of_getElem? hu, rfl⟩))
        (Or.inr (Or.inr ⟨s, List.mem_of_getElem? hs, rfl⟩)) hut with he | hc
    · exact Or.inr ⟨j, s, u, by omega, hs, by rw [hdepth]; exact hu, he⟩
    · exact Or.inl hc

/-! ## The coinbase branch -/

/--
The coinbase `u` has a base serialization of 64 bytes.
They are the two hashes of one step of the fold of the ID of `c` at index 0.
At index 0 the two hashes are the running hash and then the branch hash of that step.

The statement is a condition on digests, not a collision.
A coinbase has `coinbasePattern` at bytes 4 to 40 (`isCoinBase_encode_pattern`).
So the running hash ends with the byte 1 and 27 zero bytes, which are 224 bits of one digest.
The branch hash starts with 5 zero bytes and 4 bytes `0xff`.
No hypothesis gives the branch hash a preimage, so the sender of the branch can choose it.

A client holds `c` and the branch, so it can test the statement with `branchCoinbaseStep` (`not_coinbaseEncodesBranchStep_of_check`).
The statement is false for the empty branch (`not_coinbaseEncodesBranchStep_nil`).
DogeLib does not assume that it is false for all arguments.
-/
def CoinbaseEncodesBranchStep (u c : Transaction) (branch : List Hash256) : Prop :=
  u.isCoinBase = true ∧ ∃ s ∈ branchSteps c.txid branch 0, Codec.encode u = s.1.val ++ s.2.val

/--
Whether some step of `merkleRootFromBranch leaf branch index` has `coinbasePattern` at bytes 4 to 40 of its 64 bytes.

A client may call this function on the fold of its coinbase branch, and reject a branch for which it is `true`.
This test is the third obligation of a client that uses `branch_depth_of_coinbase_checked` (design record 0015, section 5.5).
The function tests every step, because the client does not know which step is at the depth of the list.
Core has no function for this test, so the definition is not in the specification.
`branchCoinbaseStep_example` gives a step with the pattern and a step without it.
-/
def branchCoinbaseStep (leaf : Hash256) (branch : List Hash256) (index : UInt32) : Bool :=
  (branchSteps leaf branch index).any fun s =>
    decide (((s.1.val ++ s.2.val).drop 4).take 37 = coinbasePattern)

/--
If `branchCoinbaseStep` is `false` on the fold of the ID of `c` at index 0, then `CoinbaseEncodesBranchStep u c branch` is false for every `u`.
A coinbase `u` with the 64 bytes of a step gives that step the pattern.
-/
theorem not_coinbaseEncodesBranchStep_of_check (u c : Transaction) (branch : List Hash256)
    (noStep : branchCoinbaseStep c.txid branch 0 = false) :
    ¬ CoinbaseEncodesBranchStep u c branch := by
  rintro ⟨hu, s, hs, he⟩
  have hp := isCoinBase_encode_pattern hu
  rw [he] at hp
  have : branchCoinbaseStep c.txid branch 0 = true :=
    List.any_eq_true.mpr ⟨s, hs, by simpa using hp⟩
  rw [noStep] at this
  cases this

/--
The depth of a list from a coinbase branch (design record 0015, section 5.5).

Let the first transaction of `ts` be a coinbase `u`.
Let `c` be a coinbase, and let the fold of its ID along `branch` with index 0 give the Merkle root of `ts`.
Then one of four statements holds:

1. The branch has `merkleDepth ts.length` hashes, and `u = c`.
2. `BranchCollision ts c branch 0`.
3. The branch is shorter than the depth. `EncodesInnerNode c ts` holds: the serialization of `c` is the 64 bytes of two nodes of the tree.
   `MerkleCoinbasePattern ts` holds: two digests of inputs of the tree hold the start of a coinbase.
4. The branch is longer than the depth, and `CoinbaseEncodesBranchStep u c branch` holds.

Statements 3 and 4 are conditions on digests, not collisions, and the theorem keeps both as conclusions.
The theorem does not say that such a list exists.
It assumes no property of SHA-256, and DogeLib does not assume that statement 2, 3 or 4 is false.
-/
@[theorem_tag property]
theorem branch_depth_of_coinbase (ts : List Transaction) (u c : Transaction)
    (branch : List Hash256) (head : ts.head? = some u) (uCoinbase : u.isCoinBase = true)
    (cCoinbase : c.isCoinBase = true)
    (root : merkleRootFromBranch c.txid branch 0 = (blockMerkleRoot ts).root) :
    (branch.length = merkleDepth ts.length ∧ u = c) ∨
      BranchCollision ts c branch 0 ∨
      (branch.length < merkleDepth ts.length ∧ EncodesInnerNode c ts ∧ MerkleCoinbasePattern ts) ∨
      (merkleDepth ts.length < branch.length ∧ CoinbaseEncodesBranchStep u c branch) := by
  have ne : ts ≠ [] := by rintro rfl; simp at head
  have h0 : ts[0]? = some u := by rw [← List.head?_eq_getElem?]; exact head
  rcases branch_sound ts c branch 0 ne root with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, _⟩
  · have : (0 : UInt32).toNat = 0 := rfl
    rw [this, realPosition_zero, h0] at h2
    exact Or.inl ⟨h1, Option.some.inj h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, encodesInnerNode_coinbase_pattern cCoinbase h2⟩))
  · rcases branch_longer_cases ts c branch 0 ne root h1 with hc | ⟨j, s, u', _, hs, hu', he⟩
    · exact Or.inr (Or.inl hc)
    · have : (0 : UInt32).toNat = 0 := rfl
      rw [this, Nat.zero_div, realPosition_zero, h0] at hu'
      cases Option.some.inj hu'
      exact Or.inr (Or.inr (Or.inr ⟨h1, uCoinbase, s, List.mem_of_getElem? hs, he⟩))

/--
The depth from a coinbase branch, with the test of the client (design record 0015, section 5.5).

Take the hypotheses of `branch_depth_of_coinbase`, and let `branchCoinbaseStep` be `false` on the fold of the coinbase.
So no step of that fold has `coinbasePattern` at bytes 4 to 40 of its 64 bytes.
Then statement 1, 2 or 3 of `branch_depth_of_coinbase` holds.
Statement 4 is false, because a coinbase `u` gives its step the pattern.
-/
@[theorem_tag property]
theorem branch_depth_of_coinbase_checked (ts : List Transaction) (u c : Transaction)
    (branch : List Hash256) (head : ts.head? = some u) (uCoinbase : u.isCoinBase = true)
    (cCoinbase : c.isCoinBase = true)
    (root : merkleRootFromBranch c.txid branch 0 = (blockMerkleRoot ts).root)
    (noStep : branchCoinbaseStep c.txid branch 0 = false) :
    (branch.length = merkleDepth ts.length ∧ u = c) ∨
      BranchCollision ts c branch 0 ∨
      (branch.length < merkleDepth ts.length ∧ EncodesInnerNode c ts ∧ MerkleCoinbasePattern ts) := by
  rcases branch_depth_of_coinbase ts u c branch head uCoinbase cCoinbase root with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h.2 (not_coinbaseEncodesBranchStep_of_check u c branch noStep)

/-! ## What the second branch adds -/

/--
`branch_sound` for a branch with the depth of the list.
Take the hypotheses of `branch_sound`, and let the branch have `merkleDepth ts.length` hashes.
Then `t` is the transaction of `ts` at the real position of the index, or `BranchCollision` holds.
The two other statements of `branch_sound` need a branch of another length.
-/
theorem branch_sound_of_length_eq_depth (ts : List Transaction) (t : Transaction)
    (branch : List Hash256) (index : UInt32) (ne : ts ≠ [])
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root)
    (depth : branch.length = merkleDepth ts.length) :
    ts[realPosition ts.length branch.length index.toNat]? = some t ∨
      BranchCollision ts t branch index := by
  rcases branch_sound ts t branch index ne root with h | h | h | h
  · exact Or.inl h.2
  · exact Or.inr h
  · omega
  · omega

/--
Soundness of a branch with a second branch for the coinbase (design record 0015, section 5.5).

Let the first transaction of `ts` be a coinbase `u`.
A client holds a coinbase `c` with `coinbaseBranch`, and a transaction `t` with `branch` and `index`.
These hypotheses hold:

- The fold of the ID of `c` along `coinbaseBranch` with index 0 gives the Merkle root of `ts`.
- `branchCoinbaseStep` is `false` on that fold.
- The fold of the ID of `t` along `branch` with `index` gives the same root.
- The two branches have the same length.

Then one of four statements holds:

1. `u = c`, and `t` is the transaction of `ts` at `realPosition ts.length branch.length index.toNat`.
2. `BranchCollision ts t branch index`.
3. `BranchCollision ts c coinbaseBranch 0`.
4. The coinbase branch is shorter than the depth, and `EncodesInnerNode c ts` and `MerkleCoinbasePattern ts` hold.

The conclusion has no `LeafEncodesBranchStep` and no `EncodesInnerNode t ts`.
Statement 4 stays: it is a condition on two digests of the tree, and the client cannot test the tree.
The real position is the index only up to odd duplication, and the theorem has no bound on the index (`branch_position_exact`).
The theorem does not say that such a list exists, and it assumes no property of SHA-256.
-/
@[theorem_tag property]
theorem branch_sound_with_coinbase (ts : List Transaction) (u c t : Transaction)
    (coinbaseBranch branch : List Hash256) (index : UInt32)
    (head : ts.head? = some u) (uCoinbase : u.isCoinBase = true) (cCoinbase : c.isCoinBase = true)
    (coinbaseRoot : merkleRootFromBranch c.txid coinbaseBranch 0 = (blockMerkleRoot ts).root)
    (noStep : branchCoinbaseStep c.txid coinbaseBranch 0 = false)
    (root : merkleRootFromBranch t.txid branch index = (blockMerkleRoot ts).root)
    (length : branch.length = coinbaseBranch.length) :
    (u = c ∧ ts[realPosition ts.length branch.length index.toNat]? = some t) ∨
      BranchCollision ts t branch index ∨
      BranchCollision ts c coinbaseBranch 0 ∨
      (coinbaseBranch.length < merkleDepth ts.length ∧ EncodesInnerNode c ts ∧
        MerkleCoinbasePattern ts) := by
  have ne : ts ≠ [] := by rintro rfl; simp at head
  rcases branch_depth_of_coinbase_checked ts u c coinbaseBranch head uCoinbase cCoinbase
      coinbaseRoot noStep with ⟨h1, h2⟩ | h | h
  · rcases branch_sound_of_length_eq_depth ts t branch index ne root (length.trans h1) with h | h
    · exact Or.inl ⟨h2, h⟩
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The alternatives depend on their arguments -/

/--
For all transactions `u` and `c`, `CoinbaseEncodesBranchStep u c []` is false: the empty branch has no step.
-/
theorem not_coinbaseEncodesBranchStep_nil (u c : Transaction) :
    ¬ CoinbaseEncodesBranchStep u c [] := by
  rintro ⟨_, s, hs, _⟩
  simp [branchSteps] at hs

/--
A hash for `branchCoinbaseStep_example`: 4 zero bytes, the byte 1 and 27 zero bytes. No digest is computed for it.
-/
def exampleRunning : Hash256 := ⟨List.replicate 4 0 ++ 1 :: List.replicate 27 0, by decide⟩
/--
A hash for `branchCoinbaseStep_example`: 5 zero bytes, 4 bytes `0xff` and 23 zero bytes. No digest is computed for it.
-/
def exampleBranchHash : Hash256 :=
  ⟨List.replicate 5 0 ++ List.replicate 4 0xff ++ List.replicate 23 0, by decide⟩

/--
The test `branchCoinbaseStep` on two fixed steps, by kernel evaluation.
The step of `exampleRunning` and `exampleBranchHash` has `coinbasePattern` at bytes 4 to 40, and the test is `true`.
The step of `exampleRunning` and the zero hash does not have it, and the test is `false`.
The two hashes are fixed bytes, not digests of known inputs.
-/
theorem branchCoinbaseStep_example :
    branchCoinbaseStep exampleRunning [exampleBranchHash] 0 = true ∧
      branchCoinbaseStep exampleRunning [Hash256.zero] 0 = false := by
  decide

/-! ## The coinbase pattern as a computed test -/

/--
`merklePair l r` for each two entries `l` and `r` of one level, also for two entries that the tree does not pair.
-/
def merkleLevelPairDigests (xs : List Hash256) : List Hash256 :=
  xs.flatMap fun l => xs.map fun r => merklePair l r

/--
The digest of each `MerkleNodeInput` of a hash list: `merkleLevelPairDigests` of each level with at least two entries.
The first argument bounds the number of levels, and the length of the list is enough (`mem_merkleNodeDigests_complete`).
-/
def merkleNodeDigests : Nat → List Hash256 → List Hash256
  | 0, _ => []
  | f + 1, xs =>
    if 2 ≤ xs.length then merkleLevelPairDigests xs ++ merkleNodeDigests f (merkleLevel xs) else []

/--
The digest of each `MerkleInput` of the tree over `ts` (`mem_merkleInputDigests`).
They are the transaction IDs, and `merklePair` of each two nodes of each level below the root.
-/
def merkleInputDigests (ts : List Transaction) : List Hash256 :=
  ts.map Transaction.txid ++ merkleNodeDigests ts.length (ts.map Transaction.txid)

/--
`MerkleCoinbasePattern ts` as a computed test (`merkleCoinbasePatternCheck_iff`).
Some digest of an input of the tree ends with the byte 1 and 27 zero bytes after its first 4 bytes.
Some digest of an input starts with 5 zero bytes and 4 bytes `0xff`.
The test computes about `4 * n * n / 3` digests for `n` transactions.
-/
def merkleCoinbasePatternCheck (ts : List Transaction) : Bool :=
  (merkleInputDigests ts).any (fun d => decide (d.val.drop 4 = 1 :: List.replicate 27 0)) &&
    (merkleInputDigests ts).any
      (fun d => decide (d.val.take 9 = List.replicate 5 0 ++ List.replicate 4 0xff))

/--
For two hashes `a` and `b`, the 64 bytes `a ++ b` have `coinbasePattern` at bytes 4 to 40 exactly when two conditions hold.
Bytes 4 to 31 of `a` are the byte 1 and 27 zero bytes.
Bytes 0 to 8 of `b` are 5 zero bytes and 4 bytes `0xff`.
-/
theorem coinbasePattern_split (a b : Hash256) :
    ((a.val ++ b.val).drop 4).take 37 = coinbasePattern ↔
      a.val.drop 4 = 1 :: List.replicate 27 0 ∧
        b.val.take 9 = List.replicate 5 0 ++ List.replicate 4 0xff := by
  have ha : a.val.length = 32 := a.property
  have hb : b.val.length = 32 := b.property
  have e1 : ((a.val ++ b.val).drop 4).take 37 = a.val.drop 4 ++ b.val.take 9 := by
    rw [List.drop_append_of_le_length (by omega), List.take_append]
    have : (a.val.drop 4).length = 28 := by simp [ha]
    rw [List.take_of_length_le (by omega), this]
  have e2 : coinbasePattern =
      (1 :: List.replicate 27 0) ++ (List.replicate 5 0 ++ List.replicate 4 0xff) := by decide
  rw [e1, e2]
  constructor
  · intro h
    exact List.append_inj h (by simp [ha])
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/--
Each entry of `merkleNodeDigests f xs` is `merklePair l r` for two entries `l` and `r` of a level of `xs` with at least two entries.
-/
theorem mem_merkleNodeDigests_sound : ∀ (f : Nat) (xs : List Hash256) (d : Hash256),
    d ∈ merkleNodeDigests f xs →
    ∃ k l r, 2 ≤ (merkleLevels k xs).length ∧ l ∈ merkleLevels k xs ∧ r ∈ merkleLevels k xs ∧
      d = merklePair l r
  | 0, _, _, h => by simp [merkleNodeDigests] at h
  | f + 1, xs, d, h => by
    rw [merkleNodeDigests] at h
    split at h
    · rename_i h2
      rcases List.mem_append.mp h with h | h
      · simp only [merkleLevelPairDigests, List.mem_flatMap, List.mem_map] at h
        obtain ⟨l, hl, r, hr, rfl⟩ := h
        exact ⟨0, l, r, h2, hl, hr, rfl⟩
      · obtain ⟨k, l, r, hk, hl, hr, rfl⟩ := mem_merkleNodeDigests_sound f _ d h
        exact ⟨k + 1, l, r, hk, hl, hr, rfl⟩
    · simp at h

/--
Let level `k` of `xs` have at least two entries, and let `f` be at least the length of `xs`.
Then `merklePair l r` is in `merkleNodeDigests f xs` for all entries `l` and `r` of that level.
-/
theorem mem_merkleNodeDigests_complete : ∀ (k f : Nat) (xs : List Hash256) (l r : Hash256),
    xs.length ≤ f → 2 ≤ (merkleLevels k xs).length → l ∈ merkleLevels k xs →
    r ∈ merkleLevels k xs → merklePair l r ∈ merkleNodeDigests f xs
  | 0, f, xs, l, r, hf, h2, hl, hr => by
    simp only [merkleLevels] at h2 hl hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [merkleNodeDigests, h2, ↓reduceIte]
    refine List.mem_append_left _ ?_
    simp only [merkleLevelPairDigests, List.mem_flatMap, List.mem_map]
    exact ⟨l, hl, r, hr, rfl⟩
  | k + 1, f, xs, l, r, hf, h2, hl, hr => by
    have h0 : 2 ≤ xs.length := merkleLevels_two_le h2 0 (Nat.zero_le _)
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [merkleNodeDigests, h0, ↓reduceIte]
    refine List.mem_append_right _ ?_
    refine mem_merkleNodeDigests_complete k f (merkleLevel xs) l r ?_ h2 hl hr
    rw [merkleLevel_length_eq]
    omega

/--
A hash is in `merkleInputDigests ts` exactly when it is the double SHA-256 digest of a `MerkleInput` of `ts`.
-/
theorem mem_merkleInputDigests (ts : List Transaction) (d : Hash256) :
    d ∈ merkleInputDigests ts ↔
      ∃ p, MerkleInput ts p ∧ d.val = (Sha256d.hash p.toByteArray).toList := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact ⟨Codec.encode t, Or.inl ⟨t, ht, rfl⟩, t.txid_val⟩
    · obtain ⟨k, l, r, h2, hl, hr, rfl⟩ := mem_merkleNodeDigests_sound _ _ d h
      exact ⟨l.val ++ r.val, Or.inr ⟨k, l, r, h2, hl, hr, rfl⟩, merklePair_val l r⟩
  · rintro ⟨p, (⟨t, ht, rfl⟩ | ⟨k, l, r, h2, hl, hr, rfl⟩), hd⟩
    · have : d = t.txid := Subtype.ext (hd.trans t.txid_val.symm)
      rw [this]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    · have : d = merklePair l r := Subtype.ext (hd.trans (merklePair_val l r).symm)
      rw [this]
      exact List.mem_append_right _
        (mem_merkleNodeDigests_complete k _ _ l r (by simp) h2 hl hr)

/--
For every list `ts`, `merkleCoinbasePatternCheck ts` is `true` exactly when `MerkleCoinbasePattern ts` holds.
So the result `false` of the compiled test shows that `MerkleCoinbasePattern` is false for that list, with the trust of compiled evaluation (B1).
-/
theorem merkleCoinbasePatternCheck_iff (ts : List Transaction) :
    merkleCoinbasePatternCheck ts = true ↔ MerkleCoinbasePattern ts := by
  simp only [merkleCoinbasePatternCheck, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    obtain ⟨p, hp, hpa⟩ := (mem_merkleInputDigests ts a).mp ha
    obtain ⟨q, hq, hqb⟩ := (mem_merkleInputDigests ts b).mp hb
    refine ⟨p, q, hp, hq, ?_⟩
    rw [← hpa, ← hqb]
    exact (coinbasePattern_split a b).mpr ⟨ha', hb'⟩
  · rintro ⟨p, q, hp, hq, h⟩
    have size : ∀ x : List UInt8, (Sha256d.hash x.toByteArray).toList.length = 32 := by
      intro x
      rw [ByteArray.toList_eq_data_toList]
      simp [Sha256d.size_hash x.toByteArray]
    let a : Hash256 := ⟨(Sha256d.hash p.toByteArray).toList, size p⟩
    let b : Hash256 := ⟨(Sha256d.hash q.toByteArray).toList, size q⟩
    have hs := (coinbasePattern_split a b).mp h
    exact ⟨⟨a, (mem_merkleInputDigests ts a).mpr ⟨p, hp, rfl⟩, hs.1⟩,
      ⟨b, (mem_merkleInputDigests ts b).mpr ⟨q, hq, rfl⟩, hs.2⟩⟩

/--
`MerkleCoinbasePattern []` is false: the tree over the empty list has no input.
The known answer `merkleCoinbasePattern` of `lake test` shows the same on real mainnet blocks, through the compiled test.
So `MerkleCoinbasePattern` is a statement about its list, and it does not hold for all lists.
-/
theorem not_merkleCoinbasePattern_nil : ¬ MerkleCoinbasePattern [] := by
  rw [← merkleCoinbasePatternCheck_iff]
  decide

end DogeLib.Block
