module

public import DogeLib.Block.Proofs.MerkleBranchSound
public import DogeLib.Block.Proofs.PartialMerkleTree
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Properties of the partial Merkle tree: the builder and the extractor

The theorems are the four targets of stage 7 of design record 0015 (section 5.6, with its amendment 16.1).
They are about `PartialMerkleTree.build` and `PartialMerkleTree.extractMatches`, the models of Core's constructor of `CPartialMerkleTree` and of `ExtractMatches` (D120 and D121).

- `extractMatches_build`: the extraction of a built tree returns the Merkle root of the list and the matched IDs with their positions.
  The list has at most 16,666 IDs, and `expandsEqualChildren` is false.
- `extractMatches_build_rejects`: the extraction of a built tree fails with `tooManyTransactions` above 16,666 IDs.
  Within that number it fails with `equalChildren` when `expandsEqualChildren` is true.
- `extractMatches_of_build` gives the three results in one statement, so the two targets cover every tree of the builder.
- `extractMatches_empty`: a tree with the count 0 fails with `noTransactions`.
- `extractMatches_branch`: each match of a successful extraction has a position below the count, and a branch of the height of the tree that folds to the returned root.
  It holds for every tree, from any sender.

The companions are steps of these proofs that a consumer can also use:

- `lt_treeWidth_iff`, `treeWidth_succ` and `treeHeight_spec`: the width and the height in closed form.
- `treeHeight_eq_merkleDepth`: the height is `merkleDepth` of the count, the depth that `branch_sound` reads.
- `calcHash_root`: the hash of the root node of a nonempty list is its Merkle root.
- `extractWalk_buildWalk`: the walk of the extractor on the bits and hashes that the builder made for one node.

`expandsEqualChildren` and `matchedPairs` are definitions of this module, because Core has no such function.
`expandsEqualChildren` is the condition of section 5.6: some node that the walk of the builder expands has a right child that equals its left child.
It is a Boolean of the list and the mask.

## Limits

- The first two targets are about trees of the builder. A tree from another sender has no builder, and only `extractMatches_branch` covers it.
- `extractMatches_branch` gives a branch to the returned root. It does not show that the root is the Merkle root of a header, or that a block with that root exists.
  `branch_sound` then gives membership in a transaction list with that root, apart from its alternatives.
- The count of a tree is the claim of its sender, so the height of the tree and the length of the branch are that claim.
- No theorem has a hypothesis about the hash. Equal children are a condition on computed hashes, not a collision.
- The theorems are about DogeLib's definitions. Source review and the comparison with Core connect them to Core's code.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Serialization
open DogeLib.Transaction

/-! ## Width and height -/

/-- For every count, height and position, the position is below the width of the level exactly when its first leaf is below the count. -/
theorem lt_treeWidth_iff (count height pos : Nat) : pos < treeWidth count height ↔ pos * 2 ^ height < count := by
  have pow := Nat.two_pow_pos height
  unfold treeWidth
  rw [Nat.shiftRight_eq_div_pow, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le pow, Nat.succ_mul]
  omega

/-- For every count and height, the width of the level is at most 1 exactly when the count is at most `2 ^ height`. -/
theorem treeWidth_le_one_iff (count height : Nat) : treeWidth count height ≤ 1 ↔ count ≤ 2 ^ height := by
  have h := lt_treeWidth_iff count height 1
  omega

/-- The height loop from `height` stops at the least height from there whose width is at most 1, with enough fuel. -/
private theorem treeHeightFrom_spec (count : Nat) : ∀ (fuel height : Nat), count ≤ 2 ^ (height + fuel) →
    (∀ k, k < height → 2 ^ k < count) →
    count ≤ 2 ^ treeHeightFrom count fuel height ∧ ∀ k, k < treeHeightFrom count fuel height → 2 ^ k < count
  | 0, height, enough, below => by simpa [treeHeightFrom] using ⟨enough, below⟩
  | fuel + 1, height, enough, below => by
    unfold treeHeightFrom
    split
    · next wide =>
      have more : 2 ^ height < count := by
        have := treeWidth_le_one_iff count height
        omega
      refine treeHeightFrom_spec count fuel (height + 1) (by rw [show height + 1 + fuel = height + (fuel + 1) by omega]; exact enough) ?_
      intro k lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | rfl
      · exact below k lt'
      · exact more
    · next narrow =>
      exact ⟨(treeWidth_le_one_iff count height).mp (by omega), below⟩

/-- For every count, the count is at most `2 ^ treeHeight count`, and no smaller height has that property. -/
theorem treeHeight_spec (count : Nat) :
    count ≤ 2 ^ treeHeight count ∧ ∀ k, k < treeHeight count → 2 ^ k < count := by
  apply treeHeightFrom_spec count count 0
  · rw [Nat.zero_add]; exact Nat.le_of_lt Nat.lt_two_pow_self
  · intro k lt; omega

/--
For every count, the height of the tree is `merkleDepth` of the count: the least `d` with `count ≤ 2 ^ d`.
So a branch of the height of a partial Merkle tree has the length that `branch_sound` reads as the depth of a list of that count.
-/
theorem treeHeight_eq_merkleDepth (count : Nat) : treeHeight count = merkleDepth count := by
  obtain ⟨le, least⟩ := treeHeight_spec count
  have upper : merkleDepth count ≤ treeHeight count := (merkleDepth_le_iff count _).mpr le
  have fits : count ≤ 2 ^ merkleDepth count := (merkleDepth_le_iff count _).mp (Nat.le_refl _)
  rcases Nat.lt_or_ge (merkleDepth count) (treeHeight count) with lt | ge
  · have := least _ lt; omega
  · omega

/-! ## The hash of a node and the Merkle root -/

/-- For every count and height, the width at `height + 1` is the width at `height` of the next level, which has `(count + 1) / 2` nodes. -/
theorem treeWidth_succ (count height : Nat) :
    treeWidth count (height + 1) = treeWidth ((count + 1) / 2) height := by
  have key : ∀ p, p < treeWidth count (height + 1) ↔ p < treeWidth ((count + 1) / 2) height := by
    intro p
    rw [lt_treeWidth_iff, lt_treeWidth_iff, Nat.pow_succ, ← Nat.mul_assoc]
    omega
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro lt
    exact Nat.lt_irrefl _ ((key _).mp lt)
  · apply Nat.le_of_not_lt
    intro lt
    exact Nat.lt_irrefl _ ((key _).mpr lt)

/-- The width at height 0 is the count. -/
theorem treeWidth_zero (count : Nat) : treeWidth count 0 = count := by
  simp [treeWidth]

/-- The entry `p` of the next level is the pair of the entries `2 * p` and `2 * p + 1`.
At the end of an odd level it is the pair of the entry `2 * p` with itself. -/
private theorem merkleLevel_getD : ∀ (xs : List Hash256) (p : Nat), 2 * p < xs.length →
    (merkleLevel xs).getD p Hash256.zero =
      merklePair (xs.getD (2 * p) Hash256.zero)
        (if 2 * p + 1 < xs.length then xs.getD (2 * p + 1) Hash256.zero else xs.getD (2 * p) Hash256.zero)
  | [], p, lt => by simp at lt
  | [a], p, lt => by
    have : p = 0 := by simp at lt; omega
    subst this; simp [merkleLevel]
  | a :: b :: rest, 0, _ => by simp [merkleLevel]
  | a :: b :: rest, p + 1, lt => by
    have lt' : 2 * p < rest.length := by simp at lt; omega
    have ih := merkleLevel_getD rest p lt'
    have e1 : 2 * (p + 1) = 2 * p + 1 + 1 := by omega
    simp only [merkleLevel, List.getD_cons_succ, ih, e1, List.length_cons]
    congr 1
    split <;> split <;> first | rfl | omega

/--
Take a list, a height and a position whose node exists.
The hash of the node at `height + 1` is the hash of the node at `height` of the next level.
The next level is `merkleLevel` of the list.
-/
theorem calcHash_merkleLevel (xs : List Hash256) : ∀ (height pos : Nat), pos * 2 ^ (height + 1) < xs.length →
    calcHash xs (height + 1) pos = calcHash (merkleLevel xs) height pos
  | 0, pos, exists_ => by
    have lt : 2 * pos < xs.length := by simpa [Nat.mul_comm] using exists_
    simp only [calcHash, treeWidth_zero, merkleLevel_getD xs pos lt]
  | height + 1, pos, exists_ => by
    have pow : 2 ^ (height + 1 + 1) = 2 * 2 ^ (height + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have left : 2 * pos * 2 ^ (height + 1) < xs.length := by
      rw [pow, ← Nat.mul_assoc, Nat.mul_comm pos 2] at exists_; exact exists_
    have ihLeft := calcHash_merkleLevel xs height (2 * pos) left
    have width : treeWidth xs.length (height + 1) = treeWidth (merkleLevel xs).length height := by
      rw [treeWidth_succ, merkleLevel_length_eq]
    show merklePair (calcHash xs (height + 1) (2 * pos))
        (if 2 * pos + 1 < treeWidth xs.length (height + 1) then calcHash xs (height + 1) (2 * pos + 1)
          else calcHash xs (height + 1) (2 * pos)) =
      merklePair (calcHash (merkleLevel xs) height (2 * pos))
        (if 2 * pos + 1 < treeWidth (merkleLevel xs).length height then
          calcHash (merkleLevel xs) height (2 * pos + 1) else calcHash (merkleLevel xs) height (2 * pos))
    rw [ihLeft, width]
    split
    · next right =>
      rw [← width, lt_treeWidth_iff] at right
      rw [calcHash_merkleLevel xs height (2 * pos + 1) right]
    · rfl

/--
For every nonempty list of transaction IDs, the hash of the root node is the Merkle root of the list.
The root node is at the height `treeHeight` of the length and at position 0.
-/
theorem calcHash_root (txids : List Hash256) (nonEmpty : txids ≠ []) :
    calcHash txids (treeHeight txids.length) 0 = (computeMerkleRoot txids).root := by
  show _ = merkleRoot txids
  rw [treeHeight_eq_merkleDepth]
  generalize size : txids.length = n
  induction n using Nat.strongRecOn generalizing txids with
  | _ n ih =>
    match txids, nonEmpty with
    | [a], _ =>
      subst size
      simp [merkleDepth, calcHash, merkleRoot]
    | a :: b :: rest, _ =>
      have two : 2 ≤ (a :: b :: rest).length := by simp
      have depth : merkleDepth n = merkleDepth ((n + 1) / 2) + 1 := by
        rw [merkleDepth]; simp only [show ¬ n ≤ 1 by omega, ite_false]
      have level : (merkleLevel (a :: b :: rest)).length = (n + 1) / 2 := by
        rw [merkleLevel_length_eq, size]
      rw [depth, calcHash_merkleLevel _ _ 0 (by simp), merkleRoot_eq_merkleLevel _ two]
      exact ih ((n + 1) / 2) (by omega) (merkleLevel (a :: b :: rest)) (by simp [merkleLevel]) level

/-! ## The matches and the equal children of a built tree -/

/-- The position of the left child at the height below has the first leaf of the node. -/
private theorem left_start (pos height : Nat) : 2 * pos * 2 ^ height = pos * 2 ^ (height + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm 2 pos, Nat.mul_assoc, Nat.mul_comm 2]

/-- The first leaf of the right child is `2 ^ height` after the first leaf of the node. -/
private theorem right_start (pos height : Nat) :
    (2 * pos + 1) * 2 ^ height = pos * 2 ^ (height + 1) + 2 ^ height := by
  rw [Nat.add_mul, left_start, Nat.one_mul]

/-- The leaves of the right child end where the leaves of the node end. -/
private theorem right_end (pos height : Nat) :
    (2 * pos + 1 + 1) * 2 ^ height = pos * 2 ^ (height + 1) + 2 ^ height + 2 ^ height := by
  rw [Nat.add_mul, right_start, Nat.one_mul]

/-- The leaves of the node end `2 * 2 ^ height` after its first leaf. -/
private theorem node_end (pos height : Nat) :
    (pos + 1) * 2 ^ (height + 1) = pos * 2 ^ (height + 1) + 2 ^ height + 2 ^ height := by
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]
  omega

/-- The number of leaves of a list of `count` leaves below the node at `height` and `pos`. -/
def leavesBelow (count height pos : Nat) : Nat :=
  min ((pos + 1) * 2 ^ height) count - pos * 2 ^ height

/-- The leaves below a node are the leaves below its two children. -/
theorem leavesBelow_succ (count height pos : Nat) :
    leavesBelow count (height + 1) pos =
      leavesBelow count height (2 * pos) + leavesBelow count height (2 * pos + 1) := by
  simp only [leavesBelow, left_start, right_start, right_end, node_end]
  omega

/--
Each transaction ID from position `start` on, for `len` positions, that the mask selects, with its position.
An entry that the mask lacks counts as clear, and a position outside the list gives the null hash.
-/
def matchedRange (txids : List Hash256) (mask : List Bool) (start len : Nat) : List (Hash256 × UInt32) :=
  (List.range len).filterMap fun k =>
    if mask.getD (start + k) false then some (txids.getD (start + k) Hash256.zero, UInt32.ofNat (start + k))
    else none

/--
The matches that the extraction of a built tree returns.
They are the transaction IDs that the mask selects, each with its position, in the order of the list.
-/
def matchedPairs (txids : List Hash256) (mask : List Bool) : List (Hash256 × UInt32) :=
  matchedRange txids mask 0 txids.length

/-- The matches of a range are the matches of its two parts. -/
theorem matchedRange_add (txids : List Hash256) (mask : List Bool) (start a b : Nat) :
    matchedRange txids mask start (a + b) =
      matchedRange txids mask start a ++ matchedRange txids mask (start + a) b := by
  simp [matchedRange, List.range_add, List.filterMap_append, List.filterMap_map, Function.comp_def, Nat.add_assoc]

/-- A range of one position has that position as its match, if the mask selects it. -/
theorem matchedRange_one (txids : List Hash256) (mask : List Bool) (start : Nat) :
    matchedRange txids mask start 1 =
      if mask.getD start false then [(txids.getD start Hash256.zero, UInt32.ofNat start)] else [] := by
  show (List.range 1).filterMap _ = _
  rw [show List.range 1 = [0] from rfl]
  simp only [List.filterMap_cons, List.filterMap_nil, Nat.add_zero]
  cases mask.getD start false <;> simp

/-- A range in which the mask selects no position has no match. -/
theorem matchedRange_eq_nil (txids : List Hash256) (mask : List Bool) (start len : Nat)
    (none : ((List.range len).any fun k => mask.getD (start + k) false) = false) :
    matchedRange txids mask start len = [] := by
  rw [List.any_eq_false] at none
  simp only [matchedRange, List.filterMap_eq_nil_iff]
  intro k mem
  have clear : mask.getD (start + k) false = false := by simpa using none k mem
  simp only [clear, Bool.false_eq_true, ↓reduceIte]

/--
Whether the walk of `buildWalk` from the node at `height` and `pos` expands a node with a right child whose two children have one hash.
The definition follows the recursion of `buildWalk`: it reads the children of a node only when the flag bit of the node is set.
-/
def expandsEqualChildrenAt (txids : List Hash256) (mask : List Bool) : Nat → Nat → Bool
  | 0, _ => false
  | height + 1, pos =>
    parentOfMatch txids.length mask (height + 1) pos &&
      ((2 * pos + 1 < treeWidth txids.length height &&
          (decide (calcHash txids height (2 * pos) = calcHash txids height (2 * pos + 1)) ||
            expandsEqualChildrenAt txids mask height (2 * pos + 1))) ||
        expandsEqualChildrenAt txids mask height (2 * pos))

/--
Whether the builder expands a node with a right child whose two children have one hash, from the root of the tree of the list.
Core's builder does not test this, and Core's extractor rejects such a tree (D120, lines 119 to 125).
The value is a Boolean of the list and the mask, so a caller can compute it.
-/
def expandsEqualChildren (txids : List Hash256) (mask : List Bool) : Bool :=
  expandsEqualChildrenAt txids mask (treeHeight txids.length) 0

/-- The flag bit of a node is whether the mask selects one of the leaves below it. -/
theorem parentOfMatch_eq (count : Nat) (mask : List Bool) (height pos : Nat) :
    parentOfMatch count mask height pos =
      (List.range (leavesBelow count height pos)).any fun k => mask.getD (pos * 2 ^ height + k) false := rfl

/-- The walk of a node adds at least as many flag bits as hashes. -/
theorem buildWalk_hashes_le_bits (txids : List Hash256) (mask : List Bool) : ∀ (height pos : Nat),
    (buildWalk txids mask height pos).2.length ≤ (buildWalk txids mask height pos).1.length
  | 0, pos => by simp [buildWalk]
  | height + 1, pos => by
    have left := buildWalk_hashes_le_bits txids mask height (2 * pos)
    have right := buildWalk_hashes_le_bits txids mask height (2 * pos + 1)
    unfold buildWalk
    split
    · split
      · simp only [List.length_cons, List.length_append]; omega
      · simp only [List.length_cons]; omega
    · simp

/-- The walk of a node that exists adds at most one hash for each leaf below the node. -/
theorem buildWalk_hashes_le_leaves (txids : List Hash256) (mask : List Bool) : ∀ (height pos : Nat),
    pos * 2 ^ height < txids.length →
    (buildWalk txids mask height pos).2.length ≤ leavesBelow txids.length height pos
  | 0, pos, exists_ => by
    simp only [Nat.pow_zero, Nat.mul_one] at exists_
    simp [buildWalk, leavesBelow]; omega
  | height + 1, pos, exists_ => by
    have one : 1 ≤ leavesBelow txids.length (height + 1) pos := by
      have := Nat.two_pow_pos height
      simp only [leavesBelow, node_end]; omega
    have split := leavesBelow_succ txids.length height pos
    have left := buildWalk_hashes_le_leaves txids mask height (2 * pos) (by rw [left_start]; exact exists_)
    unfold buildWalk
    split
    · split
      · next right =>
        have rightLe := buildWalk_hashes_le_leaves txids mask height (2 * pos + 1)
          ((lt_treeWidth_iff _ _ _).mp right)
        simp only [List.length_append]; omega
      · simp only; omega
    · simpa using one

/-! ## The extraction of a built tree -/

/--
The walk of the extractor on the flag bits and the hashes that the builder made for one node, each followed by any other entries.

Take a node that exists: its first leaf is below the number of transaction IDs.
Let `expandsEqualChildrenAt` be true: at or below that node, the builder expands a node with a right child whose two children have one hash.
Then the walk fails with `equalChildren`.
Otherwise it returns the hash of the node, the matches below the node in order, and the other entries unread.
-/
theorem extractWalk_buildWalk (txids : List Hash256) (mask : List Bool) :
    ∀ (height pos : Nat) (restBits : List Bool) (restHashes : List Hash256),
      pos * 2 ^ height < txids.length →
      extractWalk txids.length height pos ((buildWalk txids mask height pos).1 ++ restBits)
          ((buildWalk txids mask height pos).2 ++ restHashes) =
        if expandsEqualChildrenAt txids mask height pos then .error .equalChildren
        else .ok (calcHash txids height pos,
          matchedRange txids mask (pos * 2 ^ height) (leavesBelow txids.length height pos),
          restBits, restHashes)
  | 0, pos, restBits, restHashes, exists_ => by
    have lt : pos < txids.length := by simpa using exists_
    have one : leavesBelow txids.length 0 pos = 1 := by simp [leavesBelow]; omega
    rw [extractWalk.eq_def]
    simp only [buildWalk, List.singleton_append, expandsEqualChildrenAt, Bool.false_eq_true, ↓reduceIte,
      parentOfMatch_eq, one, Nat.pow_zero, Nat.mul_one, matchedRange_one, calcHash]
    rw [show List.range 1 = [0] from rfl]
    simp
  | height + 1, pos, restBits, restHashes, exists_ => by
    have leftExists : 2 * pos * 2 ^ height < txids.length := by rw [left_start]; exact exists_
    have ihLeft := extractWalk_buildWalk txids mask height (2 * pos)
    have split := leavesBelow_succ txids.length height pos
    rw [extractWalk.eq_def]
    cases parent : parentOfMatch txids.length mask (height + 1) pos with
    | false =>
      have none := matchedRange_eq_nil txids mask (pos * 2 ^ (height + 1))
        (leavesBelow txids.length (height + 1) pos) (by rw [← parentOfMatch_eq]; exact parent)
      simp [buildWalk, expandsEqualChildrenAt, parent, none]
    | true =>
      by_cases right : 2 * pos + 1 < treeWidth txids.length height
      · have rightExists := (lt_treeWidth_iff _ _ _).mp right
        have ihRight := extractWalk_buildWalk txids mask height (2 * pos + 1)
        have matched := matchedRange_add txids mask (pos * 2 ^ (height + 1))
          (leavesBelow txids.length height (2 * pos)) (leavesBelow txids.length height (2 * pos + 1))
        have start : pos * 2 ^ (height + 1) + leavesBelow txids.length height (2 * pos) =
            (2 * pos + 1) * 2 ^ height := by
          have e1 := left_start pos height
          have e2 := right_start pos height
          have pow := Nat.two_pow_pos height
          simp only [leavesBelow]
          rw [← e1] at e2 ⊢
          generalize 2 * pos * 2 ^ height = first at e2 ⊢
          generalize (2 * pos + 1) * 2 ^ height = second at e2 rightExists ⊢
          omega
        rw [← split, start] at matched
        simp only [buildWalk, parent, right, ↓reduceIte, List.cons_append, List.append_assoc,
          expandsEqualChildrenAt, Bool.true_and, decide_true]
        rw [ihLeft _ _ leftExists]
        cases expandsEqualChildrenAt txids mask height (2 * pos) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          rw [ihRight _ _ rightExists]
          cases expandsEqualChildrenAt txids mask height (2 * pos + 1) with
          | true => simp
          | false =>
            by_cases equal : calcHash txids height (2 * pos) = calcHash txids height (2 * pos + 1)
            · simp [equal]
            · have notEqual : ¬ calcHash txids height (2 * pos + 1) = calcHash txids height (2 * pos) :=
                fun h => equal h.symm
              simp [equal, notEqual, calcHash, right, left_start]
              exact matched.symm
      · have rightNone : leavesBelow txids.length height (2 * pos + 1) = 0 := by
          have none : ¬ (2 * pos + 1) * 2 ^ height < txids.length :=
            fun lt => right ((lt_treeWidth_iff _ _ _).mpr lt)
          simp only [leavesBelow]
          generalize (2 * pos + 1) * 2 ^ height = first at none ⊢
          omega
        simp only [buildWalk, parent, right, ↓reduceIte, List.cons_append, expandsEqualChildrenAt,
          Bool.true_and, Bool.false_and, Bool.false_or, decide_false]
        rw [ihLeft _ _ leftExists]
        cases expandsEqualChildrenAt txids mask height (2 * pos) with
        | true => simp
        | false => simp [calcHash, right, split, rightNone, left_start]

/-- The root node of a nonempty list exists, and every leaf of the list is below it. -/
private theorem leavesBelow_root (count : Nat) : leavesBelow count (treeHeight count) 0 = count := by
  have := (treeHeight_spec count).1
  simp only [leavesBelow, Nat.zero_add, Nat.one_mul, Nat.zero_mul]
  omega

/--
The extraction of a built tree, for each of its three results.

Let `PartialMerkleTree.build` return the tree `t` for the transaction IDs `txids` and a mask.
So the list is not empty, it has at most 2^30 IDs, and the mask has an entry for each ID.

- With more than `maxBlockBaseSize / 60` IDs, which is 16,666, the extraction fails with `tooManyTransactions`.
- Otherwise, if `expandsEqualChildren` is true, it fails with `equalChildren`.
- Otherwise it returns the Merkle root of the list and `matchedPairs`.
-/
theorem extractMatches_of_build (txids : List Hash256) (mask : List Bool) (t : PartialMerkleTree)
    (built : PartialMerkleTree.build txids mask = .ok t) :
    t.extractMatches =
      if maxBlockBaseSize / 60 < txids.length then .error .tooManyTransactions
      else if expandsEqualChildren txids mask then .error .equalChildren
      else .ok ⟨(computeMerkleRoot txids).root, matchedPairs txids mask⟩ := by
  obtain ⟨nonEmpty, _, count⟩ := PartialMerkleTree.build_count txids mask t built
  have positive : 0 < txids.length := List.length_pos_iff.mpr nonEmpty
  have fields : t.hashes = (buildWalk txids mask (treeHeight txids.length) 0).2 ∧
      t.bits = (buildWalk txids mask (treeHeight txids.length) 0).1 := by
    unfold PartialMerkleTree.build at built
    split at built
    · cases built
    · split at built
      · cases built
      · split at built
        · cases built
        · simp only [Except.ok.injEq] at built
          subst built
          exact ⟨rfl, rfl⟩
  have rootExists : 0 * 2 ^ treeHeight txids.length < txids.length := by omega
  have hashes := buildWalk_hashes_le_leaves txids mask (treeHeight txids.length) 0 rootExists
  rw [leavesBelow_root] at hashes
  have bits := buildWalk_hashes_le_bits txids mask (treeHeight txids.length) 0
  have walk := extractWalk_buildWalk txids mask (treeHeight txids.length) 0 [] [] rootExists
  simp only [List.append_nil, leavesBelow_root, Nat.zero_mul] at walk
  unfold PartialMerkleTree.extractMatches
  simp only [count, fields.1, fields.2]
  by_cases many : maxBlockBaseSize / 60 < txids.length
  · simp [many]; omega
  · simp only [many, ↓reduceIte, show ¬ txids.length = 0 by omega,
      show ¬ txids.length < (buildWalk txids mask (treeHeight txids.length) 0).2.length by omega,
      show ¬ (buildWalk txids mask (treeHeight txids.length) 0).1.length <
        (buildWalk txids mask (treeHeight txids.length) 0).2.length by omega]
    rw [walk]
    unfold expandsEqualChildren
    cases expandsEqualChildrenAt txids mask (treeHeight txids.length) 0 with
    | true => rfl
    | false => simp [calcHash_root txids nonEmpty, matchedPairs]

/--
The target `extractMatches_build` of design record 0015, section 5.6.

Let `PartialMerkleTree.build` return the tree `t` for the transaction IDs `txids` and a mask.
So the list is not empty, it has at most 2^30 IDs, and the mask has an entry for each ID.
Let the list have at most `maxBlockBaseSize / 60` IDs, which is 16,666.
Let `expandsEqualChildren` be false: no node that the builder expands has a right child that equals its left child.

Then `extractMatches` of `t` returns the Merkle root of the list, and each ID that the mask selects with its position, in order.
The theorem has no hypothesis about the hash.
It is about a tree of the builder. It does not show that a tree from another sender holds the IDs of a block.
-/
@[theorem_tag property]
theorem extractMatches_build (txids : List Hash256) (mask : List Bool) (t : PartialMerkleTree)
    (built : PartialMerkleTree.build txids mask = .ok t)
    (bound : txids.length ≤ maxBlockBaseSize / 60)
    (distinct : expandsEqualChildren txids mask = false) :
    t.extractMatches = .ok ⟨(computeMerkleRoot txids).root, matchedPairs txids mask⟩ := by
  rw [extractMatches_of_build txids mask t built]
  simp [show ¬ maxBlockBaseSize / 60 < txids.length by omega, distinct]

/--
The target `extractMatches_build_rejects` of design record 0015, section 5.6.

Let `PartialMerkleTree.build` return the tree `t` for the transaction IDs `txids` and a mask.

- If the list has more than `maxBlockBaseSize / 60` IDs, `extractMatches` of `t` fails with `tooManyTransactions`.
- If the list has at most that many IDs and `expandsEqualChildren` is true, it fails with `equalChildren`.

So Core's builder makes trees that Core's extractor rejects.
With `extractMatches_build`, the two theorems give the result of the extraction for every tree of the builder.
-/
@[theorem_tag property]
theorem extractMatches_build_rejects (txids : List Hash256) (mask : List Bool) (t : PartialMerkleTree)
    (built : PartialMerkleTree.build txids mask = .ok t) :
    (maxBlockBaseSize / 60 < txids.length → t.extractMatches = .error .tooManyTransactions) ∧
    (txids.length ≤ maxBlockBaseSize / 60 → expandsEqualChildren txids mask = true →
      t.extractMatches = .error .equalChildren) := by
  rw [extractMatches_of_build txids mask t built]
  constructor
  · intro many; simp [many]
  · intro bound equal
    simp [show ¬ maxBlockBaseSize / 60 < txids.length by omega, equal]

/--
The target `extractMatches_empty` of design record 0015, section 5.6.
For every tree with the count 0, `extractMatches` fails with `noTransactions`, at the first test.
No call of the builder gives such a tree. It comes from the reader.
-/
@[theorem_tag property]
theorem extractMatches_empty (t : PartialMerkleTree) (empty : t.count = 0) :
    t.extractMatches = .error .noTransactions := by
  simp [PartialMerkleTree.extractMatches, empty]

/-! ## The branch of a match -/

/-- The fold of `merkleRootFromBranch` with a natural number as its index. -/
private def foldNat (leaf : Hash256) : List Hash256 → Nat → Hash256
  | [], _ => leaf
  | b :: bs, i => foldNat (if i % 2 = 1 then merklePair b leaf else merklePair leaf b) bs (i / 2)

/-- `merkleRootFromBranch` is the fold over the natural number of its index. -/
private theorem merkleRootFromBranch_eq_foldNat (leaf : Hash256) (branch : List Hash256) (index : UInt32) :
    merkleRootFromBranch leaf branch index = foldNat leaf branch index.toNat := by
  have low : ∀ x : UInt32, (x &&& 1 != 0) = decide (x.toNat % 2 = 1) := by
    intro x
    have : (x &&& 1).toNat = x.toNat % 2 := by
      rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    rw [← UInt32.toNat_inj, this]; simp
  have shift : ∀ x : UInt32, (x >>> 1).toNat = x.toNat / 2 := by
    intro x; rw [UInt32.toNat_shiftRight]; rfl
  induction branch generalizing leaf index with
  | nil => rfl
  | cons b bs ih => simp only [merkleRootFromBranch, foldNat, low, ih, shift, decide_eq_true_eq]

/-- One more hash at the end of a branch is one more step of the fold.
The next bit of the index gives the side of that hash. -/
private theorem foldNat_append (leaf : Hash256) (branch : List Hash256) (last : Hash256) (i : Nat) :
    foldNat leaf (branch ++ [last]) i =
      if i / 2 ^ branch.length % 2 = 1 then merklePair last (foldNat leaf branch i)
      else merklePair (foldNat leaf branch i) last := by
  induction branch generalizing leaf i with
  | nil => simp [foldNat]
  | cons b bs ih =>
    simp only [List.cons_append, foldNat, ih, List.length_cons]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ bs.length = 2 ^ (bs.length + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

/--
The branch of each match of one walk of the extractor.

Take a node that exists, and let the walk from it succeed with the hash `hash`.
Then each match is a leaf position `q` below that node and below the count.
It has a branch of one hash for each level below the node, whose fold from the matched ID with the index `q` is `hash`.
-/
private theorem extractWalk_branch (count : Nat) :
    ∀ (height pos : Nat) (bits : List Bool) (hashes : List Hash256) (hash : Hash256)
      (matched : List (Hash256 × UInt32)) (restBits : List Bool) (restHashes : List Hash256),
      pos * 2 ^ height < count →
      extractWalk count height pos bits hashes = .ok (hash, matched, restBits, restHashes) →
      ∀ pair ∈ matched, ∃ (q : Nat) (branch : List Hash256),
        pair.2 = UInt32.ofNat q ∧ pos * 2 ^ height ≤ q ∧ q < (pos + 1) * 2 ^ height ∧ q < count ∧
        branch.length = height ∧ foldNat pair.1 branch q = hash
  | 0, pos, bits, hashes, hash, matched, restBits, restHashes, exists_, ok => by
    rw [extractWalk.eq_def] at ok
    match bits, hashes with
    | [], _ => cases ok
    | _ :: _, [] => cases ok
    | parent :: bits, first :: hashes =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl, -, -⟩ := ok
      intro pair mem
      cases parent with
      | false => simp at mem
      | true =>
        simp only [↓reduceIte, List.mem_singleton] at mem
        subst mem
        exact ⟨pos, [], rfl, by simp, by simp, by simpa using exists_, rfl, rfl⟩
  | height + 1, pos, bits, hashes, hash, matched, restBits, restHashes, exists_, ok => by
    have e1 := left_start pos height
    have e2 := right_start pos height
    have e3 := right_end pos height
    have e4 := node_end pos height
    have pow := Nat.two_pow_pos height
    rw [extractWalk.eq_def] at ok
    match bits with
    | [] => cases ok
    | false :: bits =>
      match hashes with
      | [] => cases ok
      | first :: hashes =>
        simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨-, rfl, -, -⟩ := ok
        intro pair mem
        simp at mem
    | true :: bits =>
      simp only [↓reduceIte] at ok
      cases leftWalk : extractWalk count height (2 * pos) bits hashes with
      | error e => rw [leftWalk] at ok; cases ok
      | ok leftResult =>
        obtain ⟨left, leftMatched, bits₁, hashes₁⟩ := leftResult
        rw [leftWalk] at ok
        have ihLeft := extractWalk_branch count height (2 * pos) bits hashes left leftMatched bits₁ hashes₁
          (by omega) leftWalk
        -- A match below the left child, with the hash `sibling` on the right of the pair of the node.
        have fromLeft : ∀ sibling : Hash256, ∀ pair ∈ leftMatched, ∃ (q : Nat) (branch : List Hash256),
            pair.2 = UInt32.ofNat q ∧ pos * 2 ^ (height + 1) ≤ q ∧ q < (pos + 1) * 2 ^ (height + 1) ∧
            q < count ∧ branch.length = height + 1 ∧ foldNat pair.1 branch q = merklePair left sibling := by
          intro sibling pair mem
          obtain ⟨q, branch, index, lo, hi, lt, len, fold⟩ := ihLeft pair mem
          have half : q / 2 ^ height = 2 * pos :=
            Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul, Nat.one_mul] at hi ⊢; exact hi)
          refine ⟨q, branch ++ [sibling], index, by omega, by omega, lt, by simp [len], ?_⟩
          rw [foldNat_append, len, half, fold]
          simp
        by_cases right : 2 * pos + 1 < treeWidth count height
        · simp only [right, ↓reduceIte] at ok
          have rightExists := (lt_treeWidth_iff _ _ _).mp right
          cases rightWalk : extractWalk count height (2 * pos + 1) bits₁ hashes₁ with
          | error e => rw [rightWalk] at ok; cases ok
          | ok rightResult =>
            obtain ⟨rightHash, rightMatched, bits₂, hashes₂⟩ := rightResult
            rw [rightWalk] at ok
            simp only at ok
            split at ok
            · cases ok
            · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
              obtain ⟨rfl, rfl, -, -⟩ := ok
              have ihRight := extractWalk_branch count height (2 * pos + 1) bits₁ hashes₁ rightHash
                rightMatched bits₂ hashes₂ rightExists rightWalk
              intro pair mem
              rcases List.mem_append.mp mem with mem | mem
              · exact fromLeft rightHash pair mem
              · obtain ⟨q, branch, index, lo, hi, lt, len, fold⟩ := ihRight pair mem
                have half : q / 2 ^ height = 2 * pos + 1 := Nat.div_eq_of_lt_le lo hi
                refine ⟨q, branch ++ [left], index, by omega, by omega, lt, by simp [len], ?_⟩
                rw [foldNat_append, len, half, fold]
                simp
        · simp only [right, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨rfl, rfl, -, -⟩ := ok
          exact fromLeft left

/--
The target `extractMatches_branch` of design record 0015, section 5.6.

Let `extractMatches` of a tree succeed. The tree can come from any sender.
Then each returned match has a position below the count of the tree.
It also has a branch with `treeHeight` of the count hashes.
The fold of that branch from the matched ID, with the position as its index, is the returned root.

So `branch_sound` applies to each match, and `treeHeight_eq_merkleDepth` gives the length as a depth.
The count is the claim of the sender, so the length of the branch is the height of that claim.
The theorem does not show that the returned root is the Merkle root of a block.
-/
@[theorem_tag property]
theorem extractMatches_branch (t : PartialMerkleTree) (r : Extracted) (ok : t.extractMatches = .ok r) :
    ∀ pair ∈ r.matched, pair.2.toNat < t.count.toNat ∧
      ∃ branch : List Hash256, branch.length = treeHeight t.count.toNat ∧
        merkleRootFromBranch pair.1 branch pair.2 = r.root := by
  unfold PartialMerkleTree.extractMatches at ok
  simp only at ok
  split at ok
  · cases ok
  · next positive =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · cases walk : extractWalk t.count.toNat (treeHeight t.count.toNat) 0 t.bits t.hashes with
          | error e => rw [walk] at ok; cases ok
          | ok result =>
            obtain ⟨root, matched, restBits, restHashes⟩ := result
            rw [walk] at ok
            simp only at ok
            split at ok
            · cases ok
            · split at ok
              · cases ok
              · simp only [Except.ok.injEq] at ok
                subst ok
                intro pair mem
                obtain ⟨q, branch, index, -, -, lt, len, fold⟩ :=
                  extractWalk_branch t.count.toNat (treeHeight t.count.toNat) 0 t.bits t.hashes root matched
                    restBits restHashes (by omega) walk pair mem
                have small : q < 2 ^ 32 := Nat.lt_trans lt t.count.toNat_lt
                have position : pair.2.toNat = q := by
                  rw [index, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt small
                exact ⟨by omega, branch, len, by rw [merkleRootFromBranch_eq_foldNat, position, fold]⟩

end DogeLib.Block
