module

public import DogeLib.Block.Proofs.Header
public import DogeLib.Block.Proofs.HeaderSequence
public import DogeLib.Block.Proofs.MerkleLeafList
public import DogeLib.Work.Proofs.ChainWork
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# A header path above an entry, and its work

The theorems are the targets of stage 3 of design record 0015 (sections 4.2, 4.3 and 6.2).
They restate the results of `DogeLib.Block.Proofs.HeaderSequence` for a party that supplies a path of headers above one entry of its own index.
They add no header rule.

The setting is `LinearSetting`, the hypotheses of `process_linear`.
The headers link in order from the entry `tip`, the index lacks each of their hashes, and the path has no failure state.

- `process_path_checked`: after a successful call, each header of the path passed `checkBlockHeader` and the contextual check, and its entry has the stated height.
- `pathWork`: the sum of `blockProof` of the headers of a list, as a natural number.
- `process_chainWork`: the chain work of the entry at position `i` is the chain work of `tip` plus `pathWork` of the first `i + 1` headers, modulo 2^256.
- `process_chainWork_exact`: without the reduction, when that sum is below 2^256 (the *no-overflow condition*).
- `process_chainWork_between`: under the no-overflow condition, the chain work of two entries of the path differs by `pathWork` of the headers between them.
  The chain work of `tip` does not occur in that difference.
- `pathWork_le`: `pathWork` is at most 2^255 for each header.
  `blockProof_le_of_powLimit` in `DogeLib.Work.Proofs.ChainWork` bounds one term from the target check.
- `ancestorWalk_prefix_or_collision`: take two indexes that hold one hash at one height.
  The two walks below it agree on the length of the shorter one, or two of their entries under one key are a `HeaderCollision`.
  One walk can end at an anchor where the other continues.
- `ancestorView_eq_or_collision`: when the two views also have the same length, they are equal, or the same alternative holds.

## Limits

The theorems establish the behaviour of DogeLib's definitions on an index that the caller supplies.

- A header whose hash the index holds is accepted without a check (`accept_known`).
  `LinearSetting.unknown` excludes it, so the theorems cover only the headers that the call added.
- The entries of the input index are hypotheses.
  `WellFormed` tests the hash of each entry and the links between entries.
  It does not test the height or the chain work of an anchor.
- The chain work of `tip` is a supplied number when `tip` or one of its ancestors is an anchor.
- No theorem compares two paths, and the model has no best header.
- No theorem has a hypothesis about SHA-256. `HeaderCollision` is a conclusion about two named headers.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Work DogeLib.Serialization
open DogeLib.Cryptography.Hash

/-! ## The checks of a path -/

/-- In the linear setting, a successful sequence returns `addHeaders` of the input index. -/
theorem LinearSetting.process_index {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers)
    (last : Option Hash256) (ok : (processNewBlockHeaders ctx index headers).2 = .ok last) :
    (processNewBlockHeaders ctx index headers).1 = addHeaders index headers := by
  rw [processNewBlockHeaders_of_wellFormed ctx index s.wf] at ok ⊢
  exact processSteps_ok_index ctx 0 index none headers last ok

/--
The sum of `blockProof` of the `nBits` of each header of a list, as a natural number.
The sum is not reduced modulo 2^256, so it can exceed the range of `IndexEntry.chainWork`.
-/
def pathWork (headers : List BlockHeader) : Nat :=
  (headers.map fun header => (blockProof header.pure.nBits).val).sum

/-- The work of the empty list is 0. -/
theorem pathWork_nil : pathWork [] = 0 := rfl

/-- For every header and list, the work of `header :: rest` is `blockProof` of the header plus the work of `rest`. -/
theorem pathWork_cons (header : BlockHeader) (rest : List BlockHeader) :
    pathWork (header :: rest) = (blockProof header.pure.nBits).val + pathWork rest := by
  simp [pathWork]

/-- For every two lists, the work of `xs ++ ys` is the sum of the work of each. -/
theorem pathWork_append (xs ys : List BlockHeader) : pathWork (xs ++ ys) = pathWork xs + pathWork ys := by
  simp [pathWork]

/-- For every list and count, the work of a prefix is at most the work of the list.
So the no-overflow condition of `process_chainWork_exact` at one position gives it at each earlier position. -/
theorem pathWork_take_le (headers : List BlockHeader) (n : Nat) :
    pathWork (headers.take n) ≤ pathWork headers := by
  have split := pathWork_append (headers.take n) (headers.drop n)
  rw [List.take_append_drop] at split
  omega

/-- For every list, the work is at most 2^255 for each header (`blockProof_le`).
So two headers can reach 2^256 in the model. -/
theorem pathWork_le (headers : List BlockHeader) : pathWork headers ≤ headers.length * 2 ^ 255 := by
  induction headers with
  | nil => simp [pathWork]
  | cons header rest ih =>
    have term := blockProof_le header.pure.nBits
    rw [pathWork_cons, List.length_cons, Nat.succ_mul]
    omega

/--
In the linear setting, the index after all the headers holds the entry of each header.
The entry of the header at position `i` has that header, the height `tip.height + i + 1`, the predecessor `hashPrevBlock` and no failure flag.
Its chain work is the chain work of `tip` plus `pathWork` of the first `i + 1` headers, modulo 2^256.
-/
theorem LinearSetting.entry_addHeaders {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers) :
    ∀ i (lt : i < headers.length), ∃ entry,
      (addHeaders index headers).lookup headers[i].pure.getHash = some entry ∧
      entry.header = headers[i].pure ∧ entry.height = tip.height + i + 1 ∧
      entry.prev = some headers[i].pure.hashPrevBlock ∧ entry.isFailed = false ∧
      entry.chainWork.val = (tip.chainWork.val + pathWork (headers.take (i + 1))) % 2 ^ 256 := by
  induction headers generalizing index tipHash tip with
  | nil => intro i lt; simp at lt
  | cons header rest ih =>
    intro i lt
    cases i with
    | zero =>
      refine ⟨linkedEntry tip header, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · exact lookup_addHeaders_of_some (addToBlockIndex index header.pure) rest _ _
          (by rw [s.addToBlockIndex_eq]; exact HeaderIndex.lookup_insert_self ..)
      · simp [linkedEntry, pathWork, Fin.val_add]
    | succ i =>
      have lt' : i < rest.length := by simpa using lt
      obtain ⟨entry, found, header', height, prev, notFailed, work⟩ := ih s.next i lt'
      refine ⟨entry, ?_, ?_, ?_, ?_, notFailed, ?_⟩
      · simpa [addHeaders] using found
      · simpa using header'
      · simp only [linkedEntry] at height; omega
      · simpa using prev
      · rw [work, List.take_succ_cons, pathWork_cons]
        simp only [linkedEntry, Fin.val_add]
        rw [Nat.mod_add_mod, Nat.add_assoc]

/--
The target `process_path_checked` of design record 0015, section 4.2.

Take the setting of `process_linear`: `headers` link in order from the entry `tip` of a well-formed index.
The index lacks each of their hashes, the hashes differ, and none is the genesis hash.
`tip` has no failure flag, and no member of the failed list is `tip` or an ancestor of it.
Let `processNewBlockHeaders` succeed on the list.

Then for each position `i`:

- The header passed `checkBlockHeader`, which includes the proof of work and the AuxPoW payload.
- The header passed `contextualCheckBlockHeader`.
  The view is the `i` earlier headers, newest first, followed by `ancestorView` of `tip` in the input index.
  The last checkpoint is that of the index after the earlier headers.
- The result index holds an entry under the header's hash.
  The entry has that header, the height `tip.height + i + 1`, the predecessor `hashPrevBlock` and no failure flag.

The theorem is `process_linear` and `process_height` in one statement, with no new header rule.
It says nothing about a header that the index held before the call, which `LinearSetting.unknown` excludes.
The entries of the input index are hypotheses: the theorem does not show that `tip` is a block of any chain, or that its height is right.
-/
@[theorem_tag property]
theorem process_path_checked {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers)
    (last : Option Hash256) (ok : (processNewBlockHeaders ctx index headers).2 = .ok last) :
    ∀ i (lt : i < headers.length),
      checkBlockHeader ctx.network headers[i] = .ok () ∧
      contextualCheckBlockHeader ctx.network headers[i].pure
          (linearView tip.height (headers.take i) ++ ancestorView ctx.network index tip) ctx.adjustedTime
          (lastCheckpointInIndex ctx.network ctx.checkpointsEnabled (addHeaders index (headers.take i))) =
        .ok () ∧
      ∃ entry, (processNewBlockHeaders ctx index headers).1.lookup headers[i].pure.getHash = some entry ∧
        entry.header = headers[i].pure ∧ entry.height = tip.height + i + 1 ∧
        entry.prev = some headers[i].pure.hashPrevBlock ∧ entry.isFailed = false := by
  intro i lt
  have checks := (process_linear ctx index s.wf tipHash tip s.found headers s.budget s.links s.unknown
    s.distinct s.notGenesis s.notFailed s.noFailedAncestor).mp ⟨last, ok⟩ i lt
  obtain ⟨entry, found, header, height, prev, notFailed, -⟩ := s.entry_addHeaders i lt
  rw [s.process_index last ok]
  exact ⟨checks.1, checks.2, entry, found, header, height, prev, notFailed⟩

/-! ## The work of a path -/

/--
The target `process_chainWork` of design record 0015, section 6.2.

In the setting of `process_linear`, let the sequence succeed.
Then the result index holds an entry under the hash of the header at each position `i`.
Its chain work is the chain work of `tip` plus `pathWork` of the first `i + 1` headers, modulo 2^256.

The chain work of `tip` is the number that its entry holds.
When `tip` or one of its ancestors is an anchor, the caller supplied that number, and `WellFormed` does not constrain it.
The theorem compares no two paths.
-/
@[theorem_tag property]
theorem process_chainWork {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers)
    (last : Option Hash256) (ok : (processNewBlockHeaders ctx index headers).2 = .ok last) :
    ∀ i (lt : i < headers.length), ∃ entry,
      (processNewBlockHeaders ctx index headers).1.lookup headers[i].pure.getHash = some entry ∧
      entry.chainWork.val = (tip.chainWork.val + pathWork (headers.take (i + 1))) % 2 ^ 256 := by
  intro i lt
  obtain ⟨entry, found, -, -, -, -, work⟩ := s.entry_addHeaders i lt
  rw [s.process_index last ok]
  exact ⟨entry, found, work⟩

/--
The target `process_chainWork_exact` of design record 0015, section 6.2.

In the setting of `process_linear`, let the sequence succeed.
Let the chain work of `tip` plus `pathWork` of the first `i + 1` headers be below 2^256, as a natural number.
This is the *no-overflow condition* at position `i`.
Then the chain work of the entry at position `i` is that number.

The caller can test the condition, because `pathWork` has no reduction.
The condition at one position gives it at each earlier position (`pathWork_take_le`).
Without the condition, a path with more work can have a smaller `chainWork`.
-/
@[theorem_tag property]
theorem process_chainWork_exact {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers)
    (last : Option Hash256) (ok : (processNewBlockHeaders ctx index headers).2 = .ok last)
    (i : Nat) (lt : i < headers.length)
    (noOverflow : tip.chainWork.val + pathWork (headers.take (i + 1)) < 2 ^ 256) :
    ∃ entry, (processNewBlockHeaders ctx index headers).1.lookup headers[i].pure.getHash = some entry ∧
      entry.chainWork.val = tip.chainWork.val + pathWork (headers.take (i + 1)) := by
  obtain ⟨entry, found, work⟩ := process_chainWork s last ok i lt
  exact ⟨entry, found, by rw [work, Nat.mod_eq_of_lt noOverflow]⟩

/--
In the setting of `process_linear`, let the sequence succeed, and take two positions `i ≤ j` of the path.
Let the no-overflow condition hold at position `j`.
Then the chain work of the entry at `j` is the chain work of the entry at `i` plus `pathWork` of the headers at the positions `i + 1` to `j`.

The chain work of `tip` does not occur in that sum.
So the difference of two entries of one path does not depend on the chain work that the caller supplied for an anchor.
The theorem is about two entries of one path. It compares no two paths.
-/
@[theorem_tag property]
theorem process_chainWork_between {ctx : HeaderContext} {index : HeaderIndex} {tipHash : Hash256}
    {tip : IndexEntry} {headers : List BlockHeader} (s : LinearSetting ctx index tipHash tip headers)
    (last : Option Hash256) (ok : (processNewBlockHeaders ctx index headers).2 = .ok last)
    (i j : Nat) (le : i ≤ j) (lt : j < headers.length)
    (noOverflow : tip.chainWork.val + pathWork (headers.take (j + 1)) < 2 ^ 256) :
    ∃ entryI entryJ,
      (processNewBlockHeaders ctx index headers).1.lookup (headers[i]'(by omega)).pure.getHash = some entryI ∧
      (processNewBlockHeaders ctx index headers).1.lookup headers[j].pure.getHash = some entryJ ∧
      entryJ.chainWork.val = entryI.chainWork.val + pathWork ((headers.take (j + 1)).drop (i + 1)) := by
  have split := pathWork_append ((headers.take (j + 1)).take (i + 1)) ((headers.take (j + 1)).drop (i + 1))
  rw [List.take_append_drop, List.take_take, Nat.min_eq_left (by omega)] at split
  obtain ⟨entryI, foundI, workI⟩ := process_chainWork_exact s last ok i (by omega) (by omega)
  obtain ⟨entryJ, foundJ, workJ⟩ := process_chainWork_exact s last ok j lt noOverflow
  exact ⟨entryI, entryJ, foundI, foundJ, by omega⟩

/-! ## The view below a trusted hash -/

/--
The two pure headers `a` and `b` have different 80-byte encodings with the same double SHA-256 digest.
The block hash is that digest, so the two headers have one block hash.

The statement names its two inputs.
A theorem with this alternative gives the two headers as entries of the indexes that it takes.
DogeLib does not assume that the statement is false for any two headers.
-/
def HeaderCollision (a b : PureBlockHeader) : Prop :=
  (Codec.encode a : List UInt8) ≠ Codec.encode b ∧
    Sha256d.hash (Codec.encode a : List UInt8).toByteArray = Sha256d.hash (Codec.encode b : List UInt8).toByteArray

/-- A `HeaderCollision` is a double SHA-256 collision among the two encodings (`Sha256dCollisionIn`). -/
theorem HeaderCollision.sha256dCollisionIn {a b : PureBlockHeader} (collision : HeaderCollision a b) :
    Sha256dCollisionIn fun bytes => bytes = Codec.encode a ∨ bytes = Codec.encode b :=
  ⟨Codec.encode a, Codec.encode b, Or.inl rfl, Or.inr rfl, collision.1, collision.2⟩

/-- Two different pure headers with the same block hash are a `HeaderCollision`. -/
theorem headerCollision_of_getHash_eq (a b : PureBlockHeader) (ne : a ≠ b) (same : a.getHash = b.getHash) :
    HeaderCollision a b := by
  constructor
  · intro encoded
    have decodedA := PureBlockHeader.decode_encode a []
    have decodedB := PureBlockHeader.decode_encode b []
    rw [encoded, decodedB] at decodedA
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at decodedA
    exact ne decodedA.symm
  · apply byteArray_eq_of_toList_eq
    rw [← PureBlockHeader.getHash_val, ← PureBlockHeader.getHash_val, same]

/--
Take two well-formed indexes, each of any network.
Let both hold an entry under one hash, and let the two entries have the same height.
Take the walks of the predecessor links from the two entries with the same fuel.

Then the two walks agree on the length of the shorter one, or two entries under one key are a `HeaderCollision`: one entry of each index.
One walk can be shorter, because it ends at an entry without a predecessor, where the other index holds one.

The two indexes need not have anything else in common.
The walks hold the height, the time and `nBits` of each entry, so the theorem does not cover the chain work or the flags of an entry.
-/
theorem ancestorWalk_prefix_or_collision {network₁ network₂ : WorkNetwork} {index₁ index₂ : HeaderIndex}
    (wf₁ : WellFormed network₁ index₁) (wf₂ : WellFormed network₂ index₂)
    (hash : Hash256) (e₁ e₂ : IndexEntry)
    (found₁ : index₁.lookup hash = some e₁) (found₂ : index₂.lookup hash = some e₂)
    (height : e₁.height = e₂.height) (fuel : Nat) :
    (ancestorWalk index₁ fuel e₁).take (ancestorWalk index₂ fuel e₂).length =
        (ancestorWalk index₂ fuel e₂).take (ancestorWalk index₁ fuel e₁).length ∨
      ∃ key a b, index₁.lookup key = some a ∧ index₂.lookup key = some b ∧
        HeaderCollision a.header b.header := by
  induction fuel generalizing hash e₁ e₂ with
  | zero => exact Or.inl rfl
  | succ fuel ih =>
    by_cases same : e₁.header = e₂.header
    · have view : e₁.toBlockIndex = e₂.toBlockIndex := by
        simp only [IndexEntry.toBlockIndex, same, height]
      cases prev₁ : e₁.prev with
      | none => left; simp [ancestorWalk, prev₁, view]
      | some p₁ =>
        cases prev₂ : e₂.prev with
        | none => left; simp [ancestorWalk, prev₂, view]
        | some p₂ =>
          obtain ⟨link₁, parent₁, foundParent₁, height₁⟩ := wf₁.prevLink hash e₁ p₁ found₁ prev₁
          obtain ⟨link₂, parent₂, foundParent₂, height₂⟩ := wf₂.prevLink hash e₂ p₂ found₂ prev₂
          have key : p₂ = p₁ := by rw [← link₁, ← link₂, same]
          subst key
          rcases ih p₂ parent₁ parent₂ foundParent₁ foundParent₂ (by omega) with agree | collision
          · left
            simp only [ancestorWalk, prev₁, prev₂, Option.bind_some, foundParent₁, foundParent₂, view,
              List.length_cons, List.take_succ_cons, agree]
          · exact Or.inr collision
    · right
      refine ⟨hash, e₁, e₂, found₁, found₂, headerCollision_of_getHash_eq _ _ same ?_⟩
      rw [wf₁.keyHash hash e₁ found₁, wf₂.keyHash hash e₂ found₂]

/--
The target `ancestorView_eq_or_collision` of design record 0015, section 4.3.

Take two well-formed indexes of one network.
They must have three things in common:

- Both hold an entry under one hash, the *trusted hash*.
- The two entries have the same height.
- The two views of the contextual check below those entries have the same length.

Then the two views are equal, or two entries under one key are a `HeaderCollision`: one entry of each index.
The alternative names the two headers, and the theorem has no hypothesis about SHA-256.

So a party that trusts one hash at one height does not need to trust the entries below it that a view reads.
Without the height, the two views can differ in each height with no collision, because the 80-byte header does not hold the height.
Without the equal lengths, one view can end at an anchor where the other continues (`ancestorWalk_prefix_or_collision`).

A view holds the height, the time and `nBits` of each entry.
The theorem does not cover the chain work of an entry, which no header commits to.
-/
@[theorem_tag property]
theorem ancestorView_eq_or_collision {network : WorkNetwork} {index₁ index₂ : HeaderIndex}
    (wf₁ : WellFormed network index₁) (wf₂ : WellFormed network index₂)
    (hash : Hash256) (e₁ e₂ : IndexEntry)
    (found₁ : index₁.lookup hash = some e₁) (found₂ : index₂.lookup hash = some e₂)
    (height : e₁.height = e₂.height)
    (length : (ancestorView network index₁ e₁).length = (ancestorView network index₂ e₂).length) :
    ancestorView network index₁ e₁ = ancestorView network index₂ e₂ ∨
      ∃ key a b, index₁.lookup key = some a ∧ index₂.lookup key = some b ∧
        HeaderCollision a.header b.header := by
  have depth : contextualViewDepth network e₁.toBlockIndex = contextualViewDepth network e₂.toBlockIndex := by
    rw [contextualViewDepth_eq network e₁.toBlockIndex (wf₁.heightBound hash e₁ found₁),
      contextualViewDepth_eq network e₂.toBlockIndex (wf₂.heightBound hash e₂ found₂),
      show e₁.toBlockIndex.nHeight = e₂.toBlockIndex.nHeight from height]
  unfold ancestorView at length ⊢
  rw [depth] at length ⊢
  rcases ancestorWalk_prefix_or_collision wf₁ wf₂ hash e₁ e₂ found₁ found₂ height
    (contextualViewDepth network e₂.toBlockIndex) with agree | collision
  · left
    rw [← length, List.take_length] at agree
    rw [length, List.take_length] at agree
    exact agree.symm ▸ rfl
  · exact Or.inr collision

end DogeLib.Block
