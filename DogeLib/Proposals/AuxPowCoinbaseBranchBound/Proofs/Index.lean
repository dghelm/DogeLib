module

public import DogeLib.Block.Proofs.ProofOfWork
public import DogeLib.Proposals.Framework.Proofs.Activation
public import DogeLib.Proposals.Framework.Proofs.Header
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Rule

/-!
# Proofs: the index path of `Proposals.AuxPowCoinbaseBranchBound`

The index-level theorems of design record 0018, section 9.4, for `revisedStep` and `revisedSequence`.

- `auxPowCoinbaseBranchBound_sequence_inactive`, and `auxPowCoinbaseBranchBound_step_inactive`: with no activation height on the network of the context, the sequence and the step equal the embedded baseline results.
- `auxPowCoinbaseBranchBound_sequence_restricts`: if the revised sequence succeeds on a list, `processNewBlockHeaders` succeeds on it with the same index and the same last hash.
- `auxPowCoinbaseBranchBound_step_eq`: the revised step is the baseline step, with one exception.
- `auxPowCoinbaseBranchBound_path_checked`: on a path that the revised sequence accepts, each header passed the baseline checks. Each header at an active height has no AuxPoW or a coinbase branch of at most 30 hashes.
- `auxPowCoinbaseBranchBound_path_folds`: on such a path, the two branches of each AuxPoW at an active height have at most 60 hashes together.

Each theorem is *index-level*: it is about one call of the step or of the sequence on a supplied index.
None is a claim about a chain or about the network.

## Limits

The limits of `process_path_checked` stay (design record 0018, section 9.4).

- The path theorems are about the header values of the call, with the AuxPoW that the caller passed. The index holds the 80 bytes alone. A later reader of the index learns nothing about an AuxPoW that it gets from another place.
- `LinearSetting.unknown` excludes a header whose hash the index holds. Such a header gets no test.
- The entries of the input index are hypotheses. The theorems do not show that `tip` is a block of any chain, or that its height is right. So they do not show that the activation height was compared with the right height.
- The theorems bound no work of a rejected call. The test runs after `AuxPow.check`, so a header that the sequence rejects can have a coinbase branch of any length that the reader accepts.
- `auxPowCoinbaseBranchBound_path_folds` bounds two list lengths. It counts no step of a fold.

## Hypotheses

| Hypothesis | Used by | Where a node enforces it |
| --- | --- | --- |
| The setting `LinearSetting`. | `auxPowCoinbaseBranchBound_path_checked`, `auxPowCoinbaseBranchBound_path_folds` | As for `process_path_checked`. The caller establishes it for its own index. |
| The revised sequence succeeded on the path. | The same two theorems | Not by any software at the pin. It is the hypothesis that a client with the rule gives for its own call. |

No theorem here assumes a property of a hash function, and none evaluates scrypt.
-/

@[expose] public section

namespace DogeLib.Proposals.AuxPowCoinbaseBranchBound

open DogeLib.Block DogeLib.Work DogeLib.Proposals.Framework

variable {activation : Activation} {ctx : HeaderContext} {index : HeaderIndex}

/-! ## The test on the index -/

/-- The test of the revision on the index accepts exactly when `branchTest` accepts, with `active` from the activation of the network at the height. -/
theorem indexTest_eq_ok_iff {network : WorkNetwork} {height : Nat} {h : BlockHeader} :
    indexTest activation network height h = .ok () ↔ branchTest (activation.isActive network height) h = .ok () := by
  unfold indexTest
  cases branchTest (activation.isActive network height) h <;> simp [BlockOutcome.ofExcept]

/-- The test of the revision on the index is a rejection `e` exactly when `branchTest` returns the error `e`. It has no unsupported result. -/
theorem indexTest_eq_rejected_iff {network : WorkNetwork} {height : Nat} {h : BlockHeader} {e : RevisionError} :
    indexTest activation network height h = .rejected e ↔
      branchTest (activation.isActive network height) h = .error e := by
  unfold indexTest
  cases branchTest (activation.isActive network height) h <;> simp [BlockOutcome.ofExcept]

/-- With no activation height on a network, the test of the revision on the index is the test that accepts every header at every height. -/
theorem indexTest_of_none {network : WorkNetwork} (hnone : activation.height network = none) :
    indexTest activation network = fun _ => (HeaderTest.accept : HeaderTest RevisionError Empty) := by
  funext height h
  rw [indexTest_eq_ok_iff.mpr (branchTest_eq_ok_iff.mpr (.inl (Activation.none_inactive hnone height)))]
  rfl

/-! ## The inactive equality -/

/--
With no activation height on the network of the context, the revised step equals the embedded result of `acceptBlockHeader`, with the same index.
For every index and header.
-/
theorem auxPowCoinbaseBranchBound_step_inactive (hnone : activation.height ctx.network = none)
    (index : HeaderIndex) (header : BlockHeader) :
    revisedStep activation ctx index header = embedHeaderStep (acceptBlockHeader ctx index header) := by
  unfold revisedStep
  rw [indexTest_of_none hnone]
  exact acceptBlockHeaderWith_baseline ctx index header

/--
The target `auxPowCoinbaseBranchBound_sequence_inactive` of design record 0018, section 9.4.
With no activation height on the network of the context, the revised sequence equals the embedded result of `processNewBlockHeaders`, with the same index.
The equality covers every success, each rejection and each adapter error.
For every index and list of headers.
-/
theorem auxPowCoinbaseBranchBound_sequence_inactive (hnone : activation.height ctx.network = none)
    (index : HeaderIndex) (headers : List BlockHeader) :
    revisedSequence activation ctx index headers = embedHeaderSequence (processNewBlockHeaders ctx index headers) := by
  unfold revisedSequence
  rw [indexTest_of_none hnone]
  exact processNewBlockHeadersWith_baseline ctx index headers

/-! ## Restriction -/

/--
The target `auxPowCoinbaseBranchBound_sequence_restricts` of design record 0018, section 9.4.
If the revised sequence succeeds on a list, `processNewBlockHeaders` succeeds on it, with the same index and the same last hash.
For every activation, context, index and list of headers.
-/
theorem auxPowCoinbaseBranchBound_sequence_restricts {headers : List BlockHeader} {last : Option Hash256}
    (ok : (revisedSequence activation ctx index headers).2 = .ok last) :
    processNewBlockHeaders ctx index headers = ((revisedSequence activation ctx index headers).1, .ok last) :=
  processNewBlockHeadersWith_restricts ok

/-! ## The step -/

/--
The target `auxPowCoinbaseBranchBound_step_eq` of design record 0018, section 9.4: the instance of `acceptBlockHeaderWith_eq`.
For every activation, context, index and header:

1. Without `ReachesTest` for any predecessor, the revised step is the embedded baseline step, with its index.
   The baseline step then adds no ordinary entry. The cases are the genesis hash, a hash that the index holds, and each rejection of the baseline step.
2. With `ReachesTest` for `prev`, the baseline step adds the entry of the header and returns its hash.
   Let the activation be active on the network of the context at the height `prev.height + 1`.
   Let the header have an AuxPoW whose coinbase branch has more than 30 hashes.
   Then the revised step rejects with `RevisionError.coinbaseBranchTooLong` and the number of hashes, and it returns the input index.
3. With `ReachesTest` for `prev`, in every other case the revised step is the embedded baseline step: it adds the entry.
   The other cases are an inactive height, a header without an AuxPoW, and a coinbase branch of at most 30 hashes.

So the revised step differs from the baseline step only in case 2.
-/
theorem auxPowCoinbaseBranchBound_step_eq (activation : Activation) (ctx : HeaderContext) (index : HeaderIndex)
    (header : BlockHeader) :
    ((∀ prev, ¬ ReachesTest ctx index header prev) →
      revisedStep activation ctx index header = embedHeaderStep (acceptBlockHeader ctx index header)) ∧
    (∀ prev, ReachesTest ctx index header prev →
      acceptBlockHeader ctx index header = (addToBlockIndex index header.pure, .ok header.pure.getHash) ∧
      (activation.isActive ctx.network (prev.height + 1) = true →
        ∀ a, header.auxpow = some a → 30 < a.merkleBranch.val.length →
          revisedStep activation ctx index header =
            (index, .rejected (.inr (.coinbaseBranchTooLong a.merkleBranch.val.length)))) ∧
      ((activation.isActive ctx.network (prev.height + 1) = false ∨ header.auxpow = none ∨
          ∃ a, header.auxpow = some a ∧ a.merkleBranch.val.length ≤ 30) →
        revisedStep activation ctx index header = embedHeaderStep (acceptBlockHeader ctx index header))) := by
  refine ⟨fun h => acceptBlockHeaderWith_of_not_reaches h, fun prev h => ?_⟩
  obtain ⟨hbase, hwith⟩ := acceptBlockHeaderWith_of_reaches (test := indexTest activation ctx.network) h
  refine ⟨hbase, fun hact a ha hlong => ?_, fun hfree => ?_⟩
  · have htest : indexTest activation ctx.network (prev.height + 1) header =
        .rejected (.coinbaseBranchTooLong a.merkleBranch.val.length) :=
      indexTest_eq_rejected_iff.mpr (branchTest_eq_error_iff.mpr ⟨hact, a, ha, hlong, rfl⟩)
    unfold revisedStep
    rw [hwith, htest]
  · have htest : indexTest activation ctx.network (prev.height + 1) header = .ok () :=
      indexTest_eq_ok_iff.mpr (branchTest_eq_ok_iff.mpr hfree)
    unfold revisedStep
    rw [hwith, htest, hbase]
    rfl

/-! ## A path -/

/--
The target `auxPowCoinbaseBranchBound_path_checked` of design record 0018, section 9.4.

Take the setting `LinearSetting` of `process_path_checked`: `headers` link in order from the entry `tip` of a well-formed index.
The index lacks each of their hashes, the hashes differ, and none is the genesis hash.
`tip` has no failure flag, and no member of the failed list is `tip` or an ancestor of it.
Let the revised sequence succeed on the list.

Then for each position `i`, the conclusion of `process_path_checked` holds, with the result index of the revised sequence:

- The header passed `checkBlockHeader` and `contextualCheckBlockHeader`, with the view and the last checkpoint of `process_path_checked`.
- The result index holds an entry under the header's hash, with that header, the height `tip.height + i + 1`, the predecessor `hashPrevBlock` and no failure flag.

Also, let the activation be active on the network of the context at the height `tip.height + i + 1`.
Then the header `headers[i]` has no AuxPoW, or an AuxPoW whose coinbase branch has at most 30 hashes.

The theorem is about the header values of the call, with the AuxPoW that the caller passed.
The entries of the input index are hypotheses: the theorem does not show that the height of `tip` is right.
-/
theorem auxPowCoinbaseBranchBound_path_checked {tipHash : Hash256} {tip : IndexEntry} {headers : List BlockHeader}
    (s : LinearSetting ctx index tipHash tip headers) (last : Option Hash256)
    (ok : (revisedSequence activation ctx index headers).2 = .ok last) :
    ∀ i (lt : i < headers.length),
      checkBlockHeader ctx.network headers[i] = .ok () ∧
      contextualCheckBlockHeader ctx.network headers[i].pure
          (linearView tip.height (headers.take i) ++ ancestorView ctx.network index tip) ctx.adjustedTime
          (lastCheckpointInIndex ctx.network ctx.checkpointsEnabled (addHeaders index (headers.take i))) =
        .ok () ∧
      (∃ entry, (revisedSequence activation ctx index headers).1.lookup headers[i].pure.getHash = some entry ∧
        entry.header = headers[i].pure ∧ entry.height = tip.height + i + 1 ∧
        entry.prev = some headers[i].pure.hashPrevBlock ∧ entry.isFailed = false) ∧
      (activation.isActive ctx.network (tip.height + i + 1) = true →
        headers[i].auxpow = none ∨ ∃ a, headers[i].auxpow = some a ∧ a.merkleBranch.val.length ≤ 30) := by
  intro i lt
  obtain ⟨c1, c2, c3, c4⟩ := process_path_checked_with s last ok i lt
  refine ⟨c1, c2, c3, fun hact => ?_⟩
  rcases branchTest_eq_ok_iff.mp (indexTest_eq_ok_iff.mp c4) with hf | hrest
  · rw [hact] at hf
    cases hf
  · exact hrest

/--
The target `auxPowCoinbaseBranchBound_path_folds` of design record 0018, section 9.4.

Take the setting `LinearSetting` of `process_path_checked`, and let the revised sequence succeed on `headers`.
Take a position `i` where the activation is active on the network of the context at the height `tip.height + i + 1`.
Let the header `headers[i]` have the AuxPoW `a`.
Then the chain branch and the coinbase branch of `a` have at most 60 hashes together.

The proof takes the acceptance of `AuxPow.check` from the `checkBlockHeader` clause of the path, through `checkAuxPowProofOfWork_iff`, and then uses `branchTest_folds_le`.
The theorem bounds two list lengths, and it counts no step of a fold.
It says nothing about a header of a call that the sequence rejects, and nothing below the activation height.
-/
theorem auxPowCoinbaseBranchBound_path_folds {tipHash : Hash256} {tip : IndexEntry} {headers : List BlockHeader}
    (s : LinearSetting ctx index tipHash tip headers) (last : Option Hash256)
    (ok : (revisedSequence activation ctx index headers).2 = .ok last) :
    ∀ i (lt : i < headers.length) (a : AuxPow),
      activation.isActive ctx.network (tip.height + i + 1) = true → headers[i].auxpow = some a →
        a.chainMerkleBranch.val.length + a.merkleBranch.val.length ≤ 60 := by
  intro i lt a hact haux
  obtain ⟨c1, -, -, c4⟩ := process_path_checked_with s last ok i lt
  have htest : branchTest true headers[i] = .ok () := by
    have := indexTest_eq_ok_iff.mp c4
    rwa [hact] at this
  have hpow : (checkAuxPowProofOfWork (getAuxPowParams ctx.network 0) headers[i]).isOk = true := by
    have : checkAuxPowProofOfWork (getAuxPowParams ctx.network 0) headers[i] = .ok () := c1
    rw [this]
    rfl
  rcases ((checkAuxPowProofOfWork_iff _ _).mp hpow).2 with ⟨hnone, -⟩ | ⟨a', ha', -, -, hcheck⟩
  · rw [haux] at hnone
    cases hnone
  · rw [haux] at ha'
    cases ha'
    exact branchTest_folds_le htest haux hcheck

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
