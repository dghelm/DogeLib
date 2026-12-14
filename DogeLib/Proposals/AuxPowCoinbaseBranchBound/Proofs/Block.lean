module

public import DogeLib.Proposals.Framework.Proofs.Block
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Rule

/-!
# Proofs: the block path of `Proposals.AuxPowCoinbaseBranchBound`

Block-level theorems of design record 0018, section 9.3, for `blockRevision`, for every context.
The witnesses and the soft fork are in `Proofs.SoftFork`.

- `blockRevision_inactiveBaseline`: with `active` false, each part of the revision has its baseline value.
- `auxPowCoinbaseBranchBound_inactive_eq`: with `active` false, the revision equals the embedded baseline.
- `auxPowCoinbaseBranchBound_restricts`: if the revision accepts a block, `validateBlock` accepts it with the same result.
- `auxPowCoinbaseBranchBound_enforced`: if the active revision accepts a block whose hash is not the mainnet genesis hash, its header has no AuxPoW or a coinbase branch of at most 30 hashes.
- `auxPowCoinbaseBranchBound_eq`: the whole active revision in three cases.
- `auxPowCoinbaseBranchBound_eq_of_untouched`: on a block whose header has no AuxPoW or a coinbase branch of at most 30 hashes, the active revision equals the embedded result of `validateBlock`.
- `auxPowCoinbaseBranchBound_activation`, with its two cases: where the activation is inactive on mainnet at the height of the block, the revision equals the embedded baseline.

A block-level theorem is about one block on a supplied coin set and view.
It is not a claim about the network.

## The flag `fCheckPOW`

Each theorem holds for both values of `fCheckPOW`.
With `fCheckPOW` false, `validateBlock` runs no test of the AuxPoW, so the baseline of `auxPowCoinbaseBranchBound_restricts` then accepts a block with any AuxPoW.
The two baselines differ (design record 0018, section 6.6).

## Hypotheses

| Hypothesis | Used by | Where a node enforces it |
| --- | --- | --- |
| The hash of the block is not the hash of the mainnet genesis block. | `auxPowCoinbaseBranchBound_enforced` | Core's `AcceptBlockHeader` skips its checks for that hash (SOURCES.md, D33, line 3212). A client that holds the header can compare the hash. |
| The active revision accepted the block. | `auxPowCoinbaseBranchBound_enforced` | Not by any software at the pin. It is the hypothesis that a network with the rule active would give. No theorem of DogeLib states that. |

No theorem here assumes a property of a hash function.
-/

@[expose] public section

namespace DogeLib.Proposals.AuxPowCoinbaseBranchBound

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Work
open DogeLib.Proposals.Framework

variable {ρ' μ' : Type}

/-- The test of extension E6 of the revision accepts exactly when `branchTest` accepts, at every height. -/
theorem headerTest_eq_ok_iff {active : Bool} {height : Nat} {h : BlockHeader} :
    headerTest active height h = .ok () ↔ branchTest active h = .ok () := by
  unfold headerTest
  cases branchTest active h <;> simp [BlockOutcome.ofExcept]

/-! ## The inactive equality -/

/-- The revision has the inactive equality of the block layer: with `active` false, each of its parts has its baseline value. -/
theorem blockRevision_inactiveBaseline (verify : SignatureVerifier) :
    (blockRevision verify).InactiveBaseline id id verify :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun height _ => (headerTest_eq_ok_iff (height := height)).mpr (branchTest_eq_ok_iff.mpr (.inl rfl))⟩

/--
The target `auxPowCoinbaseBranchBound_inactive_eq` of design record 0018, section 9.3.
With `active` false, `validateBlockWithActive` with the revision equals the embedded result of `validateBlock`.
The equality covers every acceptance, each rejection and each result outside the model.
For every pair of embeddings, verifier, pair of flags, context, coin set and block.
So the model refuses no header with a long coinbase branch when the revision is inactive.
-/
theorem auxPowCoinbaseBranchBound_inactive_eq (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) :
    validateBlockWithActive V E (blockRevision verify) false fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  validateBlockWithActive_inactive V E (blockRevision_inactiveBaseline verify) fCheckPOW fCheckMerkleRoot ctx s b

/-! ## Restriction -/

/--
The target `auxPowCoinbaseBranchBound_restricts` of design record 0018, section 9.3.
If `validateBlockWithActive` with the revision accepts a block, `validateBlock` accepts it, with the same coin set and the same changes.
For every `active`, pair of embeddings, verifier, pair of flags, context and coin set.
So it holds for both values of `fCheckPOW`, each against the baseline with the same value.
The revision is the baseline with one more test before `ConnectBlock`, and the baseline has no such test (design record 0018, section 7).
-/
theorem auxPowCoinbaseBranchBound_restricts {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
    {E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason} {verify : SignatureVerifier}
    {active fCheckPOW fCheckMerkleRoot : Bool} {ctx : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult}
    (h : validateBlockWithActive V E (blockRevision verify) active fCheckPOW fCheckMerkleRoot ctx s b = .ok r) :
    validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r := by
  refine validateBlockWithActive_restricts (rev := blockRevision verify) (fun ictx spk hacc => ?_) rfl
    (fun _ => Int.le_refl _) h
  change VerifyOutcome.ofBaseline (ε := ScriptError) (υ := Unsupported) id id
    (verifyLegacySpend ictx spk (connectScriptFlags ctx.height) verify) = .accepted at hacc
  cases hv : verifyLegacySpend ictx spk (connectScriptFlags ctx.height) verify <;>
    simp_all [VerifyOutcome.ofBaseline]

/-! ## What an accepted block gives -/

/--
The target `auxPowCoinbaseBranchBound_enforced` of design record 0018, section 9.3.
Let `validateBlockWithActive` with the active revision accept a block whose hash is not the hash of the mainnet genesis block.
Then the header of the block has no AuxPoW, or the coinbase branch of its AuxPoW has at most 30 hashes.
For every pair of embeddings, verifier, pair of flags, context and coin set.

A block with the genesis hash gets no test, so the theorem excludes it.
With `fCheckPOW` false the theorem still holds, but `AuxPow.check` did not run on the AuxPoW.
-/
theorem auxPowCoinbaseBranchBound_enforced {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
    {E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason} {verify : SignatureVerifier}
    {fCheckPOW fCheckMerkleRoot : Bool} {ctx : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult}
    (h : validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b = .ok r)
    (hg : some b.header.pure.getHash ≠ genesisHash? WorkNetwork.mainnet) :
    b.header.auxpow = none ∨ ∃ a, b.header.auxpow = some a ∧ a.merkleBranch.val.length ≤ 30 := by
  have ht : headerTest true ctx.height b.header = .ok () := validateBlockWithActive_ok_e6 h hg
  rcases branchTest_eq_ok_iff.mp (headerTest_eq_ok_iff.mp ht) with hf | hrest
  · cases hf
  · exact hrest

/-! ## The whole revision -/

/-- With a failed check before `ConnectBlock`, the result of `ValidateEmbedding.afterChecks` does not depend on the continuation. -/
private theorem afterChecks_error (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ') (e : ValidateError)
    (k₁ k₂ : Unit → BlockOutcome ConnectRejection ConnectReason ConnectResult) :
    V.afterChecks (.error e) k₁ = V.afterChecks (.error e) k₂ := rfl

/-- After four passed checks, a rejection `e` of the test of extension E6 is the rejection `V.connect e` of the block. -/
private theorem afterChecks_rejected (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ') (e : ConnectRejection)
    (k : Unit → BlockOutcome ConnectRejection ConnectReason ConnectResult) :
    (V.afterChecks (.ok ()) fun _ => (BlockOutcome.rejected e : BlockOutcome ConnectRejection ConnectReason Unit).andThen k) =
      .rejected (V.connect e) := rfl

/-- The embedded result of `validateBlock`, as the four checks and then `connectBlockWith` with the revision. -/
private theorem ofBaseline_eq_afterChecks (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) :
    V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) =
      V.afterChecks (checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b) fun _ =>
        connectBlockWith E (blockRevision verify) true true (connectContextOf ctx b) s b := by
  have hconn : connectBlockWith E (blockRevision verify) true true (connectContextOf ctx b) s b =
      connectBlockWith E (BlockRevision.baseline id id verify) true true (connectContextOf ctx b) s b :=
    connectBlockWith_congr_revision E true (fun _ _ _ _ _ _ _ _ _ => rfl) rfl (fun _ _ _ _ _ _ => rfl)
  rw [← validateBlockWithActive_ofBaseline V E id id verify true,
    validateBlockWithActive_of_tests_ok V E fCheckPOW fCheckMerkleRoot s
      (headerTestOf_baseline id id verify true ctx b) (blockTxTests_baseline id id verify true ctx b), hconn]
  rfl

/--
Take a block on which the test of extension E6 of the active revision accepts (`headerTestOf`).
Then `validateBlockWithActive` with the active revision equals the embedded result of `validateBlock`.
The proof is the congruence of the block layer, `validateBlockWithActive_congr`, with the baseline revision.
-/
theorem auxPowCoinbaseBranchBound_eq_of_test_ok (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) {ctx : ValidateContext} (s : CoinSet) {b : Block}
    (htest : headerTestOf (blockRevision verify) true ctx b = .ok ()) :
    validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) := by
  have hheader : headerTestOf (blockRevision verify) true ctx b =
      headerTestOf (BlockRevision.baseline id id verify) true ctx b := by
    rw [headerTestOf_baseline, htest]
  rw [← validateBlockWithActive_ofBaseline V E id id verify true]
  exact validateBlockWithActive_congr V E fCheckPOW fCheckMerkleRoot (fun _ => rfl) hheader rfl
    (connectBlockWith_congr_revision E true (fun _ _ _ _ _ _ _ _ _ => rfl) rfl (fun _ _ _ _ _ _ => rfl))

/--
The target `auxPowCoinbaseBranchBound_eq_of_untouched` of design record 0018, section 9.3.
Take a block whose header has no AuxPoW, or an AuxPoW whose coinbase branch has at most 30 hashes.
Then `validateBlockWithActive` with the active revision equals the embedded result of `validateBlock`.
The equality covers every acceptance, each rejection and each result outside the model.
For every pair of embeddings, verifier, pair of flags, context and coin set.
-/
theorem auxPowCoinbaseBranchBound_eq_of_untouched (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) {b : Block}
    (hfree : b.header.auxpow = none ∨ ∃ a, b.header.auxpow = some a ∧ a.merkleBranch.val.length ≤ 30) :
    validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  auxPowCoinbaseBranchBound_eq_of_test_ok V E verify fCheckPOW fCheckMerkleRoot s
    (headerTestOf_of_accept ((headerTest_eq_ok_iff (height := ctx.height)).mpr (branchTest_eq_ok_iff.mpr (.inr hfree))))

/--
The target `auxPowCoinbaseBranchBound_eq` of design record 0018, section 9.3: the whole active revision in three cases, for every context.

1. If a check of `checksBeforeConnect` fails, or the block has the hash of the mainnet genesis block, the revision is the embedded result of `validateBlock`.
2. Let the four checks pass, and let the hash be another one. If the header has an AuxPoW whose coinbase branch has more than 30 hashes, the revision rejects with `RevisionError.coinbaseBranchTooLong` and the number of hashes.
3. If the header has no AuxPoW, or an AuxPoW whose coinbase branch has at most 30 hashes, the revision is the embedded result of `validateBlock`.

Every block is in one of the three cases.
The checks are those of `validateBlock`, with the lock-time arguments of the context.

In case 2 the revision does not run `ConnectBlock`.
There `validateBlock` can accept the block, reject it, or give a result outside the model.
So acceptance differs exactly when `validateBlock` accepts a block of case 2.
The verdict also changes from unsupported to rejected in case 2, when `validateBlock` gives a result outside the model.
No other verdict changes.
For every pair of embeddings, verifier, pair of flags, context, coin set and block.
With `fCheckPOW` false, the four checks do not include `AuxPow.check`.
-/
theorem auxPowCoinbaseBranchBound_eq (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) :
    (((∃ e, checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b = .error e) ∨
        some b.header.pure.getHash = genesisHash? WorkNetwork.mainnet) →
      validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
        V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b)) ∧
    (checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b = .ok () →
      some b.header.pure.getHash ≠ genesisHash? WorkNetwork.mainnet →
      ∀ a, b.header.auxpow = some a → 30 < a.merkleBranch.val.length →
        validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
          .rejected (V.connect (.inr (.coinbaseBranchTooLong a.merkleBranch.val.length)))) ∧
    ((b.header.auxpow = none ∨ ∃ a, b.header.auxpow = some a ∧ a.merkleBranch.val.length ≤ 30) →
      validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
        V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b)) := by
  have hlt : (blockRevision verify).lockTimeArgs true ctx b = baselineLockTimeArgs ctx := rfl
  refine ⟨?_, ?_, auxPowCoinbaseBranchBound_eq_of_untouched V E verify fCheckPOW fCheckMerkleRoot ctx s⟩
  · rintro (⟨e, he⟩ | hg)
    · rw [ofBaseline_eq_afterChecks]
      unfold validateBlockWithActive
      rw [hlt, he]
      exact afterChecks_error V e _ _
    · refine auxPowCoinbaseBranchBound_eq_of_test_ok V E verify fCheckPOW fCheckMerkleRoot s ?_
      unfold headerTestOf
      rw [ite_eq_left (by simpa using hg)]
  · intro hc hg a ha hlong
    have htest : headerTestOf (blockRevision verify) true ctx b =
        .rejected (.inr (.coinbaseBranchTooLong a.merkleBranch.val.length)) := by
      rw [headerTestOf_of_not_genesis hg]
      show BlockOutcome.ofExcept Sum.inr (branchTest true b.header) = _
      rw [branchTest_eq_error_iff.mpr ⟨rfl, a, ha, hlong, rfl⟩]
      rfl
    unfold validateBlockWithActive
    rw [hlt, hc, htest]
    exact afterChecks_rejected V _ _

/-! ## Activation -/

/--
The target `auxPowCoinbaseBranchBound_activation` of design record 0018, section 9.3.
Where the activation is inactive on mainnet at the height of the block, `validateBlockWith` with the revision equals the embedded result of `validateBlock`.
For every activation, pair of embeddings, verifier, pair of flags, context, coin set and block.
-/
theorem auxPowCoinbaseBranchBound_activation (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) {ctx : ValidateContext}
    (hact : a.isActive .mainnet ctx.height = false) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  validateBlockWith_inactive V E (blockRevision_inactiveBaseline verify) fCheckPOW fCheckMerkleRoot hact s b

/-- `auxPowCoinbaseBranchBound_activation` for a block below the activation height `h₀` of mainnet. -/
theorem auxPowCoinbaseBranchBound_activation_of_lt (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) {ctx : ValidateContext} {h₀ : Nat}
    (hheight : a.height .mainnet = some h₀) (hlt : ctx.height < h₀) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  auxPowCoinbaseBranchBound_activation V E verify fCheckPOW fCheckMerkleRoot (Activation.isActive_lt hheight hlt) s b

/-- `auxPowCoinbaseBranchBound_activation` for an activation with no activation height on mainnet, at every height. -/
theorem auxPowCoinbaseBranchBound_activation_of_none (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext)
    (hnone : a.height .mainnet = none) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  auxPowCoinbaseBranchBound_activation V E verify fCheckPOW fCheckMerkleRoot
    (Activation.none_inactive hnone ctx.height) s b

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
