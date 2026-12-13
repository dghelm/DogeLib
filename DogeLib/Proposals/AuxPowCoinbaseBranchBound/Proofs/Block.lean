module

public import DogeLib.Proposals.Framework.Proofs.Block
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Rule

/-!
# Proofs: the block path of `Proposals.AuxPowCoinbaseBranchBound`

Block-level theorems of design record 0018, section 9.3, for `blockRevision`.
The other targets of that section are not proved here.

- `blockRevision_inactiveBaseline`: with `active` false, each part of the revision has its baseline value.
- `auxPowCoinbaseBranchBound_inactive_eq`: with `active` false, the revision equals the embedded baseline.
- `auxPowCoinbaseBranchBound_restricts`: if the revision accepts a block, `validateBlock` accepts it with the same result.
- `auxPowCoinbaseBranchBound_enforced`: if the active revision accepts a block whose hash is not the mainnet genesis hash, its header has no AuxPoW or a coinbase branch of at most 30 hashes.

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

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
