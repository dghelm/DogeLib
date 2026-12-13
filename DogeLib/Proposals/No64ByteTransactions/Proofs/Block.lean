module

public import DogeLib.Block.Proofs.ConnectProperties
public import DogeLib.Proposals.Framework.Proofs.Block
public import DogeLib.Proposals.No64ByteTransactions
public import DogeLib.Script.Proofs.Number
public import DogeLib.Transaction.Proofs.EncodeLength

/-!
# Proofs: `Proposals.No64ByteTransactions`

Rule-level and block-level theorems of design record 0017 for `blockRevision`.

## Rule level

- `size64_iff`: `size64 tx` is true exactly when the base serialization of `tx` has 64 bytes.
- `size64_iff_shape`: take a transaction with at least one input and one output. `size64` is true exactly when it has one input, one output, and scripts whose lengths have the sum 4. It is `Transaction.encode_length_eq_64_iff`.
- `blockTxTest_eq_ok_iff`: the target `size64_test_iff` of section 9.2. The test accepts exactly when `active` is false or the transaction does not have 64 bytes.
- `coinbase_size64`: the target of section 9.2. A coinbase of 64 bytes that `checkTransaction` accepts has one input and one output. Its `scriptSig` has 2, 3 or 4 bytes, and its `scriptPubKey` has the other bytes of the 4.
- `coinbase_size64_bip34`: the target of section 9.2. Take a block that `checkBlock` and `contextualCheckBlockBody` accept at a height of at least 1,034,383. If its coinbase has 64 bytes, the height is below 2^23, the `scriptSig` is the height prefix of BIP34 and the `scriptPubKey` is empty.

## Block level

- `blockRevision_inactiveBaseline`: with `active` false, each part of the revision has its baseline value.
- `no64ByteTransactions_inactive_eq`, and `no64ByteTransactions_activation` with its two cases: the revision equals the embedded baseline when it is inactive.
- `no64ByteTransactions_restricts`: if the revision accepts a block, `validateBlock` accepts it with the same result.
- `no64ByteTransactions_enforced`: if the active revision accepts a block, no transaction of the block has 64 bytes.

A block-level theorem is about one block on a supplied coin set and view.
It is not a claim about the network.

## Hypotheses

| Hypothesis | Used by | Where a node enforces it |
| --- | --- | --- |
| The transaction has at least one input and one output. | `size64_iff_shape` | Core's `CheckTransaction` (SOURCES.md, D106, lines 530 to 533), which `CheckBlock` runs on each transaction. `checkBlock` does the same. |
| `checkTransaction` accepts the coinbase. | `coinbase_size64` | The same call of `CheckBlock`. |

The block-level theorems have no hypothesis beyond their statements.
No theorem here assumes a property of a hash function.
-/

@[expose] public section

namespace DogeLib.Proposals.No64ByteTransactions

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Serialization DogeLib.Work
open DogeLib.Proposals.Framework

variable {ρ' μ' : Type}

/-! ## The rule -/

/-- `size64 tx` is true exactly when the base serialization of `tx` has 64 bytes. -/
theorem size64_iff (tx : Transaction) : size64 tx = true ↔ (Codec.encode tx).length = 64 := by
  simp [size64]

/--
The shape of a transaction of 64 bytes (design record 0017, section 3.2).
Let `tx` have at least one input and at least one output.
Then `size64 tx` is true exactly when `tx` has one input, one output, and scripts whose lengths have the sum 4.
-/
theorem size64_iff_shape (tx : Transaction) (hin : tx.inputs.val ≠ []) (hout : tx.outputs.val ≠ []) :
    size64 tx = true ↔
      ∃ i o, tx.inputs.val = [i] ∧ tx.outputs.val = [o] ∧
        i.scriptSig.bytes.val.length + o.scriptPubKey.bytes.val.length = 4 := by
  rw [size64_iff, Transaction.encode_length_eq_64_iff tx hin hout]

/--
The target `size64_test_iff` of design record 0017, section 9.2.
The test of the revision accepts a transaction exactly when `active` is false or the base serialization of the transaction does not have 64 bytes.
For every height and index.
-/
theorem blockTxTest_eq_ok_iff {active : Bool} {height index : Nat} {tx : Transaction} :
    blockTxTest active height index tx = .ok () ↔ active = false ∨ (Codec.encode tx).length ≠ 64 := by
  unfold blockTxTest
  cases active with
  | false => simp
  | true =>
    cases h : size64 tx with
    | false =>
      have : (Codec.encode tx).length ≠ 64 := fun e => by
        rw [(size64_iff tx).mpr e] at h
        cases h
      simp [this]
    | true => simp [(size64_iff tx).mp h]

/-- With `active` true, the test rejects a transaction of 64 bytes with `RevisionError.size64` and its index. -/
theorem blockTxTest_of_size64 {height index : Nat} {tx : Transaction} (h : (Codec.encode tx).length = 64) :
    blockTxTest true height index tx = .rejected (.inr (.size64 index)) := by
  simp [blockTxTest, (size64_iff tx).mpr h]

/--
The target `coinbase_size64` of design record 0017, section 9.2.
Let `checkTransaction` accept the coinbase `tx`, for either value of `fCheckDuplicateInputs`, and let its base serialization have 64 bytes.
Then `tx` has one input and one output.
Its `scriptSig` has 2, 3 or 4 bytes, and the lengths of the two scripts have the sum 4.
So the `scriptPubKey` has 2, 1 or 0 bytes.
-/
theorem coinbase_size64 {tx : Transaction} {fCheckDuplicateInputs : Bool}
    (hok : checkTransaction tx fCheckDuplicateInputs = .ok ()) (hcb : tx.isCoinBase = true)
    (h64 : (Codec.encode tx).length = 64) :
    ∃ i o, tx.inputs.val = [i] ∧ tx.outputs.val = [o] ∧ 2 ≤ i.scriptSig.bytes.val.length ∧
      i.scriptSig.bytes.val.length ≤ 4 ∧
      i.scriptSig.bytes.val.length + o.scriptPubKey.bytes.val.length = 4 := by
  have hin : tx.inputs.val ≠ [] := by
    intro e
    simp [checkTransaction, e] at hok
  have hout : tx.outputs.val ≠ [] := by
    intro e
    have : tx.inputs.val.isEmpty = false := by simpa using hin
    simp [checkTransaction, this, e] at hok
  obtain ⟨i, o, hi, ho, hsum⟩ := (Transaction.encode_length_eq_64_iff tx hin hout).mp h64
  refine ⟨i, o, hi, ho, ?_, by omega, hsum⟩
  unfold checkTransaction at hok
  simp only [hi, ho, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hcb] at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · omega

/--
The target `coinbase_size64_bip34` of design record 0017, section 9.2.
Take a block that `checkBlock` accepts, for each network and each pair of flags.
Let `contextualCheckBlockBody` accept it at a height of at least `bip34Height`, 1,034,383, for each cutoff and each pair of version-bits states.
Let the base serialization of its first transaction `tx`, the coinbase, have 64 bytes.
Then `tx` has one input and one output, and the height is below 2^23, which is 8,388,608.
The `scriptSig` is exactly the height prefix of BIP34, which has 4 bytes, and the `scriptPubKey` is empty.
So from height 8,388,608 no block that passes both checks has a coinbase of 64 bytes.
-/
theorem coinbase_size64_bip34 {network : WorkNetwork} {fCheckPOW fCheckMerkleRoot csvActive segwitActive : Bool}
    {height : Nat} {prevMedianTimePast : Int} {b : Block} {tx : Transaction} {rest : List Transaction}
    (hfirst : b.transactions = tx :: rest)
    (hcheck : checkBlock network fCheckPOW fCheckMerkleRoot b = .ok ())
    (hbody : contextualCheckBlockBody height prevMedianTimePast csvActive segwitActive b = .ok ())
    (hheight : bip34Height ≤ height) (h64 : (Codec.encode tx).length = 64) :
    ∃ i o, tx.inputs.val = [i] ∧ tx.outputs.val = [o] ∧ height < 2 ^ 23 ∧
      i.scriptSig.bytes.val = coinbaseHeightPrefix height ∧ o.scriptPubKey.bytes.val = [] := by
  obtain ⟨first, others, hb, hcb, _⟩ := checkBlock_ok_coinbase hcheck
  rw [hfirst] at hb
  obtain ⟨rfl, _⟩ := List.cons.inj hb
  have hok : checkTransaction tx true = .ok () :=
    checkBlock_ok_transactions hcheck tx (by rw [hfirst]; exact List.mem_cons_self)
  obtain ⟨i, o, hi, ho, h2, h4, hsum⟩ := coinbase_size64 hok hcb h64
  have hprefix : (coinbaseHeightPrefix height).isPrefixOf i.scriptSig.bytes.val = true := by
    unfold contextualCheckBlockBody at hbody
    simp only at hbody
    split at hbody
    · cases hbody
    · split at hbody
      · cases hbody
      · rename_i cb tail hvtx
        have hcbtx : cb.tx = tx := by
          have h := hfirst
          simp only [Block.transactions, hvtx, List.map_cons] at h
          exact (List.cons.inj h).1
        rw [hcbtx, hi] at hbody
        simp only at hbody
        split at hbody
        · cases hbody
        · rename_i hn
          have := Classical.not_and_iff_not_or_not.mp hn
          rcases this with h | h
          · exact absurd hheight h
          · simpa using h
  have hpre := List.isPrefixOf_iff_prefix.mp hprefix
  have hlen := hpre.length_le
  have hplen : (coinbaseHeightPrefix height).length = (ScriptNum.encode (height : Int)).length + 1 := by
    simp [coinbaseHeightPrefix]
  have h3 : ¬ (ScriptNum.encode (height : Int)).length ≤ 2 := by
    rw [ScriptNum.encode_length_le_iff]
    have : bip34Height = 1034383 := rfl
    simp only [Int.natAbs_natCast]
    omega
  have hl4 : i.scriptSig.bytes.val.length = (coinbaseHeightPrefix height).length := by omega
  have henc : (ScriptNum.encode (height : Int)).length ≤ 3 := by omega
  rw [ScriptNum.encode_length_le_iff] at henc
  simp only [Int.natAbs_natCast] at henc
  refine ⟨i, o, hi, ho, by omega, (hpre.eq_of_length hl4.symm).symm, ?_⟩
  exact List.eq_nil_of_length_eq_zero (by omega)

/-! ## The inactive equality -/

/-- The revision has the inactive equality of the block layer: with `active` false, each of its parts has its baseline value. -/
theorem blockRevision_inactiveBaseline (verify : SignatureVerifier) :
    (blockRevision verify).InactiveBaseline id id verify :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/--
The target `no64ByteTransactions_inactive_eq` of design record 0017, section 9.3.
With `active` false, `validateBlockWithActive` with the revision equals the embedded result of `validateBlock`.
The equality covers every acceptance, each rejection and each result outside the model.
For every pair of embeddings, verifier, pair of flags, context, coin set and block.
-/
theorem no64ByteTransactions_inactive_eq (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) :
    validateBlockWithActive V E (blockRevision verify) false fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  validateBlockWithActive_inactive V E (blockRevision_inactiveBaseline verify) fCheckPOW fCheckMerkleRoot ctx s b

/--
The target `no64ByteTransactions_activation` of design record 0017, section 9.3.
Where the activation is inactive on mainnet at the height of the block, `validateBlockWith` with the revision equals the embedded result of `validateBlock`.
For every activation, pair of embeddings, verifier, pair of flags, context, coin set and block.
-/
theorem no64ByteTransactions_activation (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) {ctx : ValidateContext}
    (hact : a.isActive .mainnet ctx.height = false) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  validateBlockWith_inactive V E (blockRevision_inactiveBaseline verify) fCheckPOW fCheckMerkleRoot hact s b

/-- `no64ByteTransactions_activation` for a block below the activation height `h₀` of mainnet. -/
theorem no64ByteTransactions_activation_of_lt (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) {ctx : ValidateContext} {h₀ : Nat}
    (hheight : a.height .mainnet = some h₀) (hlt : ctx.height < h₀) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  no64ByteTransactions_activation V E verify fCheckPOW fCheckMerkleRoot (Activation.isActive_lt hheight hlt) s b

/-- `no64ByteTransactions_activation` for an activation with no activation height on mainnet, at every height. -/
theorem no64ByteTransactions_activation_of_none (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    {a : Activation} (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext)
    (hnone : a.height .mainnet = none) (s : CoinSet) (b : Block) :
    validateBlockWith V E (blockRevision verify) a fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) :=
  no64ByteTransactions_activation V E verify fCheckPOW fCheckMerkleRoot (Activation.none_inactive hnone ctx.height) s b

/-! ## Restriction -/

/--
The target `no64ByteTransactions_restricts` of design record 0017, section 9.3.
If `validateBlockWithActive` with the revision accepts a block, `validateBlock` accepts it, with the same coin set and the same changes.
For every `active`, pair of embeddings, verifier, pair of flags, context and coin set.
The revision is the baseline with one more test before `ConnectBlock`, and the baseline has no such test (design record 0017, section 7).
-/
theorem no64ByteTransactions_restricts {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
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
The target `no64ByteTransactions_enforced` of design record 0017, section 9.3.
If `validateBlockWithActive` with the active revision accepts a block, no transaction of the block has a base serialization of 64 bytes.
The coinbase is a transaction of the block.
For every pair of embeddings, verifier, pair of flags, context and coin set.
The statement has no hypothesis on the hash of the block: a block with the hash of the mainnet genesis block gets the test too.
-/
theorem no64ByteTransactions_enforced {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
    {E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason} {verify : SignatureVerifier}
    {fCheckPOW fCheckMerkleRoot : Bool} {ctx : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult}
    (h : validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b = .ok r) :
    ∀ tx ∈ b.transactions, (Codec.encode tx).length ≠ 64 := by
  intro tx hmem
  obtain ⟨index, hi⟩ := List.getElem?_of_mem hmem
  have ht : blockTxTest true ctx.height index tx = .ok () := validateBlockWithActive_ok_e5 h index tx hi
  rcases blockTxTest_eq_ok_iff.mp ht with hf | hne
  · cases hf
  · exact hne

end DogeLib.Proposals.No64ByteTransactions
