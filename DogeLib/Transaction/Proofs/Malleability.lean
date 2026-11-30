module

public import DogeLib.Transaction.Proofs.LegacySighashCommitment
public import DogeLib.Transaction.Proofs.Txid
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Proofs: a `scriptSig` changes the transaction ID and no legacy digest

A transaction is *malleable* when a change of its bytes keeps it acceptable and changes its transaction ID.
This module states the two facts about hashes that make a `scriptSig` the place of such a change.
`DogeLib.Script.Proofs.Malleability` and `DogeLib.Block.Proofs.Malleability` state which changes keep an input accepted.

Two transactions *differ at most in their scriptSigs* when `legacyAllFields` gives the same value for both.
By `legacyAllFields_eq_iff`, they then have the same version, lock time, outputs and number of inputs, and each input has the same outpoint and sequence.
`Transaction.withScriptSig` makes such a transaction: it replaces the `scriptSig` of one input.

## The legacy digest does not read a `scriptSig`

- `legacySignatureHashPlan_eq_of_scriptSigs`: two transactions that differ at most in their scriptSigs have the same production plan, for every script code, input index and hash type.
- `legacySignatureHash_eq_of_scriptSigs`: they have the same digest.
  `legacySignatureHash_eq_of_allFields` states this only for a hash type that is ALL without ANYONECANPAY.

Core's serializer writes the script code for the signed input and the empty script for every other input (D3, lines 1091 to 1104).

## The transaction ID reads every `scriptSig`

- `Transaction.encode_ne`: two different transactions have different base serializations.
- `Transaction.txid_ne_or_collision`: two different transactions have different IDs, or their two base serializations have the same double SHA-256 digest.
- `Transaction.withScriptSig_ne` and `Transaction.withScriptSig_txid_ne_or_collision`: the same for a transaction and its copy with another `scriptSig` at one input.

The second alternative of `txid_ne_or_collision` names two byte strings: the serializations of the two transactions of the theorem.
It is not the statement that double SHA-256 has a collision somewhere, which holds for every hash with a fixed output length.
DogeLib does not assume that the alternative is false, and does not prove it false.

These theorems are statements about the definitions. They do not say that the definitions match Core.
-/

@[expose] public section

namespace DogeLib.Transaction

open DogeLib.Serialization DogeLib.Cryptography.Hash

/-! ## A transaction with another `scriptSig` -/

/--
The transaction `tx` with the `scriptSig` of input `i` replaced by `s`.
Every other field keeps its value. For an index outside the inputs, the result is `tx`.
-/
def Transaction.withScriptSig (tx : Transaction) (i : Nat) (s : Script) : Transaction :=
  { tx with inputs := ⟨tx.inputs.val.modify i fun x => { x with scriptSig := s }, by
      rw [List.length_modify]; exact tx.inputs.property⟩ }

/-- For every transaction, index and script: `withScriptSig` keeps `legacyAllFields`, so the two transactions differ at most in their scriptSigs. -/
theorem legacyAllFields_withScriptSig (tx : Transaction) (i : Nat) (s : Script) :
    legacyAllFields (tx.withScriptSig i s) = legacyAllFields tx := by
  simp only [legacyAllFields, Transaction.withScriptSig, Prod.mk.injEq, true_and, and_true]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_modify, TxIn.signedFields]
  split <;> rfl

/-- For every transaction, input index `i` in range and script `s`: input `i` of `withScriptSig` is the old input with the `scriptSig` `s`. -/
theorem Transaction.withScriptSig_getElem? (tx : Transaction) (i : Nat) (s : Script) :
    (tx.withScriptSig i s).inputs.val[i]? = (tx.inputs.val[i]?).map fun x => { x with scriptSig := s } := by
  simp [Transaction.withScriptSig]

/-- For every transaction, script and pair of different indices `i` and `j`: `withScriptSig` at `i` keeps input `j`. -/
theorem Transaction.withScriptSig_getElem?_ne (tx : Transaction) {i j : Nat} (h : i ≠ j) (s : Script) :
    (tx.withScriptSig i s).inputs.val[j]? = tx.inputs.val[j]? := by
  simp [Transaction.withScriptSig, h]

/-! ## The legacy digest -/

/--
Take two transactions that differ at most in their scriptSigs, and an index `n`.
Input `n` has the same outpoint and sequence in both, or is missing from both.
-/
theorem signedFields_getElem?_of_allFields {tx tx' : Transaction} (hf : legacyAllFields tx = legacyAllFields tx')
    (n : Nat) : (tx.inputs.val[n]?).map TxIn.signedFields = (tx'.inputs.val[n]?).map TxIn.signedFields := by
  simp only [legacyAllFields, Prod.mk.injEq] at hf
  simpa using congrArg (·[n]?) hf.2.1

/--
For every script code, input index and hash type: two transactions that differ at most in their scriptSigs have the same production plan.
The hash type is any 32-bit value. There is no other hypothesis.
-/
theorem legacySignatureHashPlan_eq_of_scriptSigs (sc : Script) (tx tx' : Transaction) (n h : UInt32)
    (hf : legacyAllFields tx = legacyAllFields tx') :
    legacySignatureHashPlan sc tx n h = legacySignatureHashPlan sc tx' n h := by
  obtain ⟨hv, hl, hlen, hi, ho⟩ := (legacyAllFields_eq_iff tx tx').mp hf
  have hn := signedFields_getElem?_of_allFields hf n.toNat
  have hp : tx.inputs.val.map (·.prevout) = tx'.inputs.val.map (·.prevout) := by
    apply List.ext_getElem (by simpa using hlen)
    intro i h1 h2
    simp only [List.length_map] at h1 h2
    simp [(hi i h1 h2).1]
  have hs : (tx.inputs.val[n.toNat]?).map (·.sequence) = (tx'.inputs.val[n.toNat]?).map (·.sequence) := by
    have := congrArg (Option.map Prod.snd) hn
    simpa [TxIn.signedFields, Function.comp_def] using this
  have hov : tx.outputs.val = tx'.outputs.val := congrArg Subtype.val ho
  cases hacp : HashType.anyoneCanPay h <;> cases hnone : HashType.isNone h <;>
    cases hsingle : HashType.isSingle h
  · exact legacySignatureHashPlan_eq_of_allFields sc tx tx' n h ⟨hacp, hnone, hsingle⟩ hf
  · exact legacySignatureHashPlan_eq_of_single sc tx tx' n h hacp hsingle hv hl hp hs (by rw [hov])
  · exact legacySignatureHashPlan_eq_of_none sc tx tx' n h hacp hnone hv hl hp hs
  · exact absurd hsingle (by rw [HashType.isSingle_eq_false_of_isNone hnone]; simp)
  · exact legacySignatureHashPlan_eq_of_anyoneCanPay sc tx tx' n h hacp hnone hsingle hv hl hov hn
  · exact legacySignatureHashPlan_eq_of_single_anyoneCanPay sc tx tx' n h hacp hsingle hv hl hn (by rw [hov])
  · exact legacySignatureHashPlan_eq_of_none_anyoneCanPay sc tx tx' n h hacp hnone hv hl hn
  · exact absurd hsingle (by rw [HashType.isSingle_eq_false_of_isNone hnone]; simp)

/--
**The legacy digest reads no `scriptSig`.**
For every script code, input index and hash type: two transactions that differ at most in their scriptSigs have the same legacy signature hash.
The equality needs no assumption about double SHA-256, because the two preimages are the same bytes.
-/
@[theorem_tag property]
theorem legacySignatureHash_eq_of_scriptSigs (sc : Script) (tx tx' : Transaction) (n h : UInt32)
    (hf : legacyAllFields tx = legacyAllFields tx') :
    legacySignatureHash sc tx n h = legacySignatureHash sc tx' n h := by
  rw [legacySignatureHash_eq_digest, legacySignatureHash_eq_digest,
    legacySignatureHashPlan_eq_of_scriptSigs sc tx tx' n h hf]

/-! ## The transaction ID -/

/-- Two different transactions have different base serializations: the codec is injective (`encode_injective`). -/
theorem Transaction.encode_ne {tx tx' : Transaction} (h : tx ≠ tx') :
    (Codec.encode tx : List UInt8) ≠ Codec.encode tx' :=
  fun he => h (encode_injective he)

/--
**The transaction ID reads every byte.**
Take two different transactions.
Their IDs differ, or their base serializations are two different byte strings with the same double SHA-256 digest.

The second alternative is a collision between two byte strings that the theorem names.
They are the exact bytes that `Transaction.txid` hashes: `txid tx` is the double SHA-256 of `Codec.encode tx`, the base serialization.
DogeLib does not assume that the alternative is false.
-/
@[theorem_tag property]
theorem Transaction.txid_ne_or_collision {tx tx' : Transaction} (h : tx ≠ tx') :
    tx.txid ≠ tx'.txid ∨
      ((Codec.encode tx : List UInt8) ≠ Codec.encode tx' ∧
        Sha256d.hash (Codec.encode tx).toByteArray = Sha256d.hash (Codec.encode tx').toByteArray) := by
  by_cases ht : tx.txid = tx'.txid
  · refine .inr ⟨Transaction.encode_ne h, ?_⟩
    have hv := congrArg Subtype.val ht
    rw [Transaction.txid_val, Transaction.txid_val] at hv
    exact ByteArray.ext (Array.ext' (by simpa [ByteArray.toList_eq_data_toList] using hv))
  · exact .inl ht

/-- For every transaction with an input `i` whose `scriptSig` is not `s`: `withScriptSig i s` is a different transaction. -/
theorem Transaction.withScriptSig_ne {tx : Transaction} {i : Nat} {x : TxIn} {s : Script}
    (hx : tx.inputs.val[i]? = some x) (hs : x.scriptSig ≠ s) : tx.withScriptSig i s ≠ tx := by
  intro he
  have := Transaction.withScriptSig_getElem? tx i s
  rw [he, hx] at this
  simp only [Option.map_some, Option.some.injEq] at this
  exact hs (by rw [this])

/--
Take a transaction with an input `i` whose `scriptSig` is not `s`.
The transaction and `withScriptSig i s` have different IDs, or their two base serializations have the same double SHA-256 digest.
-/
theorem Transaction.withScriptSig_txid_ne_or_collision {tx : Transaction} {i : Nat} {x : TxIn} {s : Script}
    (hx : tx.inputs.val[i]? = some x) (hs : x.scriptSig ≠ s) :
    (tx.withScriptSig i s).txid ≠ tx.txid ∨
      ((Codec.encode (tx.withScriptSig i s) : List UInt8) ≠ Codec.encode tx ∧
        Sha256d.hash (Codec.encode (tx.withScriptSig i s)).toByteArray =
          Sha256d.hash (Codec.encode tx).toByteArray) :=
  Transaction.txid_ne_or_collision (Transaction.withScriptSig_ne hx hs)

end DogeLib.Transaction
