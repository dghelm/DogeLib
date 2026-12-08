module

public import DogeLib.Block.Connect
public import DogeLib.Script.Proofs.Malleability
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Proofs: two accepted transactions with different IDs

This module states transaction malleability for the script checks of `ConnectBlock` in Dogecoin Core `v1.14.9`.
A transaction passes the script loop of `CheckInputs` (`checkInputScripts`, D114, lines 1482 to 1516).
A third party changes the `scriptSig` of one input, without a private key.
The changed transaction passes the same loop on the same coins, and it has another transaction ID.

The flags are `connectScriptFlags height`, for every height: `P2SH`, with `DERSIG` from height 1,034,383 and `CHECKLOCKTIMEVERIFY` from height 3,464,751 (D101, lines 1890 to 1904).
They are the flags of mainnet, where the CSV and SegWit deployments are not active.

- `connectScriptFlags_facts`: these flag sets are supported, have `P2SH`, and have neither `LOW_S` nor `NULLDUMMY`.
- `checkInputScripts_withScriptSig`: if the script loop passes, and the changed input is accepted, the loop passes on the changed transaction.
- `checkInputScripts_p2pkh_negateS`: the S twin of the signature of a P2PKH input, with `coreVerifier`.
- `checkInputScripts_p2pkh_extraPushes`: extra pushes before the signature of a P2PKH input.
- `checkInputScripts_multisig_dummy` and `checkInputScripts_p2shMultisig_dummy`: another dummy item of an `m`-of-`n` multisig input, bare or as a P2SH redeem script.

Each of the last four theorems has two conclusions.
The script loop passes on `tx.withScriptSig i s'`.
The two transaction IDs differ, or the base serializations of the two transactions are different byte strings with the same double SHA-256 digest.
The second alternative names those two byte strings. DogeLib does not assume that it is false.

## What the theorems do not say

`checkInputScripts` is the script loop only.
The theorems do not say that a block with the changed transaction is valid.
Its Merkle root, its size and its signature-operation count are those of another block.
The amounts and the outpoints are the same in both transactions, so `checkTxInputs` reads the same values.

The theorems do not cover relay policy. `DogeLib.Script.Proofs.Malleability` states which forms `LOW_S` and `NULLDUMMY` reject.
They are statements about the definitions. They do not say that the definitions match Core.
-/

@[expose] public section

namespace DogeLib.Block

open DogeLib.Transaction DogeLib.Script DogeLib.Serialization DogeLib.Cryptography.Hash

/-! ## The flags of `ConnectBlock` -/

/--
For every height, the script flags of the model `connectScriptFlags` are supported, have `P2SH`, and have neither `LOW_S` nor `NULLDUMMY`.
The model gives the flags of `ConnectBlock` on mainnet, without CSV and SegWit.
The flags are `P2SH`, with `DERSIG` from `BIP66Height` and `CHECKLOCKTIMEVERIFY` from `BIP65Height` (D101, lines 1890 to 1904).
-/
theorem connectScriptFlags_facts (height : Nat) :
    unsupportedFlagBits (connectScriptFlags height) = 0 ∧
      hasFlag (connectScriptFlags height) ScriptFlags.p2sh = true ∧
      hasFlag (connectScriptFlags height) ScriptFlags.lowS = false ∧
      hasFlag (connectScriptFlags height) ScriptFlags.nullDummy = false := by
  unfold connectScriptFlags
  split <;> split <;> decide

/-! ## The script loop, input by input -/

/-- An input context from `inputContext?` has the transaction and the index of the call, and its input is the list entry. -/
theorem inputContext?_eq_some {tx : Transaction} {j : Nat} {ctx : InputContext} (h : inputContext? tx j = some ctx) :
    ctx.tx = tx ∧ ctx.index = UInt32.ofNat j ∧ tx.inputs.val[j]? = some ctx.input := by
  unfold inputContext? at h
  split at h
  · rename_i hb
    cases h
    have hj : j < 2 ^ 32 := by omega
    refine ⟨rfl, rfl, ?_⟩
    simp [InputContext.input, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hj, hb.1]
  · cases h

/-- `inputContext?` succeeds for `withScriptSig` wherever it succeeds for the transaction: the bounds are the same. -/
theorem inputContext?_withScriptSig {tx : Transaction} {j : Nat} {ctx : InputContext}
    (h : inputContext? tx j = some ctx) (i : Nat) (s : Transaction.Script) :
    ∃ ctx', inputContext? (tx.withScriptSig i s) j = some ctx' := by
  unfold inputContext? at h ⊢
  split at h
  · rename_i hb
    have hb' : j < (tx.withScriptSig i s).inputs.val.length ∧ (tx.withScriptSig i s).inputs.val.length < 2 ^ 32 ∧
        (tx.withScriptSig i s).outputs.val.length < 2 ^ 32 := by simpa [Transaction.withScriptSig] using hb
    simp only [hb', and_self, ↓reduceDIte, Option.some.injEq, exists_eq']
  · cases h

/-- The script check of one input passes exactly when `inputContext?` gives a context and `verifyLegacySpend` accepts it. -/
theorem checkInputScript_eq_ok_iff {verify : SignatureVerifier} {flags : UInt32} {txIndex : Nat} {tx : Transaction}
    {j : Nat} {coin : Coin} :
    checkInputScript verify flags txIndex tx j coin = .ok () ↔
      ∃ ctx, inputContext? tx j = some ctx ∧
        verifyLegacySpend ctx coin.out.scriptPubKey flags verify = .accepted := by
  unfold checkInputScript
  cases inputContext? tx j with
  | none => simp
  | some ctx =>
    simp only [Option.some.injEq, exists_eq_left']
    cases verifyLegacySpend ctx coin.out.scriptPubKey flags verify with
    | accepted => simp
    | unsupported u => simp
    | rejected e =>
      simp only [reduceCtorEq, iff_false]
      split
      · split <;> simp
      · simp

/-- The script loop from input `j` passes exactly when the script check of each input passes. -/
theorem checkInputScripts_eq_ok_iff {verify : SignatureVerifier} {flags : UInt32} {txIndex : Nat} {tx : Transaction} :
    ∀ (coins : List Coin) (j : Nat),
      checkInputScripts verify flags txIndex tx j coins = .ok () ↔
        ∀ (k : Nat) (coin : Coin), coins[k]? = some coin →
          checkInputScript verify flags txIndex tx (j + k) coin = .ok ()
  | [], j => by simp [checkInputScripts]
  | coin :: rest, j => by
    rw [checkInputScripts]
    constructor
    · intro h k c hk
      cases hc : checkInputScript verify flags txIndex tx j coin with
      | error e => rw [hc] at h; cases h
      | ok u =>
        rw [hc] at h
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact hc
        | succ k =>
          have := (checkInputScripts_eq_ok_iff rest (j + 1)).mp h k c (by simpa using hk)
          rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
    · intro h
      have h0 := h 0 coin rfl
      rw [Nat.add_zero] at h0
      rw [h0]
      refine (checkInputScripts_eq_ok_iff rest (j + 1)).mpr fun k c hk => ?_
      have := h (k + 1) c (by simpa using hk)
      rwa [Nat.add_assoc, Nat.add_comm 1 k]

/--
**One changed `scriptSig`, whole transaction.**
Take a transaction whose script loop of `CheckInputs` passes on the coins `coins`, for a verifier and a flag set.
Replace the `scriptSig` of input `i` by `s`.
If `verifyLegacySpend` accepts input `i` of the changed transaction, the script loop passes on the changed transaction.
No other input is run again: its result reads no other `scriptSig` (`verifyLegacySpend_eq_of_allFields`).
-/
theorem checkInputScripts_withScriptSig {verify : SignatureVerifier} {flags : UInt32} {txIndex : Nat}
    {tx : Transaction} {coins : List Coin} {i : Nat} {s : Transaction.Script}
    (hall : checkInputScripts verify flags txIndex tx 0 coins = .ok ())
    (hi : ∀ ctx' coin, inputContext? (tx.withScriptSig i s) i = some ctx' → coins[i]? = some coin →
      verifyLegacySpend ctx' coin.out.scriptPubKey flags verify = .accepted) :
    checkInputScripts verify flags txIndex (tx.withScriptSig i s) 0 coins = .ok () := by
  rw [checkInputScripts_eq_ok_iff] at hall ⊢
  intro k coin hk
  obtain ⟨ctx, hctx, hacc⟩ := checkInputScript_eq_ok_iff.mp (hall k coin hk)
  obtain ⟨ctx', hctx'⟩ := inputContext?_withScriptSig hctx i s
  refine checkInputScript_eq_ok_iff.mpr ⟨ctx', hctx', ?_⟩
  simp only [Nat.zero_add] at hctx hctx'
  by_cases hki : i = k
  · subst hki
    exact hi ctx' coin hctx' hk
  · obtain ⟨ht, hx, hin⟩ := inputContext?_eq_some hctx
    obtain ⟨ht', hx', hin'⟩ := inputContext?_eq_some hctx'
    rw [← hacc]
    refine verifyLegacySpend_eq_of_allFields ?_ (hx'.trans hx.symm) ?_ _ _ _
    · rw [ht, ht', legacyAllFields_withScriptSig]
    · rw [Transaction.withScriptSig_getElem?_ne tx hki, hin] at hin'
      exact congrArg TxIn.scriptSig (Option.some.inj hin').symm

/-- For a transaction whose script loop passes: each input with a coin has a context that `verifyLegacySpend` accepts. -/
theorem verifyLegacySpend_of_checkInputScripts {verify : SignatureVerifier} {flags : UInt32} {txIndex : Nat}
    {tx : Transaction} {coins : List Coin} {i : Nat} {coin : Coin}
    (hall : checkInputScripts verify flags txIndex tx 0 coins = .ok ()) (hcoin : coins[i]? = some coin) :
    ∃ ctx, inputContext? tx i = some ctx ∧
      verifyLegacySpend ctx coin.out.scriptPubKey flags verify = .accepted := by
  have := (checkInputScripts_eq_ok_iff coins 0).mp hall i coin hcoin
  rw [Nat.zero_add] at this
  exact checkInputScript_eq_ok_iff.mp this

/-! ## Two accepted transactions with different IDs -/

section Headline

variable {height txIndex : Nat} {tx : Transaction} {coins : List Coin} {i : Nat} {txin : TxIn} {coin : Coin}
  {s' : Transaction.Script}

/--
The common part of the theorems below.
Take a transaction whose script loop passes at the flags of `ConnectBlock`, an input `i` with its coin, and a replacement `scriptSig` `s'`.
Assume that `verifyLegacySpend` accepts the changed input whenever it accepts the old one, and that `s'` is not the old `scriptSig`.
Then the script loop passes on the changed transaction.
The two transaction IDs differ, or the two base serializations have the same double SHA-256 digest.
-/
theorem malleated_of_input {verify : SignatureVerifier}
    (hin : tx.inputs.val[i]? = some txin) (hcoin : coins[i]? = some coin)
    (hall : checkInputScripts verify (connectScriptFlags height) txIndex tx 0 coins = .ok ())
    (hstep : ∀ ctx ctx' : InputContext, ctx.tx = tx → ctx'.tx = tx.withScriptSig i s' → ctx'.index = ctx.index →
      ctx.input = txin → ctx'.input.scriptSig = s' →
      verifyLegacySpend ctx coin.out.scriptPubKey (connectScriptFlags height) verify = .accepted →
      verifyLegacySpend ctx' coin.out.scriptPubKey (connectScriptFlags height) verify = .accepted ∧
        txin.scriptSig ≠ s') :
    checkInputScripts verify (connectScriptFlags height) txIndex (tx.withScriptSig i s') 0 coins = .ok () ∧
      ((tx.withScriptSig i s').txid ≠ tx.txid ∨
        ((Codec.encode (tx.withScriptSig i s') : List UInt8) ≠ Codec.encode tx ∧
          Sha256d.hash (Codec.encode (tx.withScriptSig i s')).toByteArray =
            Sha256d.hash (Codec.encode tx).toByteArray)) := by
  obtain ⟨ctx, hctx, hacc⟩ := verifyLegacySpend_of_checkInputScripts hall hcoin
  obtain ⟨ctx', hctx'⟩ := inputContext?_withScriptSig hctx i s'
  obtain ⟨ht, hx, hi⟩ := inputContext?_eq_some hctx
  obtain ⟨ht', hx', hi'⟩ := inputContext?_eq_some hctx'
  have hinput : ctx.input = txin := by rw [hin] at hi; exact (Option.some.inj hi).symm
  have hsig : ctx'.input.scriptSig = s' := by
    rw [Transaction.withScriptSig_getElem?, hin] at hi'
    simp only [Option.map_some, Option.some.injEq] at hi'
    rw [← hi']
  obtain ⟨hacc', hne⟩ := hstep ctx ctx' ht ht' (hx'.trans hx.symm) hinput hsig hacc
  refine ⟨checkInputScripts_withScriptSig hall fun c co hc hco => ?_,
    Transaction.withScriptSig_txid_ne_or_collision hin hne⟩
  rw [hctx'] at hc
  rw [hcoin] at hco
  cases hc
  cases hco
  exact hacc'

/--
**Malleability by the S twin.**
Take a transaction whose script loop of `CheckInputs` passes with `coreVerifier` at the flags of `ConnectBlock`, at any height.
Input `i` spends a P2PKH output for 20 bytes `h`, and its `scriptSig` pushes `sig` and `key`.
Let `s'` push `negateS sig` and `key`. Neither signature is the 20 bytes `h` (`verifyLegacySpend_p2pkh_negateS`).

Then the script loop passes on the transaction with `s'` at input `i`, on the same coins.
The two transaction IDs differ, or the two base serializations have the same double SHA-256 digest.
-/
@[theorem_tag property]
theorem checkInputScripts_p2pkh_negateS {h sig key : List UInt8}
    (hin : tx.inputs.val[i]? = some txin) (hcoin : coins[i]? = some coin)
    (hspk : coin.out.scriptPubKey.bytes.val = p2pkhScriptPubKey h) (hh : h.length = 20)
    (hss : txin.scriptSig.bytes.val = pushScript [sig, key]) (hs' : s'.bytes.val = pushScript [negateS sig, key])
    (hne : sig ≠ h) (hne' : negateS sig ≠ h)
    (hall : checkInputScripts coreVerifier (connectScriptFlags height) txIndex tx 0 coins = .ok ()) :
    checkInputScripts coreVerifier (connectScriptFlags height) txIndex (tx.withScriptSig i s') 0 coins = .ok () ∧
      ((tx.withScriptSig i s').txid ≠ tx.txid ∨
        ((Codec.encode (tx.withScriptSig i s') : List UInt8) ≠ Codec.encode tx ∧
          Sha256d.hash (Codec.encode (tx.withScriptSig i s')).toByteArray =
            Sha256d.hash (Codec.encode tx).toByteArray)) := by
  obtain ⟨hf, -, hlow, -⟩ := connectScriptFlags_facts height
  refine malleated_of_input hin hcoin hall fun ctx ctx' ht ht' hx hinput hsig hacc => ?_
  have hssc : ctx.input.scriptSig.bytes.val = pushScript [sig, key] := by rw [hinput, hss]
  have hssc' : ctx'.input.scriptSig.bytes.val = pushScript [negateS sig, key] := by rw [hsig, hs']
  obtain ⟨hacc', hneq⟩ := verifyLegacySpend_p2pkh_negateS hf hlow hh hspk hssc
    (by rw [ht, ht', legacyAllFields_withScriptSig]) hx hssc' hne hne' hacc
  refine ⟨hacc', fun he => ?_⟩
  have hfit := fits_of_verifyLegacySpend_accepted hf hssc hacc
  have hfit' := fits_of_verifyLegacySpend_accepted hf hssc' hacc'
  have := pushScript_injective_of_fits hfit' hfit (by rw [← hs', ← hss, he])
  exact hneq (List.cons.inj this).1

/--
**Malleability by extra pushes.**
Take a transaction whose script loop of `CheckInputs` passes at the flags of `ConnectBlock`, at any height, for any verifier.
Input `i` spends a P2PKH output for 20 bytes `h`, and its `scriptSig` pushes `sig` and `key`.
Let `s'` push the items of `extra` first, at least one, within Core's limits (`verifyLegacySpend_p2pkh_extraPushes`).
Then the script loop passes on the transaction with `s'` at input `i`, on the same coins.
The two transaction IDs differ, or the two base serializations have the same double SHA-256 digest.
-/
@[theorem_tag property]
theorem checkInputScripts_p2pkh_extraPushes {verify : SignatureVerifier} {h sig key : List UInt8}
    {extra : List (List UInt8)}
    (hin : tx.inputs.val[i]? = some txin) (hcoin : coins[i]? = some coin)
    (hspk : coin.out.scriptPubKey.bytes.val = p2pkhScriptPubKey h) (hh : h.length = 20)
    (hss : txin.scriptSig.bytes.val = pushScript [sig, key])
    (hs' : s'.bytes.val = pushScript (extra ++ [sig, key])) (hextra : extra ≠ [])
    (hitem : ∀ x ∈ extra, x.length ≤ maxScriptElementSize) (hcount : extra.length + 4 ≤ maxStackItems)
    (hsize : (pushScript (extra ++ [sig, key])).length ≤ maxScriptSize)
    (hall : checkInputScripts verify (connectScriptFlags height) txIndex tx 0 coins = .ok ()) :
    checkInputScripts verify (connectScriptFlags height) txIndex (tx.withScriptSig i s') 0 coins = .ok () ∧
      ((tx.withScriptSig i s').txid ≠ tx.txid ∨
        ((Codec.encode (tx.withScriptSig i s') : List UInt8) ≠ Codec.encode tx ∧
          Sha256d.hash (Codec.encode (tx.withScriptSig i s')).toByteArray =
            Sha256d.hash (Codec.encode tx).toByteArray)) := by
  obtain ⟨hf, -, -, -⟩ := connectScriptFlags_facts height
  refine malleated_of_input hin hcoin hall fun ctx ctx' ht ht' hx hinput hsig hacc => ?_
  have hssc : ctx.input.scriptSig.bytes.val = pushScript [sig, key] := by rw [hinput, hss]
  have hssc' : ctx'.input.scriptSig.bytes.val = pushScript (extra ++ [sig, key]) := by rw [hsig, hs']
  have hacc' := verifyLegacySpend_p2pkh_extraPushes hf hh hspk hssc
    (by rw [ht, ht', legacyAllFields_withScriptSig]) hx hssc' hitem hcount hsize hacc
  refine ⟨hacc', fun he => ?_⟩
  have hfit := fits_of_verifyLegacySpend_accepted hf hssc hacc
  have hfit' := fits_of_verifyLegacySpend_accepted hf hssc' hacc'
  have := congrArg List.length (pushScript_injective_of_fits hfit' hfit (by rw [← hs', ← hss, he]))
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  exact hextra (List.length_eq_zero_iff.mp (by omega))

/--
**Malleability by the dummy item, bare multisig.**
Take a transaction whose script loop of `CheckInputs` passes at the flags of `ConnectBlock`, at any height, for any verifier.
Input `i` spends an `m`-of-`n` multisig output with `1 ≤ m ≤ n ≤ 16`, and its `scriptSig` pushes `dummy` and `m` signatures.
Let `s'` push another item `dummy'` in the place of `dummy`, within Core's limits (`verifyLegacySpend_multisig_dummy`).
Then the script loop passes on the transaction with `s'` at input `i`, on the same coins.
The two transaction IDs differ, or the two base serializations have the same double SHA-256 digest.
-/
@[theorem_tag property]
theorem checkInputScripts_multisig_dummy {verify : SignatureVerifier} {m : Nat} {keys sigs : List (List UInt8)}
    {dummy dummy' : List UInt8}
    (hin : tx.inputs.val[i]? = some txin) (hcoin : coins[i]? = some coin)
    (hspk : coin.out.scriptPubKey.bytes.val = multisigScript m keys)
    (hm1 : 1 ≤ m) (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m)
    (hss : txin.scriptSig.bytes.val = pushScript (dummy :: sigs))
    (hs' : s'.bytes.val = pushScript (dummy' :: sigs)) (hdummy : dummy' ≠ dummy)
    (hitem : dummy'.length ≤ maxScriptElementSize)
    (hsize : (pushScript (dummy' :: sigs)).length ≤ maxScriptSize)
    (hall : checkInputScripts verify (connectScriptFlags height) txIndex tx 0 coins = .ok ()) :
    checkInputScripts verify (connectScriptFlags height) txIndex (tx.withScriptSig i s') 0 coins = .ok () ∧
      ((tx.withScriptSig i s').txid ≠ tx.txid ∨
        ((Codec.encode (tx.withScriptSig i s') : List UInt8) ≠ Codec.encode tx ∧
          Sha256d.hash (Codec.encode (tx.withScriptSig i s')).toByteArray =
            Sha256d.hash (Codec.encode tx).toByteArray)) := by
  obtain ⟨hf, -, -, hnd⟩ := connectScriptFlags_facts height
  refine malleated_of_input hin hcoin hall fun ctx ctx' ht ht' hx hinput hsig hacc => ?_
  have hssc : ctx.input.scriptSig.bytes.val = pushScript (dummy :: sigs) := by rw [hinput, hss]
  have hssc' : ctx'.input.scriptSig.bytes.val = pushScript (dummy' :: sigs) := by rw [hsig, hs']
  have hacc' := verifyLegacySpend_multisig_dummy hf hnd hm1 hmn hn hsigs hspk hssc
    (by rw [ht, ht', legacyAllFields_withScriptSig]) hx hssc' hitem hsize hacc
  refine ⟨hacc', fun he => ?_⟩
  have hfit := fits_of_verifyLegacySpend_accepted hf hssc hacc
  have hfit' := fits_of_verifyLegacySpend_accepted hf hssc' hacc'
  have := pushScript_injective_of_fits hfit' hfit (by rw [← hs', ← hss, he])
  exact hdummy (List.cons.inj this).1

/--
**Malleability by the dummy item, P2SH multisig.**
Take a transaction whose script loop of `CheckInputs` passes at the flags of `ConnectBlock`, at any height, for any verifier.
Input `i` spends a P2SH output that commits to the `m`-of-`n` multisig script, with `1 ≤ m ≤ n ≤ 16`.
Its `scriptSig` pushes `dummy`, `m` signatures and the multisig script as the redeem script.
Let `s'` push another item `dummy'` in the place of `dummy`, within Core's limits (`verifyLegacySpend_p2shMultisig_dummy`).

Then the script loop passes on the transaction with `s'` at input `i`, on the same coins.
The two transaction IDs differ, or the two base serializations have the same double SHA-256 digest.
-/
@[theorem_tag property]
theorem checkInputScripts_p2shMultisig_dummy {verify : SignatureVerifier} {m : Nat}
    {keys sigs : List (List UInt8)} {dummy dummy' : List UInt8}
    (hin : tx.inputs.val[i]? = some txin) (hcoin : coins[i]? = some coin)
    (hspk : coin.out.scriptPubKey.bytes.val = p2shScriptPubKey (multisigScript m keys))
    (hm1 : 1 ≤ m) (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m)
    (hss : txin.scriptSig.bytes.val = pushScript (dummy :: sigs ++ [multisigScript m keys]))
    (hs' : s'.bytes.val = pushScript (dummy' :: sigs ++ [multisigScript m keys])) (hdummy : dummy' ≠ dummy)
    (hitem : dummy'.length ≤ maxScriptElementSize)
    (hsize : (pushScript (dummy' :: sigs ++ [multisigScript m keys])).length ≤ maxScriptSize)
    (hall : checkInputScripts verify (connectScriptFlags height) txIndex tx 0 coins = .ok ()) :
    checkInputScripts verify (connectScriptFlags height) txIndex (tx.withScriptSig i s') 0 coins = .ok () ∧
      ((tx.withScriptSig i s').txid ≠ tx.txid ∨
        ((Codec.encode (tx.withScriptSig i s') : List UInt8) ≠ Codec.encode tx ∧
          Sha256d.hash (Codec.encode (tx.withScriptSig i s')).toByteArray =
            Sha256d.hash (Codec.encode tx).toByteArray)) := by
  obtain ⟨hf, hp, -, hnd⟩ := connectScriptFlags_facts height
  refine malleated_of_input hin hcoin hall fun ctx ctx' ht ht' hx hinput hsig hacc => ?_
  have hssc : ctx.input.scriptSig.bytes.val = pushScript (dummy :: sigs ++ [multisigScript m keys]) := by
    rw [hinput, hss]
  have hssc' : ctx'.input.scriptSig.bytes.val = pushScript (dummy' :: sigs ++ [multisigScript m keys]) := by
    rw [hsig, hs']
  have hacc' := verifyLegacySpend_p2shMultisig_dummy hf hp hnd hm1 hmn hn hsigs hspk hssc
    (by rw [ht, ht', legacyAllFields_withScriptSig]) hx hssc' hitem hsize hacc
  refine ⟨hacc', fun he => ?_⟩
  have hfit := fits_of_verifyLegacySpend_accepted hf hssc hacc
  have hfit' := fits_of_verifyLegacySpend_accepted hf hssc' hacc'
  have := pushScript_injective_of_fits hfit' hfit (by rw [← hs', ← hss, he])
  exact hdummy (List.cons.inj this).1

end Headline

end DogeLib.Block
