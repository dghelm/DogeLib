module

public import DogeLib.Cryptography.Proofs.Secp256k1.Ecdsa
public import DogeLib.Script.Proofs.FixedDigest
public import DogeLib.Transaction.Proofs.Malleability
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Proofs: changes of a `scriptSig` that keep an input accepted

A transaction is *malleable* when a change of its bytes keeps it acceptable and changes its transaction ID.
`DogeLib.Transaction.Proofs.Malleability` shows that a `scriptSig` is in the ID and in no legacy digest.
This module names three changes of a `scriptSig` that keep `verifyLegacySpend` at `accepted`, under flag sets without `LOW_S` or `NULLDUMMY`.
`DogeLib.Block.Proofs.Malleability` states them at the flags of `ConnectBlock`, with the transaction IDs.

The subject is Core's `VerifyScript` as the specification models it, for a third party that holds no private key.
Relay policy is a separate subject. The last section says which of these changes it rejects.

## An input reads no other `scriptSig`

- `transactionChecker_eq_of_allFields`: two transactions that differ at most in their scriptSigs have the same `transactionChecker`.
- `verifyLegacySpend_eq_of_allFields`: an input with the same `scriptSig` in both has the same result in both.
  So a change of one input's `scriptSig` changes the result of no other input, for every script and flag set.

## Results of two templates

Each `scriptSig` is `pushScript` of its items: one `CScript() << item` push for each item.

- `evalScript_pushScript_exact`: `pushScript items` on the empty stack succeeds exactly when `PushScriptFits items` holds, with the final stack `items`.
  `PushScriptFits` is Core's limits: 10,000 bytes for the script, 520 bytes for an item and 1,000 items.
- `verifyScript_p2pkh`: for the Pay to Public Key Hash (P2PKH) script, `verifyScript` is `p2pkhVerdict`, which reads the signature, the key and the checker.
- `verifyScript_multisig` and `verifyScript_p2shMultisig`: for the `m`-of-`n` multisig script, bare or as a P2SH redeem script, `verifyScript` is `multisigVerdict`.
- `effectiveScriptCode_p2pkh`: `FindAndDelete` removes nothing from the P2PKH script of `h`, for a signature other than the 20 bytes `h`.

## Three changes

- `verifyLegacySpend_p2pkh_negateS`: the *S twin*. `negateS sig` is `sig` with S replaced by `n - S`, in strict DER.
  Without `LOW_S`, a P2PKH input that `coreVerifier` accepts with `sig` is accepted with `negateS sig`.
  Core's `CPubKey::Verify` replaces a high S by `n - S` before the curve check (D50, line 184), so no property of the curve is used.
- `verifyLegacySpend_p2pkh_extraPushes`: extra pushes before the signature of a P2PKH input. The script leaves them on the stack and reads none of them.
- `verifyLegacySpend_multisig_dummy` and `verifyLegacySpend_p2shMultisig_dummy`: without `NULLDUMMY`, another dummy item of a multisig input, bare or P2SH.
  `OP_CHECKMULTISIG` pops one item more than it uses (D3, lines 1004 to 1014).

Each theorem takes two input contexts with the same index, whose transactions differ at most in their scriptSigs.
The second and the third hold for every verifier.

## The policy flags

- `verifyScript_p2pkh_lowS`: with `LOW_S` added, an accepted P2PKH spend whose signature has a high S gives `SIG_HIGH_S`.
  `checkLowS_negateS` shows that the S twin of a low-S signature has a high S.
- `verifyScript_multisig_nullDummy`: with `NULLDUMMY` added, an accepted multisig spend with a dummy item that is not empty gives `SIG_NULLDUMMY`.

At the pin, `LOW_S` and `NULLDUMMY` are in `STANDARD_SCRIPT_VERIFY_FLAGS` (D116, `src/policy/policy.h`, lines 88 to 102), which the mempool uses.
`ConnectBlock` sets neither on mainnet (D101, lines 1890 to 1917): `NULLDUMMY` comes only with the SegWit deployment.
So both theorems are about relay policy, and the three changes above are about consensus.
Neither flag rejects every change above: `negateS` of a high-S signature has a low S, and an empty dummy item passes `NULLDUMMY`.

Core rejects extra pushes through `CLEANSTACK` (D3, lines 1505 to 1513), which is also in the standard flags only.
`CLEANSTACK` is outside `supportedFlags`, so `verifyScript` is `unsupported` with it, and no theorem here states that rejection.
The push-only rule for a `scriptSig` is `IsStandardTx` (D118, `src/policy/policy.cpp`, lines 89 to 92). The three changes keep a `scriptSig` push-only.

## What the theorems do not say

They do not say that these are all the changes that keep an input accepted.
They cover two output templates, and no other script.
They are statements about the definitions. They do not say that the definitions match Core.
`tests/KnownAnswers/Malleability.lean` compares one spend and its S twin with Core's verdicts.
-/

@[expose] public section

namespace DogeLib.Script

open DogeLib.Transaction DogeLib.Cryptography.Secp256k1

/-! ## The checker reads no `scriptSig` -/

/--
For every input index and verifier: two transactions that differ at most in their scriptSigs have the same `transactionChecker`.
The signature check uses the legacy digest, which reads no `scriptSig`.
The lock-time and sequence checks read the lock time, the version and the sequence of the input.
-/
theorem transactionChecker_eq_of_allFields {tx tx' : Transaction} (n : UInt32) (verify : SignatureVerifier)
    (hf : legacyAllFields tx = legacyAllFields tx') :
    transactionChecker tx n verify = transactionChecker tx' n verify := by
  obtain ⟨hv, hl, -, -, -⟩ := (legacyAllFields_eq_iff tx tx').mp hf
  have hn := signedFields_getElem?_of_allFields hf n.toNat
  have hs : (tx.inputs.val[n.toNat]?).map (·.sequence) = (tx'.inputs.val[n.toNat]?).map (·.sequence) := by
    have := congrArg (Option.map Prod.snd) hn
    simpa [TxIn.signedFields, Function.comp_def] using this
  have hmap : ∀ g : UInt32 → Bool, (tx.inputs.val[n.toNat]?).map (fun i => g i.sequence) =
      (tx'.inputs.val[n.toNat]?).map (fun i => g i.sequence) := by
    intro g
    have := congrArg (Option.map g) hs
    simpa [Function.comp_def] using this
  simp only [transactionChecker, SignatureChecker.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext sig pubKey code
    simp only [fun sc h => legacySignatureHash_eq_of_scriptSigs sc tx tx' n h hf]
  · funext k
    rw [hl]
    exact hmap fun q => lockTimeSatisfied tx'.lockTime q k
  · funext k
    rw [hv]
    exact hmap fun q => sequenceSatisfied tx'.version q k

/--
**An input's result reads no other `scriptSig`.**
Take two input contexts with the same index, whose transactions differ at most in their scriptSigs.
If the selected input has the same `scriptSig` in both, `verifyLegacySpend` gives the same result for both.
This holds for every previous `scriptPubKey`, flag set and verifier.
-/
@[theorem_tag property]
theorem verifyLegacySpend_eq_of_allFields {ctx ctx' : InputContext}
    (hf : legacyAllFields ctx.tx = legacyAllFields ctx'.tx) (hi : ctx.index = ctx'.index)
    (hss : ctx.input.scriptSig = ctx'.input.scriptSig) (spk : Transaction.Script) (flags : UInt32)
    (verify : SignatureVerifier) :
    verifyLegacySpend ctx spk flags verify = verifyLegacySpend ctx' spk flags verify := by
  unfold verifyLegacySpend
  rw [transactionChecker_eq_of_allFields ctx.index verify hf, hi, hss]

/-! ## Pushes within Core's limits -/

/--
The pushes of `items` fit after the state `s`.
Each item has at most 520 bytes, `MAX_SCRIPT_ELEMENT_SIZE`.
After the pushes, the two stacks together hold at most 1,000 items.
-/
def PushesFit (s : ExecState) (items : List (List UInt8)) : Prop :=
  (∀ x ∈ items, x.length ≤ maxScriptElementSize) ∧
    (items = [] ∨ s.stack.length + s.altstack.length + items.length ≤ maxStackItems)

variable {checker : Option SignatureChecker} {flags : UInt32} {script : List UInt8}

/--
Take a checker, a flag set and a script shorter than 2^32 bytes.
Take a state in an executing branch, with an opcode count of at most 201, at a cursor where `pushScript items` starts.
If the pushes fit (`PushesFit`), the loop continues after them with `items` added to the main stack.
Otherwise the loop gives a rejection.
-/
theorem evalLoop_pushScript_exact (hlen : script.length < 2 ^ 32) :
    ∀ (items : List (List UInt8)) (s : ExecState) (tail : List UInt8),
      script.drop s.pc = pushScript items ++ tail → s.fExec = true → s.opCount ≤ maxOpsPerScript →
      (PushesFit s items ∧
          evalLoop checker flags script s =
            evalLoop checker flags script
              { s with pc := s.pc + (pushScript items).length, stack := s.stack ++ items }) ∨
        (¬PushesFit s items ∧ ∃ e, evalLoop checker flags script s = .rejected e)
  | [], s, tail, _, _, _ => .inl ⟨⟨by simp, .inl rfl⟩, by simp [pushScript]⟩
  | P :: ks, s, tail, hd, hx, hops => by
    have hd' : script.drop s.pc = pushEncoding P ++ (pushScript ks ++ tail) := by
      simpa [pushScript] using hd
    have hP : P.length < 2 ^ 32 := by
      have := congrArg List.length hd'
      simp only [List.length_drop, List.length_append, pushEncoding] at this
      omega
    obtain ⟨o, lf, hh, henc⟩ := pushHeader_encoding P hP
    obtain ⟨o', lf', hh', ho⟩ := pushHeader_opcode_le P.length
    rw [hh] at hh'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hh'
    obtain ⟨hcount, hdis⟩ := pushOpcode_facts o ho
    have hb : pushEncoding P = o :: lf ++ P := by simp [pushEncoding, hh]
    have hread : readInstruction script s.pc =
        .instruction ⟨o, pushEncoding P, P, s.pc + (pushEncoding P).length⟩ :=
      readInstruction_eq_instruction_iff.mpr ⟨lf, pushScript ks ++ tail, henc, hb, hd', rfl⟩
    rw [evalLoop_instruction hread]
    by_cases hp : maxScriptElementSize < P.length
    · refine .inr ⟨fun hfit => ?_, .pushSize, by rw [evalInstruction_pushSize hp]⟩
      exact absurd (hfit.1 P (by simp)) (Nat.not_le.mpr hp)
    rw [evalInstruction_exec hx (Nat.not_lt.mp hp) (by rw [hcount]; exact hops) hdis, execOpcode_push ho]
    dsimp only
    by_cases hst : maxStackItems < (s.stack ++ [P]).length + s.altstack.length
    · refine .inr ⟨fun hfit => ?_, .stackSize, by simp only [hst, ↓reduceIte]⟩
      rcases hfit.2 with h | h
      · cases h
      · simp only [List.length_append, List.length_cons, List.length_nil] at hst h
        omega
    · simp only [hst, ↓reduceIte]
      have hd'' : script.drop (s.pc + (pushEncoding P).length) = pushScript ks ++ tail := by
        rw [← List.drop_drop, hd', List.drop_left]
      have hiff : PushesFit s (P :: ks) ↔
          PushesFit
            { s with opCount := countOp o s.opCount, stack := s.stack ++ [P], pc := s.pc + (pushEncoding P).length }
            ks := by
        simp only [PushesFit, List.mem_cons, forall_eq_or_imp, List.length_append, List.length_cons,
          List.length_nil, reduceCtorEq, false_or] at hst ⊢
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩
          exact ⟨h1, .inr (by omega)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨Nat.not_lt.mp hp, h1⟩, ?_⟩
          rcases h2 with h2 | h2
          · subst h2; simp only [List.length_nil]; omega
          · omega
      rcases evalLoop_pushScript_exact hlen ks
          { s with opCount := countOp o s.opCount, stack := s.stack ++ [P], pc := s.pc + (pushEncoding P).length }
          tail hd'' hx (by rw [hcount]; exact hops) with ⟨hfit, he⟩ | ⟨hfit, e, he⟩
      · refine .inl ⟨hiff.mpr hfit, ?_⟩
        rw [he]
        simp only [hcount, pushScript, List.map_cons, List.flatten_cons, List.length_append, List.append_assoc,
          List.singleton_append, Nat.add_assoc]
      · exact .inr ⟨fun h => hfit (hiff.mp h), e, he⟩

/--
The script `pushScript items` fits Core's limits when it runs on an empty stack.
The script has at most 10,000 bytes, each item has at most 520 bytes, and there are at most 1,000 items.
-/
structure PushScriptFits (items : List (List UInt8)) : Prop where
  /-- The script has at most `MAX_SCRIPT_SIZE` bytes. -/
  size : (pushScript items).length ≤ maxScriptSize
  /-- Each item has at most `MAX_SCRIPT_ELEMENT_SIZE` bytes. -/
  item : ∀ x ∈ items, x.length ≤ maxScriptElementSize
  /-- At most 1,000 items, the limit of the stacks. -/
  count : items.length ≤ maxStackItems

/--
For every checker, supported flag set and list of items: `pushScript items` on the empty stack succeeds exactly when `PushScriptFits items` holds.
Then the final stack is `items`. Otherwise the result is a rejection.
-/
theorem evalScript_pushScript_exact (hf : unsupportedFlagBits flags = 0) (items : List (List UInt8)) :
    (PushScriptFits items ∧ ∃ s, evalScript checker flags (pushScript items) [] = .ok s ∧ s.stack = items) ∨
      (¬PushScriptFits items ∧ ∃ e, evalScript checker flags (pushScript items) [] = .rejected e) := by
  unfold evalScript
  simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte]
  split
  · rename_i hsz
    exact .inr ⟨fun h => absurd h.size (Nat.not_le.mpr hsz), _, rfl⟩
  · rename_i hsz
    have hlen : (pushScript items).length < 2 ^ 32 := by simp only [maxScriptSize] at hsz; omega
    rcases evalLoop_pushScript_exact (checker := checker) (flags := flags) hlen items (ExecState.init []) []
        (by simp [ExecState.init]) rfl (by simp [ExecState.init]) with ⟨hfit, he⟩ | ⟨hfit, e, he⟩
    · refine .inl ⟨⟨Nat.not_lt.mp hsz, hfit.1, ?_⟩, ?_⟩
      · rcases hfit.2 with h | h
        · subst h; simp
        · simpa [ExecState.init] using h
      · rw [he, evalLoop_atEnd (by simp [ExecState.init])]
        simp [ExecState.init]
    · refine .inr ⟨fun h => hfit ⟨h.item, .inr ?_⟩, e, he⟩
      simpa [ExecState.init] using h.count

/-- For every checker, supported flag set and list of items that fits: `pushScript items` on the empty stack succeeds with the stack `items`. -/
theorem evalScript_pushScript_of_fits (hf : unsupportedFlagBits flags = 0) {items : List (List UInt8)}
    (h : PushScriptFits items) : ∃ s, evalScript checker flags (pushScript items) [] = .ok s ∧ s.stack = items := by
  rcases evalScript_pushScript_exact (checker := checker) hf items with ⟨-, h'⟩ | ⟨hn, -⟩
  · exact h'
  · exact absurd h hn

/--
Take a checker, a supported flag set and a list of items.
If `pushScript items` on the empty stack succeeds, the items fit and the final stack is `items`.
-/
theorem fits_of_evalScript_pushScript (hf : unsupportedFlagBits flags = 0) {items : List (List UInt8)}
    {s : ExecState} (h : evalScript checker flags (pushScript items) [] = .ok s) :
    PushScriptFits items ∧ s.stack = items := by
  rcases evalScript_pushScript_exact (checker := checker) hf items with ⟨hfit, s', hs', hst⟩ | ⟨-, e, he⟩
  · rw [hs'] at h; cases h; exact ⟨hfit, hst⟩
  · rw [he] at h; cases h

/-! ## Pay to Public Key Hash -/

/--
The result of the P2PKH script of `h` on a stack whose top items are `sig` and `key`, as `verifyScript_p2pkh` states it.
`OP_EQUALVERIFY` compares the HASH160 digest of `key` with `h`.
`OP_CHECKSIG` then runs the two encoding checks and the checker, on the script code with the push of `sig` removed.
-/
def p2pkhVerdict (c : SignatureChecker) (flags : UInt32) (h sig key : List UInt8) : VerifyResult :=
  if (Cryptography.Hash.hash160 ⟨key.toArray⟩).toList = h then
    match checkSignatureEncoding sig flags with
    | .error e => .rejected e
    | .ok () =>
      match checkPubKeyEncoding key flags with
      | .error e => .rejected e
      | .ok () =>
        match c.checkSig sig key (effectiveScriptCode (p2pkhScriptPubKey h) 0 [sig]) with
        | none => .unsupported (.signatureOpcode 0xac)
        | some ok => if ok then .accepted else .rejected .evalFalse
  else .rejected .equalVerify

/--
Take a checker, a supported flag set, 20 bytes `h`, and a stack `below ++ [sig, key]` with at most 996 items in `below`.
The P2PKH script of `h`, followed by Core's test of the top item, gives `p2pkhVerdict`.
The items of `below` stay on the stack, and no opcode reads them.
-/
theorem finishEval_p2pkh {c : SignatureChecker} {h sig key : List UInt8} {below : List (List UInt8)}
    (hf : unsupportedFlagBits flags = 0) (hh : h.length = 20) (hbelow : below.length + 4 ≤ maxStackItems) :
    finishEval (evalScript (some c) flags (p2pkhScriptPubKey h) (below ++ [sig, key])) =
      p2pkhVerdict c flags h sig key := by
  have hlen : (p2pkhScriptPubKey h).length = 25 := by simp [p2pkhScriptPubKey, hh]
  have hsz : ¬maxScriptSize < (p2pkhScriptPubKey h).length := by rw [hlen]; decide
  have hpush : pushEncoding h = 0x14 :: h := by rw [pushEncoding_small (by omega), hh]; rfl
  have hd23 : (p2pkhScriptPubKey h).drop 23 = [0x88, 0xac] :=
    List.drop_left' (l₁ := 0x76 :: 0xa9 :: 0x14 :: h) (by simp [hh])
  have hd24 : (p2pkhScriptPubKey h).drop 24 = [0xac] := by
    rw [show 24 = 23 + 1 from rfl, ← List.drop_drop, hd23]; rfl
  have hlim : ∀ k, k ≤ 4 → ¬maxStackItems < below.length + k := fun k hk => by omega
  unfold evalScript
  simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte, hsz]
  -- OP_DUP
  rw [evalLoop_op (op := 0x76) (rest := 0xa9 :: 0x14 :: (h ++ [0x88, 0xac])) (by simp [p2pkhScriptPubKey, ExecState.init])
    (by decide) (Or.inl rfl) (by simp [countOp, ExecState.init, maxOpsPerScript]) (by decide)]
  rw [execOpcode_dup (rest := below ++ [sig]) (x := key) (by simp [ExecState.init])]
  simp only [ExecState.init, List.length_append, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add,
    hlim 3 (by omega), ↓reduceIte]
  -- OP_HASH160
  rw [evalLoop_op (op := 0xa9) (rest := 0x14 :: (h ++ [0x88, 0xac])) (by simp [p2pkhScriptPubKey])
    (by decide) (Or.inl rfl) (by simp [countOp, maxOpsPerScript]) (by decide)]
  rw [execOpcode_hash160 (rest := below ++ [sig, key]) (x := key) (by simp)]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add,
    hlim 3 (by omega), ↓reduceIte]
  -- the push of `h`
  rw [evalLoop_instruction (readInstruction_push (d := h) (rest := [0x88, 0xac])
    (by simp [p2pkhScriptPubKey, hpush]) (by omega))]
  rw [evalInstruction_exec rfl (by simp [maxScriptElementSize, hh]) (by simp [hh, countOp, maxOpsPerScript])
      (by simp [hh, isDisabled]),
    execOpcode_push (by simp [hh])]
  simp only [hh, List.length_append, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add,
    hlim 4 (by omega), ↓reduceIte]
  -- OP_EQUALVERIFY
  rw [evalLoop_op (op := 0x88) (rest := [0xac]) hd23
    (by decide) (Or.inl rfl) (by simp [countOp, maxOpsPerScript]) (by decide)]
  unfold p2pkhVerdict
  by_cases heq : (Cryptography.Hash.hash160 ⟨key.toArray⟩).toList = h
  · rw [heq, execOpcode_equalVerify_eq (rest := below ++ [sig, key]) (x := h) (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add,
      hlim 2 (by omega), ↓reduceIte]
    -- OP_CHECKSIG
    rw [evalLoop_op (op := 0xac) (rest := []) hd24
      (by decide) (Or.inl rfl) (by simp [countOp, maxOpsPerScript]) (by decide)]
    rw [execOpcode_checkSig (Or.inl rfl)]
    simp only [checkSigStep, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    cases checkSignatureEncoding sig flags with
    | error e => rfl
    | ok u =>
      cases checkPubKeyEncoding key flags with
      | error e => rfl
      | ok u' =>
        dsimp only
        cases c.checkSig sig key (effectiveScriptCode (p2pkhScriptPubKey h) 0 [sig]) with
        | none => rfl
        | some ok =>
          simp only [show (0xac : UInt8) ≠ 0xad by decide, ↓reduceIte, List.reverse_reverse, List.length_append,
            List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add, hlim 1 (by omega)]
          rw [evalLoop_atEnd (by simp [hlen])]
          cases ok <;> simp [finishEval, trueTop, boolBytes, castToBool, castToBoolLoop]
  · rw [execOpcode_equalVerify_ne (rest := below ++ [sig, key]) (by simp) heq]
    simp [heq, finishEval]

/-- The P2PKH script has 25 bytes, so it is not the P2SH template of 23 bytes. -/
theorem isPayToScriptHash_p2pkh {h : List UInt8} (hh : h.length = 20) :
    isPayToScriptHash (p2pkhScriptPubKey h) = false := by
  simp [isPayToScriptHash, p2pkhScriptPubKey, hh]

/--
For every checker, supported flag set, list of items and `scriptPubKey`: if `verifyScript` accepts the `scriptSig` `pushScript items`, the items fit Core's limits.
-/
theorem fits_of_verifyScript_accepted {c : SignatureChecker} (hf : unsupportedFlagBits flags = 0)
    {items : List (List UInt8)} {spk : List UInt8}
    (h : verifyScript c flags (pushScript items) spk = .accepted) : PushScriptFits items := by
  rcases evalScript_pushScript_exact (checker := some c) hf items with ⟨hfit, -⟩ | ⟨-, e, he⟩
  · exact hfit
  · simp [verifyScript, hf, he] at h

/--
**The P2PKH result.**
Take a checker, a supported flag set and 20 bytes `h`.
Take a `scriptSig` that pushes the items of `below`, then `sig`, then `key`, within Core's limits, with at most 996 items in `below`.
Then `verifyScript` on the P2PKH script of `h` gives `p2pkhVerdict`, which does not read `below`.
-/
theorem verifyScript_p2pkh {c : SignatureChecker} {h sig key : List UInt8} {below : List (List UInt8)}
    (hf : unsupportedFlagBits flags = 0) (hh : h.length = 20) (hfit : PushScriptFits (below ++ [sig, key]))
    (hbelow : below.length + 4 ≤ maxStackItems) :
    verifyScript c flags (pushScript (below ++ [sig, key])) (p2pkhScriptPubKey h) =
      p2pkhVerdict c flags h sig key := by
  obtain ⟨s, hs, hst⟩ := evalScript_pushScript_of_fits (checker := some c) hf hfit
  rw [← finishEval_p2pkh hf hh hbelow]
  simp only [verifyScript, hf, ne_eq, not_true_eq_false, ↓reduceIte, hs, hst, isPayToScriptHash_p2pkh hh,
    Bool.and_false, Bool.false_eq_true]
  cases evalScript (some c) flags (p2pkhScriptPubKey h) (below ++ [sig, key]) with
  | ok t => cases ht : trueTop t.stack <;> simp [finishEval, ht]
  | rejected e => rfl
  | unsupported u => rfl

/--
**Extra pushes, Pay to Public Key Hash.**
Take two input contexts with the same index, whose transactions differ at most in their scriptSigs.
The previous `scriptPubKey` is the P2PKH script of 20 bytes `h`, and the flag set is supported.
The first `scriptSig` pushes `sig` and `key`. The second pushes the items of `extra` first, and then `sig` and `key`.
If the first input is accepted, the second is accepted.

The three hypotheses on `extra` are Core's limits, which `EvalScript` applies to every script.
Each extra item has at most 520 bytes, and the second `scriptSig` has at most 10,000 bytes.
The stack holds at most 1,000 items while the script runs, so `extra` has at most 996 items.
The theorem holds for every verifier.
-/
@[theorem_tag property]
theorem verifyLegacySpend_p2pkh_extraPushes {ctx ctx' : InputContext} {spk : Transaction.Script}
    {verify : SignatureVerifier} {h sig key : List UInt8} {extra : List (List UInt8)}
    (hf : unsupportedFlagBits flags = 0) (hh : h.length = 20) (hspk : spk.bytes.val = p2pkhScriptPubKey h)
    (hss : ctx.input.scriptSig.bytes.val = pushScript [sig, key])
    (hfields : legacyAllFields ctx'.tx = legacyAllFields ctx.tx) (hidx : ctx'.index = ctx.index)
    (hss' : ctx'.input.scriptSig.bytes.val = pushScript (extra ++ [sig, key]))
    (hitem : ∀ x ∈ extra, x.length ≤ maxScriptElementSize) (hcount : extra.length + 4 ≤ maxStackItems)
    (hsize : (pushScript (extra ++ [sig, key])).length ≤ maxScriptSize)
    (hacc : verifyLegacySpend ctx spk flags verify = .accepted) :
    verifyLegacySpend ctx' spk flags verify = .accepted := by
  unfold verifyLegacySpend at hacc ⊢
  rw [hss, hspk] at hacc
  rw [hss', hspk, hidx, transactionChecker_eq_of_allFields _ _ hfields]
  have hfit := fits_of_verifyScript_accepted hf hacc
  have h0 := verifyScript_p2pkh (c := transactionChecker ctx.tx ctx.index verify) (below := []) hf hh hfit
    (by decide)
  rw [List.nil_append] at h0
  rw [h0] at hacc
  rw [verifyScript_p2pkh (below := extra) hf hh ⟨hsize, ?_, ?_⟩ hcount]
  · exact hacc
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hitem x hx
    · exact hfit.item x hx
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## The script code of a P2PKH spend -/

/-- For every pattern that is not a prefix of the input, the inner loop of `FindAndDelete` removes nothing. -/
theorem dropMatches_of_not_prefix {b s : List UInt8} (h : b.isPrefixOf s = false) :
    dropMatches b s = (s, 0) := by
  rw [dropMatches]; simp [h]

/--
Take 20 bytes `h` and an item `x` other than `h`.
`FindAndDelete` of the push of `x` removes nothing from the P2PKH script of `h`, so the script code of its `OP_CHECKSIG` is the whole script.
The only push of the script is the push of `h`, and no other instruction starts with a push opcode.
-/
theorem effectiveScriptCode_p2pkh {h x : List UInt8} (hh : h.length = 20) (hx : x ≠ h) :
    effectiveScriptCode (p2pkhScriptPubKey h) 0 [x] = p2pkhScriptPubKey h := by
  rw [effectiveScriptCode_single, List.drop_zero]
  suffices hc : (findAndDeleteLoop (pushEncoding x) (p2pkhScriptPubKey h)).2 = 0 by
    unfold Transaction.findAndDelete
    split
    · rfl
    · simp [hc]
  obtain ⟨o, lf, hhd, ho⟩ := pushHeader_opcode_le x.length
  have hb : pushEncoding x = o :: (lf ++ x) := by simp [pushEncoding, hhd]
  have np : ∀ (a : UInt8) (t : List UInt8), 0x4e < a → (pushEncoding x).isPrefixOf (a :: t) = false := by
    intro a t ha
    rw [hb]
    have : o ≠ a := fun e => absurd (e ▸ ho) (UInt8.not_le.mpr ha)
    simp [List.isPrefixOf, this]
  have rd : ∀ (a : UInt8) (t : List UInt8), 0x4e < a → readOp (a :: t) = .op a [a] t := by
    intro a t ha
    rw [readOp_cons_eq]
    simp [UInt8.not_le.mpr ha]
  have hpush : pushEncoding h = 0x14 :: h := by rw [pushEncoding_small (by omega), hh]; rfl
  have np3 : (pushEncoding x).isPrefixOf (0x14 :: (h ++ [0x88, 0xac])) = false := by
    cases hp : (pushEncoding x).isPrefixOf (0x14 :: (h ++ [0x88, 0xac])) with
    | false => rfl
    | true =>
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
      have hl := congrArg List.length ht
      have hxl := length_lt_pushEncoding x
      simp only [List.length_append, List.length_cons, List.length_nil, hh] at hl
      have h1 := readInstruction_pushEncoding x t (by omega)
      have h2 := readInstruction_pushEncoding h [0x88, 0xac] (by omega)
      rw [ht, show (0x14 : UInt8) :: (h ++ [0x88, 0xac]) = pushEncoding h ++ [0x88, 0xac] by simp [hpush], h2] at h1
      simp only [ReadResult.instruction.injEq, Instruction.mk.injEq] at h1
      exact absurd h1.2.2.1.symm hx
  have rd3 : readOp (0x14 :: (h ++ [0x88, 0xac])) = .op 0x14 (0x14 :: h) [0x88, 0xac] :=
    readOp_eq_op_iff.mpr ⟨[], h, by decide, by simp [pushSize, hh], rfl, by simp⟩
  have npnil : (pushEncoding x).isPrefixOf [] = false := by rw [hb]; rfl
  have s5 : findAndDeleteLoop (pushEncoding x) [] = ([], 0) := by
    rw [findAndDeleteLoop_of_stop (p := []) (by rw [dropMatches_of_not_prefix npnil]; rfl),
      dropMatches_of_not_prefix npnil]
  have s4 : (findAndDeleteLoop (pushEncoding x) [0xac]).2 = 0 := by
    rw [findAndDeleteLoop_of_op (by rw [dropMatches_of_not_prefix (np _ _ (by decide))]; exact rd _ _ (by decide)),
      dropMatches_of_not_prefix (np _ _ (by decide)), s5]
    rfl
  have s3 : (findAndDeleteLoop (pushEncoding x) [0x88, 0xac]).2 = 0 := by
    rw [findAndDeleteLoop_of_op (by rw [dropMatches_of_not_prefix (np _ _ (by decide))]; exact rd _ _ (by decide)),
      dropMatches_of_not_prefix (np _ _ (by decide)), s4]
  have s2 : (findAndDeleteLoop (pushEncoding x) (0x14 :: (h ++ [0x88, 0xac]))).2 = 0 := by
    rw [findAndDeleteLoop_of_op (by rw [dropMatches_of_not_prefix np3]; exact rd3),
      dropMatches_of_not_prefix np3, s3]
  have s1 : (findAndDeleteLoop (pushEncoding x) (0xa9 :: 0x14 :: (h ++ [0x88, 0xac]))).2 = 0 := by
    rw [findAndDeleteLoop_of_op (by rw [dropMatches_of_not_prefix (np _ _ (by decide))]; exact rd _ _ (by decide)),
      dropMatches_of_not_prefix (np _ _ (by decide)), s2]
  rw [show p2pkhScriptPubKey h = 0x76 :: 0xa9 :: 0x14 :: (h ++ [0x88, 0xac]) by simp [p2pkhScriptPubKey],
    findAndDeleteLoop_of_op (by rw [dropMatches_of_not_prefix (np _ _ (by decide))]; exact rd _ _ (by decide)),
    dropMatches_of_not_prefix (np _ _ (by decide)), s1]

/-! ## Flag sets with one more flag -/

/-- For all 32-bit words: `&&&` distributes over `|||` from the right. -/
theorem UInt32.or_and_right (f x m : UInt32) : (f ||| x) &&& m = (f &&& m) ||| (x &&& m) := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]
  ext i hi
  simp [Bool.and_or_distrib_right]

/-- A supported flag set with one more supported flag is supported. -/
theorem unsupportedFlagBits_or {f x : UInt32} (hf : unsupportedFlagBits f = 0) (hx : unsupportedFlagBits x = 0) :
    unsupportedFlagBits (f ||| x) = 0 := by
  simp only [unsupportedFlagBits] at hf hx ⊢
  rw [UInt32.or_and_right, hf, hx]
  rfl

/-- For flags `x` and `y` with no common bit: a flag set has `y` after the addition of `x` exactly when it had `y` before. -/
theorem hasFlag_or_of_disjoint (f : UInt32) {x y : UInt32} (h : x &&& y = 0) :
    hasFlag (f ||| x) y = hasFlag f y := by
  simp only [hasFlag, UInt32.or_and_right, h, UInt32.or_zero]

/-- For every flag `x` other than zero: a flag set has `x` after the addition of `x`. -/
theorem hasFlag_or_self (f : UInt32) {x : UInt32} (h : x ≠ 0) : hasFlag (f ||| x) x = true := by
  simp only [hasFlag, UInt32.or_and_right, UInt32.and_self, bne_iff_ne, ne_eq]
  intro e
  exact h (UInt32.or_eq_zero_iff.mp e).2

/-- `checkSignatureEncoding` reads the flag set only through `DERSIG`, `LOW_S` and `STRICTENC`. -/
theorem checkSignatureEncoding_congr (sig : List UInt8) {f g : UInt32}
    (hd : hasFlag g ScriptFlags.derSig = hasFlag f ScriptFlags.derSig)
    (hl : hasFlag g ScriptFlags.lowS = hasFlag f ScriptFlags.lowS)
    (hs : hasFlag g ScriptFlags.strictEnc = hasFlag f ScriptFlags.strictEnc) :
    checkSignatureEncoding sig g = checkSignatureEncoding sig f := by
  simp only [checkSignatureEncoding_eq, hd, hl, hs]

/-- `checkPubKeyEncoding` reads the flag set only through `STRICTENC`. -/
theorem checkPubKeyEncoding_congr (key : List UInt8) {f g : UInt32}
    (hs : hasFlag g ScriptFlags.strictEnc = hasFlag f ScriptFlags.strictEnc) :
    checkPubKeyEncoding key g = checkPubKeyEncoding key f := by
  simp only [checkPubKeyEncoding, hs]

/-! ## `LOW_S` rejects a high S -/

/--
`p2pkhVerdict` is an acceptance exactly when four things hold.
The HASH160 digest of the key is `h`, both encoding checks pass, and the checker accepts the signature on the script code.
-/
theorem p2pkhVerdict_accepted_iff {c : SignatureChecker} {h sig key : List UInt8} :
    p2pkhVerdict c flags h sig key = .accepted ↔
      (Cryptography.Hash.hash160 ⟨key.toArray⟩).toList = h ∧ checkSignatureEncoding sig flags = .ok () ∧
        checkPubKeyEncoding key flags = .ok () ∧
        c.checkSig sig key (effectiveScriptCode (p2pkhScriptPubKey h) 0 [sig]) = some true := by
  unfold p2pkhVerdict
  split
  · rename_i hk
    cases checkSignatureEncoding sig flags with
    | error e => simp
    | ok u =>
      cases checkPubKeyEncoding key flags with
      | error e => simp
      | ok u' =>
        cases c.checkSig sig key (effectiveScriptCode (p2pkhScriptPubKey h) 0 [sig]) with
        | none => simp [hk]
        | some ok => cases ok <;> simp [hk]
  · rename_i hk
    simp [hk]

/--
**`LOW_S` rejects a high S.**
Take a checker, a supported flag set and 20 bytes `h`.
Take a strict DER signature `sig` that fails `CheckLowS` without its hash-type byte.
If `verifyScript` accepts the P2PKH spend that pushes `sig` and `key`, then with `LOW_S` added it rejects the spend with `SIG_HIGH_S`.
So the acceptance is a fact about the flag set without `LOW_S`.
-/
@[theorem_tag property]
theorem verifyScript_p2pkh_lowS {c : SignatureChecker} {h sig key : List UInt8}
    (hf : unsupportedFlagBits flags = 0) (hh : h.length = 20)
    (hder : isValidSignatureEncoding sig = true) (hhigh : checkLowS sig.dropLast = false)
    (hacc : verifyScript c flags (pushScript [sig, key]) (p2pkhScriptPubKey h) = .accepted) :
    verifyScript c (flags ||| ScriptFlags.lowS) (pushScript [sig, key]) (p2pkhScriptPubKey h) =
      .rejected .sigHighS := by
  have hfit := fits_of_verifyScript_accepted hf hacc
  have h0 := verifyScript_p2pkh (c := c) (below := []) hf hh hfit (by decide)
  rw [List.nil_append] at h0
  rw [h0, p2pkhVerdict_accepted_iff] at hacc
  have hg : unsupportedFlagBits (flags ||| ScriptFlags.lowS) = 0 := unsupportedFlagBits_or hf (by decide)
  have h1 := verifyScript_p2pkh (c := c) (below := []) hg hh hfit (by decide)
  rw [List.nil_append] at h1
  have hne : sig ≠ [] := by rintro rfl; simp [isValidSignatureEncoding] at hder
  have henc : checkSignatureEncoding sig (flags ||| ScriptFlags.lowS) = .error .sigHighS :=
    (checkSignatureEncoding_eq_sigHighS_iff sig _).mpr ⟨hne, hasFlag_or_self _ (by decide), hder, hhigh⟩
  simp only [h1, p2pkhVerdict, hacc.1, ↓reduceIte, henc]

/-! ## The signature with S negated -/

/-- The big-endian bytes of `v` without a leading zero byte. Zero has no bytes. -/
def beDigits (v : Nat) : List UInt8 := if v = 0 then [] else beDigits (v / 256) ++ [(v % 256).toUInt8]
decreasing_by omega

/-- For every natural number, `beNat` of its `beDigits` is the number. -/
theorem beNat_beDigits (v : Nat) : beNat (beDigits v) = v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [beDigits]
    split
    · rename_i h; simp [h, beNat_nil]
    · rename_i h
      rw [beNat_append, ih (v / 256) (by omega)]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one, beNat_cons, Nat.pow_zero,
        Nat.mul_one, beNat_nil, Nat.add_zero, toNat_toUInt8_of_lt (Nat.mod_lt v (by decide))]
      omega

/-- For every natural number, the first byte of its `beDigits` is not zero. -/
theorem beDigits_head_ne_zero (v : Nat) {d : UInt8} {ds : List UInt8} (h : beDigits v = d :: ds) : d ≠ 0 := by
  induction v using Nat.strongRecOn generalizing d ds with
  | _ v ih =>
    rw [beDigits] at h
    split at h
    · cases h
    · rename_i hv
      cases hq : beDigits (v / 256) with
      | nil =>
        have h0 : v / 256 = 0 := by
          have := beNat_beDigits (v / 256)
          rw [hq, beNat_nil] at this
          exact this.symm
        rw [hq] at h
        simp only [List.nil_append, List.cons.injEq] at h
        intro hd
        have := congrArg UInt8.toNat h.1
        rw [toNat_toUInt8_of_lt (Nat.mod_lt v (by decide)), hd] at this
        simp only [UInt8.toNat_zero] at this
        omega
      | cons e es =>
        rw [hq] at h
        simp only [List.cons_append, List.cons.injEq] at h
        exact h.1 ▸ ih (v / 256) (by omega) hq

/-- For every natural number below `256 ^ k`, its `beDigits` has at most `k` bytes. -/
theorem beDigits_length_le : ∀ (k v : Nat), v < 256 ^ k → (beDigits v).length ≤ k
  | 0, v, h => by
    have : v = 0 := by simpa using h
    subst this
    rw [beDigits]; simp
  | k + 1, v, h => by
    rw [beDigits]
    split
    · simp
    · have := beDigits_length_le k (v / 256) (by rw [Nat.pow_succ] at h; omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/--
The strict DER bytes of the integer `v`: `beDigits v`, with one zero byte in front when the first byte is `0x80` or more.
Zero is the byte `00`.
-/
def derInteger (v : Nat) : List UInt8 :=
  match beDigits v with
  | [] => [0]
  | d :: ds => if d &&& 0x80 == 0 then d :: ds else 0 :: d :: ds

/-- For every natural number, `derInteger` satisfies the integer rule of `IsValidSignatureEncoding`. -/
theorem isDerInteger_derInteger (v : Nat) : isDerInteger (derInteger v) = true := by
  unfold derInteger
  split
  · decide
  · rename_i d ds hd
    have hne := beDigits_head_ne_zero v hd
    split
    · rename_i h80
      cases ds with
      | nil => simpa [isDerInteger] using h80
      | cons y ys => simp [isDerInteger, hne] at h80 ⊢; exact h80
    · rename_i h80
      simpa [isDerInteger] using h80

/-- For every natural number, the value of `derInteger` is the number. -/
theorem beNat_derInteger (v : Nat) : beNat (derInteger v) = v := by
  have := beNat_beDigits v
  unfold derInteger
  split
  · rename_i h; rw [h, beNat_nil] at this; rw [← this]; rfl
  · rename_i d ds h
    rw [h] at this
    split
    · exact this
    · rw [beNat_cons]; simpa using this

/-- For every natural number below 2^256, `derInteger` has at most 33 bytes. -/
theorem derInteger_length_le {v : Nat} (h : v < 2 ^ 256) : (derInteger v).length ≤ 33 := by
  have := beDigits_length_le 32 v (by simpa using h)
  unfold derInteger
  split
  · simp
  · rename_i d ds hd
    rw [hd] at this
    split <;> simp only [List.length_cons] at this ⊢ <;> omega

/--
The signature `sig` with S replaced by `n - S`, in strict DER, with the same hash-type byte.
R and S are the scalars that the lax parser reads from `sig` without its last byte.
When the parser rejects those bytes, or `sig` is empty, the result is `sig`.
-/
def negateS (sig : List UInt8) : List UInt8 :=
  match parseDerLax sig.dropLast, sig.getLast? with
  | some (r, s), some hashType => derBody (derInteger r) (derInteger (secp256k1Order - s)) ++ [hashType]
  | _, _ => sig

/--
Take a signature whose bytes without the hash type parse to `(r, s)` with `s` not zero, and whose hash-type byte is `t`.
Then `negateS` is a strict DER signature of at most 73 bytes with the hash-type byte `t`.
Its bytes without the hash type parse to `(r, n - s)`.
-/
theorem negateS_spec {sig : List UInt8} {r s : Nat} {t : UInt8} (hp : parseDerLax sig.dropLast = some (r, s))
    (ht : sig.getLast? = some t) (hs : 0 < s) :
    isValidSignatureEncoding (negateS sig) = true ∧ (negateS sig).getLast? = some t ∧
      parseDerLax (negateS sig).dropLast = some (r, secp256k1Order - s) ∧ (negateS sig).length ≤ 73 := by
  have ⟨hr, hsn⟩ := parseDerLax_lt hp
  have hord := secp256k1Order_lt
  have h1 := derInteger_length_le (v := r) (by omega)
  have h2 := derInteger_length_le (v := secp256k1Order - s) (by omega)
  have he : negateS sig = derBody (derInteger r) (derInteger (secp256k1Order - s)) ++ [t] := by
    simp only [negateS, hp, ht]
  rw [he]
  refine ⟨isValidSignatureEncoding_derBody t (isDerInteger_derInteger _) (isDerInteger_derInteger _) (by omega),
    by simp, ?_, ?_⟩
  · rw [List.dropLast_concat, parseDerLax_derBody (by omega), beNat_derInteger, beNat_derInteger,
      laxScalars_of_lt hr (by omega)]
  · simp only [derBody, List.length_append, List.length_cons, List.length_nil]
    omega

/--
Take a signature that parses to `(r, s)` with `s` not zero and at most half the group order, and that has a hash-type byte.
Then `negateS` of it fails `CheckLowS` without its hash-type byte, so `verifyScript_p2pkh_lowS` applies to it.
-/
theorem checkLowS_negateS {sig : List UInt8} {r s : Nat} {t : UInt8} (hp : parseDerLax sig.dropLast = some (r, s))
    (ht : sig.getLast? = some t) (hs : 0 < s) (hlow : s ≤ secp256k1HalfOrder) :
    checkLowS (negateS sig).dropLast = false := by
  obtain ⟨-, -, hp', -⟩ := negateS_spec hp ht hs
  have := secp256k1Order_eq_half
  simp only [checkLowS, hp', decide_eq_false_iff_not]
  omega

/-- For every signature that parses to `(r, s)` with `s` not zero, and that has a hash-type byte: `negateS` of it is a different byte string. -/
theorem negateS_ne {sig : List UInt8} {r s : Nat} {t : UInt8} (hp : parseDerLax sig.dropLast = some (r, s))
    (ht : sig.getLast? = some t) (hs : 0 < s) : negateS sig ≠ sig := by
  obtain ⟨-, -, hp', -⟩ := negateS_spec hp ht hs
  intro e
  rw [e, hp] at hp'
  have := secp256k1Order_eq_half
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hp'
  have := (parseDerLax_lt hp).2
  omega

/-- For every item, its push has at most five bytes more than the item: the opcode and a length field of at most four bytes. -/
theorem pushEncoding_length_le (x : List UInt8) : (pushEncoding x).length ≤ x.length + 5 := by
  have : (pushHeader x.length).length ≤ 5 := by
    unfold pushHeader
    split
    · simp
    · split
      · simp [pushLengthBytes_length]
      · split <;> simp [pushLengthBytes_length]
  simp only [pushEncoding, List.length_append]
  omega

/--
Take a transaction, an input index, a signature, a key and a script code.
If `transactionChecker` with `coreVerifier` accepts the signature, it accepts `negateS` of the signature on the same key and script code.
The signature then parses to scalars `(r, s)` with `s` not zero, and has a hash-type byte.

`CPubKey::Verify` replaces a high S by `n - S` before the curve check (`normalizeS`), so both signatures reach the same check.
-/
theorem transactionChecker_coreVerifier_negateS {tx : Transaction} {n : UInt32} {sig key code : List UInt8}
    (h : (transactionChecker tx n coreVerifier).checkSig sig key code = some true) :
    (transactionChecker tx n coreVerifier).checkSig (negateS sig) key code = some true ∧
      ∃ r s t, parseDerLax sig.dropLast = some (r, s) ∧ sig.getLast? = some t ∧ 0 < s := by
  have hk : isValidPubKey key = true := by
    cases hv : isValidPubKey key
    · simp [transactionChecker, hv] at h
    · rfl
  cases ht : sig.getLast? with
  | none => simp [transactionChecker, hk, ht] at h
  | some t =>
    have hcl : code.length < 2 ^ 64 := by
      apply Classical.byContradiction
      intro hc
      simp [transactionChecker, hk, ht, hc] at h
    simp only [transactionChecker, hk, ht, hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at h
    cases hq : parsePubKey key with
    | none => rw [coreVerifier_badPoint hq] at h; cases h
    | some q =>
      cases hp : parseDerLax sig.dropLast with
      | none => rw [coreVerifier_badDer hp] at h; cases h
      | some rs =>
        obtain ⟨r, s⟩ := rs
        have hs : 0 < s := by
          rcases Nat.eq_zero_or_pos s with h0 | h0
          · subst h0
            rw [coreVerifier_eq_verify hq hp] at h
            simp [normalizeS, Ecdsa.verify_s_zero] at h
          · exact h0
        obtain ⟨-, ht', hp', -⟩ := negateS_spec hp ht hs
        refine ⟨?_, r, s, t, rfl, rfl, hs⟩
        simp only [transactionChecker, hk, ht', hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        rw [← coreVerifier_normalize hp hp']
        exact h

/--
**The S twin, Pay to Public Key Hash.**
Take two input contexts with the same index, whose transactions differ at most in their scriptSigs.
The previous `scriptPubKey` is the P2PKH script of 20 bytes `h`.
The flag set is supported and has no `LOW_S`.
The first `scriptSig` pushes `sig` and `key`. The second pushes `negateS sig` and `key`.

If the first input is accepted with `coreVerifier`, the second is accepted, and the two signatures are different byte strings.

Neither signature may be the 20 bytes `h`.
`FindAndDelete` removes the push of the signature from the script code, and a signature equal to `h` would remove the push of `h`.
The two inputs would then have different script codes, and so different digests.

No hypothesis names R or S. The acceptance gives a signature that parses, with S not zero.
The theorem is for `coreVerifier`, whose normalization of S it uses.
-/
@[theorem_tag property]
theorem verifyLegacySpend_p2pkh_negateS {ctx ctx' : InputContext} {spk : Transaction.Script}
    {h sig key : List UInt8} (hf : unsupportedFlagBits flags = 0) (hlow : hasFlag flags ScriptFlags.lowS = false)
    (hh : h.length = 20) (hspk : spk.bytes.val = p2pkhScriptPubKey h)
    (hss : ctx.input.scriptSig.bytes.val = pushScript [sig, key])
    (hfields : legacyAllFields ctx'.tx = legacyAllFields ctx.tx) (hidx : ctx'.index = ctx.index)
    (hss' : ctx'.input.scriptSig.bytes.val = pushScript [negateS sig, key])
    (hne : sig ≠ h) (hne' : negateS sig ≠ h)
    (hacc : verifyLegacySpend ctx spk flags coreVerifier = .accepted) :
    verifyLegacySpend ctx' spk flags coreVerifier = .accepted ∧ negateS sig ≠ sig := by
  unfold verifyLegacySpend at hacc ⊢
  rw [hss, hspk] at hacc
  rw [hss', hspk, hidx, transactionChecker_eq_of_allFields _ _ hfields]
  have hfit := fits_of_verifyScript_accepted hf hacc
  have h0 := verifyScript_p2pkh (c := transactionChecker ctx.tx ctx.index coreVerifier) (below := []) hf hh hfit
    (by decide)
  rw [List.nil_append] at h0
  rw [h0, p2pkhVerdict_accepted_iff, effectiveScriptCode_p2pkh hh hne] at hacc
  obtain ⟨hk, hse, hpe, hcs⟩ := hacc
  obtain ⟨hcs', r, s, t, hp, ht, hs⟩ := transactionChecker_coreVerifier_negateS hcs
  refine ⟨?_, negateS_ne hp ht hs⟩
  obtain ⟨hv, ht', -, hl⟩ := negateS_spec hp ht hs
  have hkey := hfit.item key (by simp)
  have hfit' : PushScriptFits [negateS sig, key] := by
    refine ⟨?_, ?_, by simp [maxStackItems]⟩
    · have h1 := pushEncoding_length_le (negateS sig)
      have h2 := pushEncoding_length_le key
      simp only [maxScriptElementSize] at hkey
      simp only [pushScript, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, maxScriptSize]
      omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only [maxScriptElementSize]; omega
      · exact hkey
  have h1 := verifyScript_p2pkh (c := transactionChecker ctx.tx ctx.index coreVerifier) (below := []) hf hh hfit'
    (by decide)
  rw [List.nil_append] at h1
  rw [h1, p2pkhVerdict_accepted_iff, effectiveScriptCode_p2pkh hh hne']
  refine ⟨hk, ?_, hpe, hcs'⟩
  have hne0 : sig ≠ [] := by rintro rfl; simp at ht
  have hne1 : negateS sig ≠ [] := by intro e; rw [e] at ht'; simp at ht'
  have hdef : isDefinedHashtypeSignature (negateS sig) = isDefinedHashtypeSignature sig := by
    simp [isDefinedHashtypeSignature, ht, ht']
  rw [checkSignatureEncoding_eq] at hse ⊢
  simp only [hne0, hne1, hv, hlow, hdef, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    Bool.false_and] at hse ⊢
  cases hd : hasFlag flags ScriptFlags.strictEnc <;> cases hi : isDefinedHashtypeSignature sig <;>
    cases hx : isValidSignatureEncoding sig <;> cases hy : hasFlag flags ScriptFlags.derSig <;> simp_all

/-! ## Bare multisig -/

/-- The multisig script fits Core's limits: it has at most 10,000 bytes, and each key has at most 520 bytes. -/
structure MultisigKeysFit (m : Nat) (keys : List (List UInt8)) : Prop where
  /-- The script has at most `MAX_SCRIPT_SIZE` bytes. -/
  size : (multisigScript m keys).length ≤ maxScriptSize
  /-- Each key has at most `MAX_SCRIPT_ELEMENT_SIZE` bytes. -/
  item : ∀ k ∈ keys, k.length ≤ maxScriptElementSize

/--
The result of the `m`-of-`n` multisig script on the stack `dummy :: sigs`, as `evalScript_multisig_exact` states it.
The matching loop of `OP_CHECKMULTISIG` runs first, on the script code with the pushes of the signatures removed.
An error of the loop is the result. The case `.next` of such an error never occurs (`multisigLoop_multisigCheck_error`).
Then `NULLDUMMY` rejects a dummy item that is not empty.
The loop reads neither the dummy item nor `NULLDUMMY`.
-/
def multisigVerdict (c : SignatureChecker) (flags : UInt32) (m : Nat) (keys sigs : List (List UInt8))
    (dummy : List UInt8) : VerifyResult :=
  match multisigLoop (multisigCheck c flags (effectiveScriptCode (multisigScript m keys) 0 sigs.reverse) 0xae)
      sigs.reverse keys.reverse with
  | .error (.rejected e) => .rejected e
  | .error (.unsupported u) => .unsupported u
  | .error (.next _) => .rejected .unknownError
  | .ok ok =>
    if hasFlag flags ScriptFlags.nullDummy && !dummy.isEmpty then .rejected .sigNullDummy
    else if ok then .accepted else .rejected .evalFalse

/--
Take a checker, a supported flag set, `n` keys, a dummy item and `m` signatures `sigs` in push order, with `1 ≤ m ≤ n ≤ 16`.
If the script fits (`MultisigKeysFit`), the multisig script on the stack `dummy :: sigs`, followed by Core's test of the top item, gives `multisigVerdict`.
Otherwise the script gives a rejection.
-/
theorem evalScript_multisig_exact {c : SignatureChecker} {m : Nat} {keys sigs : List (List UInt8)}
    {dummy : List UInt8} (hf : unsupportedFlagBits flags = 0) (hm1 : 1 ≤ m) (hmn : m ≤ keys.length)
    (hn : keys.length ≤ 16) (hsigs : sigs.length = m) :
    (MultisigKeysFit m keys ∧
        finishEval (evalScript (some c) flags (multisigScript m keys) (dummy :: sigs)) =
          multisigVerdict c flags m keys sigs dummy) ∨
      (¬MultisigKeysFit m keys ∧
        ∃ e, evalScript (some c) flags (multisigScript m keys) (dummy :: sigs) = .rejected e) := by
  obtain ⟨k1, k2, k3, -, k5, k6, k7⟩ := smallIntOpcode_facts m (by omega) hm1
  obtain ⟨n1, n2, n3, -, n5, n6, n7⟩ := smallIntOpcode_facts keys.length (by omega) (by omega)
  obtain ⟨dn, gn⟩ := decode_encode_small hn
  obtain ⟨dm, gm⟩ := decode_encode_small (show m ≤ 16 by omega)
  unfold evalScript
  simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte]
  split
  · rename_i hsz
    exact .inr ⟨fun h => absurd h.size (Nat.not_le.mpr hsz), _, rfl⟩
  rename_i hsz
  have hlen : (multisigScript m keys).length = 1 + (pushScript keys).length + 2 := by
    simp [multisigScript]; omega
  have hlt : (multisigScript m keys).length < 2 ^ 32 := by simp only [maxScriptSize] at hsz; omega
  have hdn : (multisigScript m keys).drop (1 + (pushScript keys).length) = [smallIntOpcode keys.length, 0xae] :=
    List.drop_left' (l₁ := smallIntOpcode m :: pushScript keys) (by simp; omega)
  have hdc : (multisigScript m keys).drop (1 + (pushScript keys).length + 1) = [0xae] := by
    rw [← List.drop_drop, hdn]; rfl
  -- OP_m
  rw [evalLoop_op (op := smallIntOpcode m) (rest := pushScript keys ++ [smallIntOpcode keys.length, 0xae])
    (by simp [multisigScript, ExecState.init]) k1 (Or.inl rfl) (by simp [countOp, k7, ExecState.init]) k5]
  rw [execOpcode_smallInteger (Or.inr ⟨k2, k3⟩)]
  simp only [ExecState.init, List.length_append, List.length_cons, List.length_nil, hsigs,
    show ¬maxStackItems < m + 1 + 0 + 1 + 0 by simp only [maxStackItems]; omega, ↓reduceIte, Nat.zero_add]
  -- the key pushes
  rcases evalLoop_pushScript_exact (checker := some c) (flags := flags) hlt keys
      ⟨dummy :: sigs ++ [ScriptNum.encode ((smallIntOpcode m).toNat - 0x50 : Int)], [], 1, 0, [],
        countOp (smallIntOpcode m) 0⟩
      [smallIntOpcode keys.length, 0xae] (by simp [multisigScript]) rfl (by simp [countOp, k7]) with
    ⟨hfit, he⟩ | ⟨hfit, e, he⟩
  rotate_left
  · refine .inr ⟨fun h => hfit ⟨h.item, .inr ?_⟩, e, he⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hsigs, maxStackItems]
    omega
  refine .inl ⟨⟨Nat.not_lt.mp hsz, hfit.1⟩, ?_⟩
  rw [he]
  dsimp only
  -- OP_n
  rw [evalLoop_op (op := smallIntOpcode keys.length) (rest := [0xae])
    hdn n1 (Or.inl rfl) (by simp [countOp, n7, k7]) n5]
  rw [execOpcode_smallInteger (Or.inr ⟨n2, n3⟩)]
  dsimp only
  split
  · rename_i hbad
    simp only [List.length_append, List.length_cons, List.length_nil, hsigs, maxStackItems] at hbad
    omega
  -- OP_CHECKMULTISIG
  rw [evalLoop_op (op := 0xae) (rest := [])
    hdc (by decide) (Or.inl rfl) (by simp [countOp, n7, k7, maxOpsPerScript]) (by decide)]
  rw [execOpcode_checkMultisig (Or.inl rfl)]
  have e1 : (((smallIntOpcode m).toNat : Int) - 0x50) = (m : Int) := by rw [k6]; omega
  have e2 : (((smallIntOpcode keys.length).toNat : Int) - 0x50) = (keys.length : Int) := by rw [n6]; omega
  rw [checkMultisigStep_counted (keys := keys.reverse) (sigs := sigs.reverse) (below := []) (dummy := dummy)
    (nTop := ScriptNum.encode keys.length) (mTop := ScriptNum.encode m) (by simp [e1, e2]) dn
    (by simpa using gn) dm (by simpa [hsigs] using gm) (by simp [maxPubKeysPerMultisig]; omega)
    (by simp; omega) (by simp [countOp, n7, k7, maxOpsPerScript]; omega)]
  unfold multisigVerdict
  cases hL : multisigLoop (multisigCheck c flags (effectiveScriptCode (multisigScript m keys) 0 sigs.reverse) 0xae)
      sigs.reverse keys.reverse with
  | error r =>
    cases r with
    | next t => exact absurd rfl (multisigLoop_multisigCheck_error hL t)
    | rejected e => rfl
    | unsupported u => rfl
  | ok b =>
    dsimp only
    by_cases hd : (hasFlag flags ScriptFlags.nullDummy && !dummy.isEmpty) = true
    · simp only [hd, ↓reduceIte]
      rfl
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, show (0xae : UInt8) ≠ 0xaf by decide, List.reverse_nil,
        List.nil_append, List.length_cons, List.length_nil, show ¬maxStackItems < 0 + 1 + 0 by decide]
      rw [evalLoop_atEnd (by simp [hlen])]
      cases b <;> simp [finishEval, trueTop, boolBytes, castToBool, castToBoolLoop]

/-- `multisigVerdict` is an acceptance exactly when the matching loop returns true and `NULLDUMMY` does not reject the dummy item. -/
theorem multisigVerdict_accepted_iff {c : SignatureChecker} {m : Nat} {keys sigs : List (List UInt8)}
    {dummy : List UInt8} :
    multisigVerdict c flags m keys sigs dummy = .accepted ↔
      multisigLoop (multisigCheck c flags (effectiveScriptCode (multisigScript m keys) 0 sigs.reverse) 0xae)
          sigs.reverse keys.reverse = .ok true ∧
        (hasFlag flags ScriptFlags.nullDummy && !dummy.isEmpty) = false := by
  unfold multisigVerdict
  cases multisigLoop (multisigCheck c flags (effectiveScriptCode (multisigScript m keys) 0 sigs.reverse) 0xae)
      sigs.reverse keys.reverse with
  | error r => cases r <;> simp
  | ok b =>
    cases b <;> cases (hasFlag flags ScriptFlags.nullDummy && !dummy.isEmpty) <;> simp

/-- Without `NULLDUMMY`, `multisigVerdict` does not read the dummy item. -/
theorem multisigVerdict_dummy {c : SignatureChecker} {m : Nat} {keys sigs : List (List UInt8)}
    (hnd : hasFlag flags ScriptFlags.nullDummy = false) (dummy dummy' : List UInt8) :
    multisigVerdict c flags m keys sigs dummy = multisigVerdict c flags m keys sigs dummy' := by
  simp [multisigVerdict, hnd]

/-- For a dummy item that is not empty: if `multisigVerdict` is an acceptance, then with `NULLDUMMY` added it is `SIG_NULLDUMMY`. -/
theorem multisigVerdict_nullDummy {c : SignatureChecker} {m : Nat} {keys sigs : List (List UInt8)}
    {dummy : List UInt8} (hd : dummy ≠ []) (hacc : multisigVerdict c flags m keys sigs dummy = .accepted) :
    multisigVerdict c (flags ||| ScriptFlags.nullDummy) m keys sigs dummy = .rejected .sigNullDummy := by
  have hcheck : ∀ code, multisigCheck c (flags ||| ScriptFlags.nullDummy) code 0xae = multisigCheck c flags code 0xae := by
    intro code
    funext sig key
    have hx : ∀ y, ScriptFlags.nullDummy &&& y = 0 →
        hasFlag (flags ||| ScriptFlags.nullDummy) y = hasFlag flags y := fun y hy => hasFlag_or_of_disjoint flags hy
    simp only [multisigCheck, checkSignatureEncoding_congr sig (hx _ (by decide)) (hx _ (by decide))
        (hx _ (by decide)), checkPubKeyEncoding_congr key (hx _ (by decide))]
  have hL := (multisigVerdict_accepted_iff.mp hacc).1
  have hne : dummy.isEmpty = false := by cases dummy <;> simp_all
  simp only [multisigVerdict, hcheck, hL, hasFlag_or_self flags (x := ScriptFlags.nullDummy) (by decide), hne,
    Bool.not_false, Bool.and_self, ↓reduceIte]

/-! ### The bare script -/

section Multisig

variable {c : SignatureChecker} {m : Nat} {keys sigs : List (List UInt8)} {dummy : List UInt8}

/--
Take a checker, a supported flag set, `n` keys, a dummy item and `m` signatures, with `1 ≤ m ≤ n ≤ 16`.
If the `scriptSig` that pushes the dummy item and the signatures fits, and the multisig script fits, `verifyScript` gives `multisigVerdict`.
-/
theorem verifyScript_multisig (hf : unsupportedFlagBits flags = 0) (hm1 : 1 ≤ m) (hmn : m ≤ keys.length)
    (hn : keys.length ≤ 16) (hsigs : sigs.length = m) (hfit : PushScriptFits (dummy :: sigs))
    (hK : MultisigKeysFit m keys) :
    verifyScript c flags (pushScript (dummy :: sigs)) (multisigScript m keys) =
      multisigVerdict c flags m keys sigs dummy := by
  obtain ⟨s, hs, hst⟩ := evalScript_pushScript_of_fits (checker := some c) hf hfit
  rw [verifyScript_noP2sh (.inr (isPayToScriptHash_multisigScript hm1 (by omega) keys)), hs]
  dsimp only
  rw [hst]
  rcases evalScript_multisig_exact (c := c) (dummy := dummy) hf hm1 hmn hn hsigs with ⟨-, h⟩ | ⟨hn', -⟩
  · exact h
  · exact absurd hK hn'

/-- Under the hypotheses of `verifyScript_multisig` without the two fit hypotheses: an accepted spend fits, in its `scriptSig` and in its multisig script. -/
theorem fits_of_verifyScript_multisig_accepted (hf : unsupportedFlagBits flags = 0) (hm1 : 1 ≤ m)
    (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m)
    (hacc : verifyScript c flags (pushScript (dummy :: sigs)) (multisigScript m keys) = .accepted) :
    PushScriptFits (dummy :: sigs) ∧ MultisigKeysFit m keys := by
  have hfit := fits_of_verifyScript_accepted hf hacc
  refine ⟨hfit, ?_⟩
  obtain ⟨s, hs, hst⟩ := evalScript_pushScript_of_fits (checker := some c) hf hfit
  rw [verifyScript_noP2sh (.inr (isPayToScriptHash_multisigScript hm1 (by omega) keys)), hs] at hacc
  dsimp only at hacc
  rw [hst] at hacc
  rcases evalScript_multisig_exact (c := c) (dummy := dummy) hf hm1 hmn hn hsigs with ⟨hK, -⟩ | ⟨-, e, he⟩
  · exact hK
  · rw [he] at hacc; cases hacc

/--
**The dummy item, bare multisig.**
Take two input contexts with the same index, whose transactions differ at most in their scriptSigs.
The previous `scriptPubKey` is the `m`-of-`n` multisig script, with `1 ≤ m ≤ n ≤ 16`.
The flag set is supported and has no `NULLDUMMY`.
The first `scriptSig` pushes the item `dummy` and the `m` signatures. The second pushes `dummy'` and the same signatures.

If the first input is accepted, the second is accepted.

The two hypotheses on `dummy'` are Core's limits: it has at most 520 bytes, and the second `scriptSig` has at most 10,000 bytes.
`OP_CHECKMULTISIG` pops the dummy item and does not read it (D3, lines 1004 to 1014).
The theorem holds for every verifier.
-/
@[theorem_tag property]
theorem verifyLegacySpend_multisig_dummy {ctx ctx' : InputContext} {spk : Transaction.Script}
    {verify : SignatureVerifier} {dummy' : List UInt8}
    (hf : unsupportedFlagBits flags = 0) (hnd : hasFlag flags ScriptFlags.nullDummy = false)
    (hm1 : 1 ≤ m) (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m)
    (hspk : spk.bytes.val = multisigScript m keys)
    (hss : ctx.input.scriptSig.bytes.val = pushScript (dummy :: sigs))
    (hfields : legacyAllFields ctx'.tx = legacyAllFields ctx.tx) (hidx : ctx'.index = ctx.index)
    (hss' : ctx'.input.scriptSig.bytes.val = pushScript (dummy' :: sigs))
    (hitem : dummy'.length ≤ maxScriptElementSize)
    (hsize : (pushScript (dummy' :: sigs)).length ≤ maxScriptSize)
    (hacc : verifyLegacySpend ctx spk flags verify = .accepted) :
    verifyLegacySpend ctx' spk flags verify = .accepted := by
  unfold verifyLegacySpend at hacc ⊢
  rw [hss, hspk] at hacc
  rw [hss', hspk, hidx, transactionChecker_eq_of_allFields _ _ hfields]
  obtain ⟨hfit, hK⟩ := fits_of_verifyScript_multisig_accepted hf hm1 hmn hn hsigs hacc
  rw [verifyScript_multisig hf hm1 hmn hn hsigs hfit hK] at hacc
  have hfit' : PushScriptFits (dummy' :: sigs) := by
    refine ⟨hsize, ?_, by simpa using hfit.count⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hitem
    · exact hfit.item x (List.mem_cons_of_mem _ hx)
  rw [verifyScript_multisig hf hm1 hmn hn hsigs hfit' hK, multisigVerdict_dummy hnd dummy' dummy]
  exact hacc

/--
**`NULLDUMMY` rejects a dummy item that is not empty.**
Take a checker, a supported flag set, and the `m`-of-`n` multisig script with `1 ≤ m ≤ n ≤ 16`.
Take a `scriptSig` that pushes a dummy item that is not empty and `m` signatures.
If `verifyScript` accepts the spend, then with `NULLDUMMY` added it rejects the spend with `SIG_NULLDUMMY`.
-/
@[theorem_tag property]
theorem verifyScript_multisig_nullDummy (hf : unsupportedFlagBits flags = 0) (hm1 : 1 ≤ m)
    (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m) (hd : dummy ≠ [])
    (hacc : verifyScript c flags (pushScript (dummy :: sigs)) (multisigScript m keys) = .accepted) :
    verifyScript c (flags ||| ScriptFlags.nullDummy) (pushScript (dummy :: sigs)) (multisigScript m keys) =
      .rejected .sigNullDummy := by
  obtain ⟨hfit, hK⟩ := fits_of_verifyScript_multisig_accepted hf hm1 hmn hn hsigs hacc
  rw [verifyScript_multisig hf hm1 hmn hn hsigs hfit hK] at hacc
  rw [verifyScript_multisig (unsupportedFlagBits_or hf (by decide)) hm1 hmn hn hsigs hfit hK]
  exact multisigVerdict_nullDummy hd hacc

/-! ### The script as a P2SH redeem script -/

/-- For every script shorter than 2^32 bytes and cursor where `pushScript items` starts and ends the script: the loop of `isPushOnly` holds from that cursor. -/
theorem isPushOnlyFrom_pushScript (hlen : script.length < 2 ^ 32) :
    ∀ (items : List (List UInt8)) (pc : Nat), script.drop pc = pushScript items → isPushOnlyFrom script pc = true
  | [], pc, hd =>
    isPushOnlyFrom_atEnd (readInstruction_atEnd_iff.mpr (List.drop_eq_nil_iff.mp (by simpa [pushScript] using hd)))
  | P :: ks, pc, hd => by
    have hd' : script.drop pc = pushEncoding P ++ (pushScript ks ++ []) := by
      simpa [pushScript] using hd
    have hP : P.length < 2 ^ 32 := by
      have := congrArg List.length hd'
      simp only [List.length_drop, List.length_append, pushEncoding] at this
      omega
    obtain ⟨o, lf, hh, henc⟩ := pushHeader_encoding P hP
    obtain ⟨o', lf', hh', ho⟩ := pushHeader_opcode_le P.length
    rw [hh] at hh'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hh'
    have hb : pushEncoding P = o :: lf ++ P := by simp [pushEncoding, hh]
    have hread : readInstruction script pc =
        .instruction ⟨o, pushEncoding P, P, pc + (pushEncoding P).length⟩ :=
      readInstruction_eq_instruction_iff.mpr ⟨lf, pushScript ks ++ [], henc, hb, hd', rfl⟩
    have ho' : o ≤ 0x60 := UInt8.le_trans ho (by decide)
    rw [isPushOnlyFrom_instruction hread]
    simp only [ho', decide_true, Bool.true_and]
    exact isPushOnlyFrom_pushScript hlen ks _ (by rw [← List.drop_drop, hd', List.drop_left]; simp)

/-- For every list of items whose pushes have fewer than 2^32 bytes in total: `pushScript items` passes `isPushOnly`. -/
theorem isPushOnly_pushScript {items : List (List UInt8)} (h : (pushScript items).length < 2 ^ 32) :
    isPushOnly (pushScript items) = true :=
  isPushOnlyFrom_pushScript h items 0 rfl

/--
Take a checker and a supported flag set with `P2SH`, and the `m`-of-`n` multisig script with `1 ≤ m ≤ n ≤ 16`.
Take a `scriptSig` that pushes a dummy item, `m` signatures and then the multisig script, within Core's limits.
For the P2SH commitment to that script, `verifyScript` gives the result of the multisig script on the stack `dummy :: sigs`.
-/
theorem verifyScript_p2shMultisig (hf : unsupportedFlagBits flags = 0)
    (hp : hasFlag flags ScriptFlags.p2sh = true) (hsigs : sigs.length = m) (hm16 : m ≤ 16)
    (hfit : PushScriptFits (dummy :: sigs ++ [multisigScript m keys])) :
    verifyScript c flags (pushScript (dummy :: sigs ++ [multisigScript m keys]))
        (p2shScriptPubKey (multisigScript m keys)) =
      finishEval (evalScript (some c) flags (multisigScript m keys) (dummy :: sigs)) := by
  obtain ⟨s, hs, hst⟩ := evalScript_pushScript_of_fits (checker := some c) hf hfit
  have hlt : (pushScript (dummy :: sigs ++ [multisigScript m keys])).length < 2 ^ 32 := by
    have := hfit.size
    simp only [maxScriptSize] at this
    omega
  exact verifyScript_p2sh_hash hf hp (hash160_toList_length _) (isPushOnly_pushScript hlt) hs
    (by simpa using hst) (by simp [hsigs]; omega) rfl

/--
**The dummy item, P2SH multisig.**
Take two input contexts with the same index, whose transactions differ at most in their scriptSigs.
The previous `scriptPubKey` is the P2SH commitment to the `m`-of-`n` multisig script, with `1 ≤ m ≤ n ≤ 16`.
The flag set is supported, has `P2SH` and has no `NULLDUMMY`.
The first `scriptSig` pushes the item `dummy`, the `m` signatures and the multisig script as the redeem script.
The second pushes `dummy'` in the place of `dummy`.

If the first input is accepted, the second is accepted.

The two hypotheses on `dummy'` are Core's limits: it has at most 520 bytes, and the second `scriptSig` has at most 10,000 bytes.
The theorem holds for every verifier.
-/
@[theorem_tag property]
theorem verifyLegacySpend_p2shMultisig_dummy {ctx ctx' : InputContext} {spk : Transaction.Script}
    {verify : SignatureVerifier} {dummy' : List UInt8}
    (hf : unsupportedFlagBits flags = 0) (hp : hasFlag flags ScriptFlags.p2sh = true)
    (hnd : hasFlag flags ScriptFlags.nullDummy = false)
    (hm1 : 1 ≤ m) (hmn : m ≤ keys.length) (hn : keys.length ≤ 16) (hsigs : sigs.length = m)
    (hspk : spk.bytes.val = p2shScriptPubKey (multisigScript m keys))
    (hss : ctx.input.scriptSig.bytes.val = pushScript (dummy :: sigs ++ [multisigScript m keys]))
    (hfields : legacyAllFields ctx'.tx = legacyAllFields ctx.tx) (hidx : ctx'.index = ctx.index)
    (hss' : ctx'.input.scriptSig.bytes.val = pushScript (dummy' :: sigs ++ [multisigScript m keys]))
    (hitem : dummy'.length ≤ maxScriptElementSize)
    (hsize : (pushScript (dummy' :: sigs ++ [multisigScript m keys])).length ≤ maxScriptSize)
    (hacc : verifyLegacySpend ctx spk flags verify = .accepted) :
    verifyLegacySpend ctx' spk flags verify = .accepted := by
  unfold verifyLegacySpend at hacc ⊢
  rw [hss, hspk] at hacc
  rw [hss', hspk, hidx, transactionChecker_eq_of_allFields _ _ hfields]
  have hfit := fits_of_verifyScript_accepted hf hacc
  rw [verifyScript_p2shMultisig hf hp hsigs (by omega) hfit] at hacc
  have hfit' : PushScriptFits (dummy' :: sigs ++ [multisigScript m keys]) := by
    refine ⟨hsize, ?_, by simpa using hfit.count⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hitem
    · exact hfit.item x (List.mem_cons_of_mem _ hx)
  rw [verifyScript_p2shMultisig hf hp hsigs (by omega) hfit']
  rcases evalScript_multisig_exact (c := transactionChecker ctx.tx ctx.index verify) (dummy := dummy) hf hm1 hmn hn
      hsigs with ⟨hK, h⟩ | ⟨-, e, he⟩
  · rw [h] at hacc
    rcases evalScript_multisig_exact (c := transactionChecker ctx.tx ctx.index verify) (dummy := dummy') hf hm1 hmn
        hn hsigs with ⟨-, h'⟩ | ⟨hK', -⟩
    · rw [h', multisigVerdict_dummy hnd dummy' dummy]; exact hacc
    · exact absurd hK hK'
  · rw [he] at hacc; cases hacc

end Multisig

/-! ## Different pushes give different scripts -/

/-- Two lists of items that both fit Core's limits, with the same `pushScript`, are equal: the script leaves its items on the stack. -/
theorem pushScript_injective_of_fits {xs ys : List (List UInt8)} (hx : PushScriptFits xs)
    (hy : PushScriptFits ys) (h : pushScript xs = pushScript ys) : xs = ys := by
  obtain ⟨s, hs, hst⟩ := evalScript_pushScript_of_fits (checker := none) (flags := 0) (by decide) hx
  obtain ⟨t, ht, htt⟩ := evalScript_pushScript_of_fits (checker := none) (flags := 0) (by decide) hy
  rw [h, ht] at hs
  cases hs
  exact hst.symm.trans htt

/-- For every input context, `scriptPubKey`, supported flag set and verifier: if the input is accepted and its `scriptSig` is `pushScript items`, the items fit Core's limits. -/
theorem fits_of_verifyLegacySpend_accepted {ctx : InputContext} {spk : Transaction.Script}
    {verify : SignatureVerifier} {items : List (List UInt8)} (hf : unsupportedFlagBits flags = 0)
    (hss : ctx.input.scriptSig.bytes.val = pushScript items)
    (hacc : verifyLegacySpend ctx spk flags verify = .accepted) : PushScriptFits items := by
  unfold verifyLegacySpend at hacc
  rw [hss] at hacc
  exact fits_of_verifyScript_accepted hf hacc

end DogeLib.Script
