module

public import DogeLib.Proposals.No64ByteTransactions.Proofs.Block
public import DogeLib.Proposals.RelativeLockTime.Proofs.Witnesses

/-!
# Proofs: `Proposals.No64ByteTransactions`, the block-level soft fork

The targets of design record 0017, section 9.3, that `Proofs.Block` does not have.

- `blockTxTestsFrom_blockTxTest`: the tests of the active revision on a list reject at the first transaction of 64 bytes, and accept a list without one.
- `no64ByteTransactions_eq`: the whole active revision in three cases, for every context.
- `no64ByteTransactions_eq_of_untouched`: on a block in which no transaction has 64 bytes, the active revision equals the embedded result of `validateBlock`.
- `no64ByteTransactions_strict`: a block that `validateBlock` accepts and the active revision rejects with `RevisionError.size64 0`.
- `no64ByteTransactions_use`: a block that the active revision accepts, on which the rule runs (`RunsSizeTest`).
- `no64ByteTransactions_softFork`: the framework's `SoftFork` for the revision and `validateBlock`. Block-level.

Every theorem is block-level: it is about one block on a supplied coin set and view, for mainnet rules.
None is a soft-fork claim about the network, and none says anything about fork choice, convergence or liveness.

## The witness blocks

Both witnesses are made blocks. Neither is a block of mainnet.
Design record 0017, section 9.3, names the mainnet block at height 1 for the use witness.
`validateBlock` computes the subsidy of that block with a Mersenne Twister, which the kernel does not evaluate (`DogeLib.Proposals.RelativeLockTime.Proofs.Witnesses`).
So the use witness is a made block at height 145,000, where the subsidy is a fixed amount, as section 14 of the record allows.

The blocks stand in the witness context of `RelativeLockTime`: the made view of eleven entries at heights 144,999 down to 144,989, and the header `witnessHeader`.
This module takes that context, its header and the theorems about them from `DogeLib.Proposals.RelativeLockTime.Proofs.Witnesses`.
It takes nothing of the rules of `RelativeLockTime`.

| Block | Coinbase | Base serialization |
| --- | --- | --- |
| `sizeBlock 2` | `scriptSig` `51 51`, one output of 0 with the `scriptPubKey` `51 51` | 60 bytes and 4 bytes of scripts: 64 bytes |
| `sizeBlock 0` | `scriptSig` `51 51`, one output of 0 with an empty `scriptPubKey` | 60 bytes and 2 bytes of scripts: 62 bytes |

Each block has one transaction, no proof of work and no Merkle root, so both witnesses clear `fCheckPOW` and `fCheckMerkleRoot`.
The other checks of `validateBlock` run.
A block has no script to run, so the verifier is never called.
The kernel evaluates each check alone with `decide +kernel`.
-/

@[expose] public section

namespace DogeLib.Proposals.No64ByteTransactions

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Serialization DogeLib.Work
open DogeLib.Proposals.Framework
open DogeLib.Proposals.RelativeLockTime (witnessHeader witnessContext witnessVerifier witnessScriptSig
  witness_not_genesis witness_contextualHeader eq_ok_of_isOk exists_ok_of_isOk)

variable {ρ' μ' : Type}

/-! ## The whole revision -/

/--
The tests of the active revision on a list of transactions, where the first transaction has the index `index`.
If `i` is the first position of a transaction of 64 bytes, the result is the rejection `RevisionError.size64 (index + i)`.
If the list has no such transaction, the result is an acceptance.
-/
theorem blockTxTestsFrom_blockTxTest (height : Nat) : ∀ (index : Nat) (txs : List Transaction),
    blockTxTestsFrom (blockTxTest true height) index txs =
      match txs.findIdx? size64 with
      | some i => .rejected (.inr (.size64 (index + i)))
      | none => .ok ()
  | _, [] => rfl
  | index, tx :: rest => by
    unfold blockTxTestsFrom
    rw [List.findIdx?_cons]
    cases h : size64 tx with
    | true => simp [blockTxTest, h]
    | false =>
      simp only [blockTxTest, h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [blockTxTestsFrom_blockTxTest height (index + 1) rest]
      cases rest.findIdx? size64 with
      | none => rfl
      | some i => simp [Nat.add_assoc, Nat.add_comm 1 i]

/--
The target `no64ByteTransactions_eq` of design record 0017, section 9.3: the whole active revision, for every context.

1. If a check of `checksBeforeConnect` fails, the revision is the embedded result of `validateBlock`.
2. If the four checks pass and a transaction of the block has 64 bytes, the revision rejects with `RevisionError.size64 i`. `i` is the index of the first such transaction.
3. If the four checks pass and no transaction has 64 bytes, the revision is the embedded result of `validateBlock`.

The checks are those of `validateBlock`, with the lock-time arguments of the context.

In case 2 the revision does not run `ConnectBlock`.
There `validateBlock` can accept the block, reject it, or give a result outside the model.
So acceptance differs exactly when `validateBlock` accepts a block and one of its transactions has 64 bytes.
The verdict also changes from unsupported to rejected in case 2, when `validateBlock` gives a result outside the model.
No other verdict changes.
For every pair of embeddings, verifier, pair of flags, context, coin set and block.
-/
theorem no64ByteTransactions_eq (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) :
    validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
      match checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b,
          b.transactions.findIdx? size64 with
      | .ok (), some i => .rejected (V.connect (.inr (.size64 i)))
      | _, _ => V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) := by
  have htests : blockTxTests (blockRevision verify) true ctx b =
      match b.transactions.findIdx? size64 with
      | some i => .rejected (.inr (.size64 i))
      | none => .ok () := by
    have h := blockTxTestsFrom_blockTxTest ctx.height 0 b.transactions
    simp only [Nat.zero_add] at h
    exact h
  have hconn : connectBlockWith E (blockRevision verify) true true (connectContextOf ctx b) s b =
      connectBlockWith E (BlockRevision.baseline id id verify) true true (connectContextOf ctx b) s b :=
    connectBlockWith_congr_revision E true (fun _ _ _ _ _ _ _ _ _ => rfl) rfl (fun _ _ _ _ _ _ => rfl)
  have hbase : V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) =
      V.afterChecks (checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b) fun _ =>
        connectBlockWith E (blockRevision verify) true true (connectContextOf ctx b) s b := by
    rw [← validateBlockWithActive_ofBaseline V E id id verify true,
      validateBlockWithActive_of_tests_ok V E fCheckPOW fCheckMerkleRoot s
        (headerTestOf_baseline id id verify true ctx b) (blockTxTests_baseline id id verify true ctx b), hconn]
    rfl
  have hlt : (blockRevision verify).lockTimeArgs true ctx b = baselineLockTimeArgs ctx := rfl
  rw [hbase]
  unfold validateBlockWithActive
  rw [htests, hlt, headerTestOf_of_accept (rev := blockRevision verify) (active := true) (ctx := ctx) (b := b) rfl]
  generalize checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b = c
  generalize connectBlockWith E (blockRevision verify) true true (connectContextOf ctx b) s b = k
  cases c with
  | error e => rfl
  | ok u =>
    cases u
    cases b.transactions.findIdx? size64 <;> rfl

/--
The target `no64ByteTransactions_eq_of_untouched` of design record 0017, section 9.3.
Take a block in which no transaction has a base serialization of 64 bytes.
Then `validateBlockWithActive` with the active revision equals the embedded result of `validateBlock`.
The equality covers every acceptance, each rejection and each result outside the model.
For every pair of embeddings, verifier, pair of flags, context and coin set.
-/
theorem no64ByteTransactions_eq_of_untouched (V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ')
    (E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason) (verify : SignatureVerifier)
    (fCheckPOW fCheckMerkleRoot : Bool) (ctx : ValidateContext) (s : CoinSet) {b : Block}
    (hfree : ∀ tx ∈ b.transactions, (Codec.encode tx).length ≠ 64) :
    validateBlockWithActive V E (blockRevision verify) true fCheckPOW fCheckMerkleRoot ctx s b =
      V.ofBaseline E id id (validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b) := by
  have hnone : b.transactions.findIdx? size64 = none := by
    rw [List.findIdx?_eq_none_iff]
    intro tx hmem
    have := hfree tx hmem
    simpa [size64] using this
  rw [no64ByteTransactions_eq, hnone]
  cases checksBeforeConnect fCheckPOW fCheckMerkleRoot ctx (baselineLockTimeArgs ctx) b with
  | error e => rfl
  | ok u => cases u; rfl

/-! ## The witness blocks -/

/-- A script of `n` bytes `0x51`, for `n` at most 2. -/
def sizeScript : Nat → Transaction.Script
  | 0 => ⟨⟨[], by decide⟩⟩
  | 1 => ⟨⟨[0x51], by decide⟩⟩
  | _ => ⟨⟨[0x51, 0x51], by decide⟩⟩

/-- A coinbase with version 1, the `scriptSig` `51 51`, the sequence `0xffffffff`, one output of 0 whose `scriptPubKey` is `sizeScript spk`, and lock time 0. -/
def sizeCoinbase (spk : Nat) : Transaction :=
  { version := 1
    inputs := ⟨[{ prevout := OutPoint.null, scriptSig := witnessScriptSig, sequence := 0xffffffff }], by decide⟩
    outputs := ⟨[{ value := 0, scriptPubKey := sizeScript spk }], by simp⟩
    lockTime := 0 }

/-- A witness block: the header `witnessHeader` and the one transaction `sizeCoinbase spk`. -/
def sizeBlock (spk : Nat) : Block :=
  { header := witnessHeader
    vtx := ⟨[⟨sizeCoinbase spk, [WitnessStack.empty], rfl⟩], by simp⟩ }

/-- The arguments of a witness: `sizeBlock spk` on the empty coin set, in the witness context. The proof-of-work check and the Merkle check are off, and the verifier is unavailable. -/
def sizeArgs (spk : Nat) : BlockArgs :=
  { verify := witnessVerifier
    fCheckPOW := false
    fCheckMerkleRoot := false
    ctx := witnessContext
    coins := CoinSet.empty
    block := sizeBlock spk }

/-- The four checks before `ConnectBlock` on a witness block are the result of the body check, for every pair of lock-time arguments. -/
theorem size_checks (spk : Nat) (args : Bool × Int)
    (hcb : checkBlock WorkNetwork.mainnet false false (sizeBlock spk) = .ok ()) :
    checksBeforeConnect false false witnessContext args (sizeBlock spk) =
      checkStep .contextualBody
        (contextualCheckBlockBody witnessContext.height args.2 args.1 witnessContext.segwitActive
          (sizeBlock spk)) fun _ => .ok () :=
  checksBeforeConnect_eq_body (b := sizeBlock spk) witness_not_genesis witness_contextualHeader hcb

set_option maxRecDepth 1000000 in
/-- `validateBlock` accepts each of the two witness blocks, and the four checks before `ConnectBlock` pass on it. -/
theorem size_baseline (spk : Nat) (h : spk = 0 ∨ spk = 2) :
    checksBeforeConnect false false witnessContext (baselineLockTimeArgs witnessContext) (sizeBlock spk) = .ok () ∧
      ∃ r, baselineValidate (sizeArgs spk) = .ok r := by
  have key : ∀ spk, checkBlock WorkNetwork.mainnet false false (sizeBlock spk) = .ok () →
      contextualCheckBlockBody witnessContext.height (baselineLockTimeArgs witnessContext).2
        (baselineLockTimeArgs witnessContext).1 witnessContext.segwitActive (sizeBlock spk) = .ok () →
      (∃ r, connectBlock witnessVerifier true (connectContextOf witnessContext (sizeBlock spk)) CoinSet.empty
        (sizeBlock spk) = .ok r) →
      checksBeforeConnect false false witnessContext (baselineLockTimeArgs witnessContext) (sizeBlock spk) = .ok () ∧
        ∃ r, baselineValidate (sizeArgs spk) = .ok r := by
    intro spk hcb hbody ⟨r, hr⟩
    have hchecks : checksBeforeConnect false false witnessContext (baselineLockTimeArgs witnessContext)
        (sizeBlock spk) = .ok () := by
      rw [size_checks _ _ hcb, hbody]
      rfl
    refine ⟨hchecks, r, ?_⟩
    show validateBlock witnessVerifier false false witnessContext CoinSet.empty (sizeBlock spk) = .ok r
    rw [validateBlock_eq_checks, hchecks]
    simp only [hr]
  rcases h with rfl | rfl
  · exact key 0 (eq_ok_of_isOk (by decide +kernel)) (eq_ok_of_isOk (by decide +kernel))
      (exists_ok_of_isOk (by decide +kernel))
  · exact key 2 (eq_ok_of_isOk (by decide +kernel)) (eq_ok_of_isOk (by decide +kernel))
      (exists_ok_of_isOk (by decide +kernel))

/-- The coinbase of `sizeBlock 2` has a base serialization of 64 bytes, and the coinbase of `sizeBlock 0` has 62 bytes. -/
theorem sizeCoinbase_length : (Codec.encode (sizeCoinbase 2)).length = 64 ∧ (Codec.encode (sizeCoinbase 0)).length = 62 := by
  constructor <;> simp [Transaction.encode_length, sizeCoinbase, sizeScript, witnessScriptSig, TxIn.encodedLength,
    TxOut.encodedLength, Transaction.Script.encodedLength, CompactSize.compactSizeLength]

/-! ## The witnesses -/

/--
The target `no64ByteTransactions_strict` of design record 0017, section 9.3. Block-level.
`validateBlock` accepts the made block `sizeBlock 2`, whose coinbase has a base serialization of 64 bytes.
The active revision rejects it with `RevisionError.size64 0`: the transaction at index 0 has 64 bytes.
-/
theorem no64ByteTransactions_strict :
    (∃ r, baselineValidate (sizeArgs 2) = .ok r) ∧
      revisedValidate true (sizeArgs 2) = .rejected (.inr (.size64 0)) := by
  obtain ⟨hchecks, hb⟩ := size_baseline 2 (.inr rfl)
  refine ⟨hb, ?_⟩
  have hidx : (sizeBlock 2).transactions.findIdx? size64 = some 0 := by
    have h : size64 (sizeCoinbase 2) = true := (size64_iff _).mpr sizeCoinbase_length.1
    show [sizeCoinbase 2].findIdx? size64 = some 0
    simp [List.findIdx?_cons, h]
  show validateBlockWithActive validateEmbedding connectEmbedding (blockRevision witnessVerifier) true false false
    witnessContext CoinSet.empty (sizeBlock 2) = _
  rw [no64ByteTransactions_eq, hchecks, hidx]
  rfl

/--
The target `no64ByteTransactions_use` of design record 0017, section 9.3. Block-level.
The active revision accepts the made block `sizeBlock 0`, whose one transaction has 62 bytes.
The rule runs on the block (`RunsSizeTest`): the block has a transaction, and the test reads its size.
-/
theorem no64ByteTransactions_use :
    (∃ r, revisedValidate true (sizeArgs 0) = .ok r) ∧ RunsSizeTest (sizeArgs 0) := by
  obtain ⟨_, r, hr⟩ := size_baseline 0 (.inl rfl)
  refine ⟨⟨r, ?_⟩, ?_⟩
  · show validateBlockWithActive validateEmbedding connectEmbedding (blockRevision witnessVerifier) true false false
      witnessContext CoinSet.empty (sizeBlock 0) = _
    rw [no64ByteTransactions_eq_of_untouched]
    · have hr' : validateBlock witnessVerifier false false witnessContext CoinSet.empty (sizeBlock 0) = .ok r := hr
      rw [hr']
      rfl
    · intro tx hmem
      have htx : tx = sizeCoinbase 0 := by
        have : tx ∈ [sizeCoinbase 0] := hmem
        simpa using this
      rw [htx, sizeCoinbase_length.2]
      decide
  · show (sizeBlock 0).transactions ≠ []
    show [sizeCoinbase 0] ≠ []
    simp

/--
The target `no64ByteTransactions_softFork` of design record 0017, section 9.3.
The revision is a soft fork of `validateBlock` at the level of one block, in the sense of the framework's `SoftFork`.
The embedding is `embedBaseline`, and the use predicate is `RunsSizeTest`.
The four parts are `no64ByteTransactions_inactive_eq`, `no64ByteTransactions_restricts`, `no64ByteTransactions_strict` and `no64ByteTransactions_use`.

Block-level: the statement is about one block on a supplied coin set and view, for mainnet rules.
It is not a soft-fork claim about the network, and it says nothing about fork choice, convergence or liveness.
-/
theorem no64ByteTransactions_softFork :
    SoftFork embedBaseline baselineVerdict BlockOutcome.verdict RunsSizeTest baselineValidate revisedValidate where
  inactive_eq := fun a =>
    no64ByteTransactions_inactive_eq validateEmbedding connectEmbedding a.verify a.fCheckPOW a.fCheckMerkleRoot
      a.ctx a.coins a.block
  restricts := fun active a h => by
    obtain ⟨r, hr⟩ := BlockOutcome.verdict_eq_accepted_iff.mp h
    have hb : baselineValidate a = .ok r := no64ByteTransactions_restricts hr
    rw [hb]
    rfl
  strict := by
    obtain ⟨⟨r, hb⟩, hr⟩ := no64ByteTransactions_strict
    exact ⟨sizeArgs 2, by rw [hb]; rfl, by rw [hr]; rfl⟩
  use := by
    obtain ⟨⟨r, hr⟩, hruns⟩ := no64ByteTransactions_use
    exact ⟨sizeArgs 0, by rw [hr]; rfl, hruns⟩

end DogeLib.Proposals.No64ByteTransactions
