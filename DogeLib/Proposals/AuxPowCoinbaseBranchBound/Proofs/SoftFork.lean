module

public import DogeLib.Block.Proofs.AuxPowCheck
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Block
public import DogeLib.Proposals.RelativeLockTime.Proofs.Witnesses
public import DogeLib.Work.Proofs.MedianTimePast

/-!
# Proofs: `Proposals.AuxPowCoinbaseBranchBound`, the block-level soft fork

The witnesses and the soft fork of design record 0018, section 9.3.

- `branchAux_check`: `AuxPow.check` accepts the payload of each witness block, for every length of its coinbase branch.
- `auxPowCoinbaseBranchBound_strict`: a block that `validateBlock` accepts and the active revision rejects with `RevisionError.coinbaseBranchTooLong 31`.
- `auxPowCoinbaseBranchBound_use`: a block with a coinbase branch of 30 hashes that the active revision accepts, on which the rule runs (`RunsBranchTest`).
- `auxPowCoinbaseBranchBound_softFork`: the framework's `SoftFork` for the revision and `validateBlock`. Block-level.

Every theorem is block-level: it is about one block on a supplied coin set and view, for mainnet rules.
None is a soft-fork claim about the network, and none says anything about fork choice, convergence or liveness.

## The witness blocks

`branchBlock n` is a made block at height 371,337 on a made view. It is not a block of mainnet.

- The view has eleven entries, at heights 371,336 down to 371,326, each with the `nBits` `0x1e0ffff0`.
  The predecessor has the time 1,410,464,060, and each of its ten ancestors has the time 1,410,464,000.
  With 60 seconds between the predecessor and its parent, `nextWorkRequired` gives `0x1e0ffff0` again (`branch_nextWork`).
- The header has the version `0x00620102`: the AuxPoW flag, the chain ID `0x62` and the base version 2.
  It has a zero `hashPrevBlock`, the time 1,410,464,061 and the `nBits` `0x1e0ffff0`.
  Its `hashMerkleRoot` is the transaction ID of the one transaction of the block.
  The adjusted time is the time of the block.
- The block has one transaction, a coinbase with the `scriptSig` `51 51` and one output of 0 with an empty script.
- The AuxPoW of the header is `branchAux n`, with a coinbase branch of `n` hashes.

`branchAux n` has one parent coinbase for every `n`.
The script of its one input is the merged-mining marker, the hash of the header of the block in display order, the size 1 and the nonce 0.
The chain branch is empty, and both indices are 0.
The parent header has the version 1, and so the chain ID 0.
The coinbase branch is `branchHashes n`: hash `i` has `i` as its first byte and 31 zero bytes.
The `hashMerkleRoot` of the parent header is the fold of the transaction ID of the parent coinbase along that branch.

## The flag `fCheckPOW`

Both witnesses have `fCheckPOW` false and `fCheckMerkleRoot` true.
The kernel computes no scrypt digest, so no witness can have `fCheckPOW` true.
With `fCheckPOW` false, `validateBlock` runs no test of the AuxPoW (design record 0018, section 6.6).
So the acceptance by `validateBlock` in `auxPowCoinbaseBranchBound_strict` does not show that a node at the pin accepts the header.
Each witness states separately that `AuxPow.check` accepts the AuxPoW of its block, with the hash and the chain ID of the header and `fStrictChainId` true.
No theorem here states that the scrypt digest of the parent header meets the target.

## How the kernel computes the witnesses

The kernel evaluates each check of `validateBlock` alone with `decide +kernel`.
Two computations have a proof in the place of an evaluation:

- The median time past sorts with `List.mergeSort`, which the kernel does not unfold.
  `medianTimePast_mem` gives that the median is the time of an entry of the view, and the time of the header is above the time of every entry (`branch_contextualHeader`).
- The kernel evaluates `AuxPow.check` once, on `branchAux 0`, whose coinbase branch is empty.
  `AuxPow.check_pad` gives the check of `branchAux n` from it.
  So the kernel folds no branch of 30 or 31 hashes for `AuxPow.check`.
-/

@[expose] public section

namespace DogeLib.Proposals.AuxPowCoinbaseBranchBound

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Serialization DogeLib.Work
open DogeLib.Proposals.Framework
open DogeLib.Proposals.RelativeLockTime (witnessVerifier witnessScriptSig emptyScript eq_ok_of_isOk exists_ok_of_isOk
  eq_ok_of_test)

/-! ## The view and the header -/

/-- The time of each ancestor of the predecessor in the witness view. -/
def branchTime : UInt32 := 1410464000

/-- The predecessor of the witness blocks: height 371,336, 60 seconds after its parent. -/
def branchPrev : BlockIndex := ⟨371336, branchTime + 60, 0x1e0ffff0⟩

/-- The ten ancestors of the predecessor: heights 371,335 down to 371,326, each with the time `branchTime` and the `nBits` of the predecessor. -/
def branchAncestors : List BlockIndex := (List.range 10).map fun i => ⟨371335 - i, branchTime, 0x1e0ffff0⟩

/-- The coinbase of the witness blocks: version 1, the `scriptSig` `51 51`, the sequence `0xffffffff`, one output of 0 with an empty script, and lock time 0. -/
def branchCoinbase : Transaction :=
  { version := 1
    inputs := ⟨[{ prevout := OutPoint.null, scriptSig := witnessScriptSig, sequence := 0xffffffff }], by decide⟩
    outputs := ⟨[{ value := 0, scriptPubKey := emptyScript }], by decide⟩
    lockTime := 0 }

/--
The 80 bytes of the header of the witness blocks.
The version `0x00620102` has the AuxPoW flag, the chain ID `0x62` and the base version 2.
`hashPrevBlock` is zero, and `hashMerkleRoot` is the transaction ID of `branchCoinbase`.
The time is `branchTime + 61`, and the `nBits` is the value that the view requires.
-/
def branchPure : PureBlockHeader :=
  ⟨0x00620102, Hash256.zero, branchCoinbase.txid, branchTime + 61, 0x1e0ffff0, 0⟩

/-- The context of the witness blocks: the view of eleven entries, the adjusted time `branchTime + 61`, no checkpoint, and no active version-bits state. -/
def branchContext : ValidateContext :=
  { view := branchPrev :: branchAncestors
    adjustedTime := 1410464061
    lastCheckpointHeight := none
    csvActive := false
    segwitActive := false
    prevMedianTimePast := 0
    bip34Ancestor := none }

/-! ## The AuxPoW -/

/-- Hash `i` of a witness branch: the first byte is `i` modulo 256, and the 31 other bytes are zero. -/
def branchHash (i : Nat) : Hash256 := ⟨i.toUInt8 :: List.replicate 31 0, by simp⟩

/-- A witness branch of `n` hashes: `branchHash 0` to `branchHash (n - 1)`. Two hashes of a branch of at most 256 hashes differ. -/
def branchHashes (n : Nat) : List Hash256 := (List.range n).map branchHash

/-- A witness branch has `n` hashes. -/
theorem branchHashes_length (n : Nat) : (branchHashes n).length = n := by
  simp [branchHashes]

/--
The script of the input of the parent coinbase.
It holds the merged-mining marker, the hash of `branchPure` in display order, the size 1 and the nonce 0.
-/
def branchParentScript : Transaction.Script :=
  ⟨⟨mergedMiningMarker ++ branchPure.getHash.displayBytes ++ [1, 0, 0, 0, 0, 0, 0, 0], by
    simp [mergedMiningMarker, Hash256.displayBytes, branchPure.getHash.property]⟩⟩

/-- The parent coinbase of the witness blocks: one input with `branchParentScript`, and one output of 0 with an empty script. -/
def branchParentCoinbase : Transaction :=
  { version := 1
    inputs := ⟨[{ prevout := OutPoint.null, scriptSig := branchParentScript, sequence := 0xffffffff }], by decide⟩
    outputs := ⟨[{ value := 0, scriptPubKey := emptyScript }], by decide⟩
    lockTime := 0 }

/--
The AuxPoW of a witness block, with a coinbase branch of `n` hashes.
The parent coinbase is `branchParentCoinbase`, at index 0.
The chain branch is empty, and the chain index is 0.
The parent header has the version 1, and its `hashMerkleRoot` is the fold of the transaction ID of the parent coinbase along `branchHashes n`.
-/
def branchAux (n : Nat) (bound : n < 2 ^ 64 := by decide) : AuxPow :=
  { tx := ⟨branchParentCoinbase, [WitnessStack.empty], rfl⟩
    hashBlock := Hash256.zero
    merkleBranch := ⟨branchHashes n, by rw [branchHashes_length]; exact bound⟩
    index := 0
    chainMerkleBranch := ⟨[], by decide⟩
    chainIndex := 0
    parentBlock :=
      ⟨1, Hash256.zero, checkMerkleBranch branchParentCoinbase.txid (branchHashes n) 0, branchTime, 0x1e0ffff0, 0⟩ }

set_option maxRecDepth 1000000 in
/-- `AuxPow.check` accepts the payload with an empty coinbase branch, for the hash of `branchPure`, the chain ID `0x62` and `fStrictChainId` true. The kernel evaluates the check. -/
theorem branchAux_zero_check : (branchAux 0).check branchPure.getHash 0x62 true = .ok () :=
  eq_ok_of_isOk (by decide +kernel)

/--
`AuxPow.check` accepts `branchAux n` for every `n` below `2 ^ 64`, with the hash and the chain ID of `branchPure` and `fStrictChainId` true.
The proof is `AuxPow.check_pad` on `branchAux 0`, so it folds no branch.
-/
theorem branchAux_check (n : Nat) (bound : n < 2 ^ 64) :
    (branchAux n bound).check branchPure.getHash branchPure.chainId true = .ok () :=
  AuxPow.check_pad _ _ _ _ branchAux_zero_check (branchHashes n) (by
    show ([] ++ branchHashes n).length < 2 ^ 64
    rw [List.nil_append, branchHashes_length]
    exact bound)

/-- The coinbase branch of `branchAux n` has `n` hashes. -/
theorem branchAux_length (n : Nat) (bound : n < 2 ^ 64) : (branchAux n bound).merkleBranch.val.length = n :=
  branchHashes_length n

/-! ## The blocks -/

/-- A witness block: the header `branchPure` with the AuxPoW `branchAux n`, and the one transaction `branchCoinbase`. -/
def branchBlock (n : Nat) (bound : n < 2 ^ 64 := by decide) : Block :=
  { header := ⟨branchPure, some (branchAux n bound)⟩
    vtx := ⟨[⟨branchCoinbase, [WitnessStack.empty], rfl⟩], by simp⟩ }

/-- The arguments of a witness: `branchBlock n` on the empty coin set, in the witness context. The proof-of-work check is off, the Merkle check is on, and the verifier is unavailable. -/
def branchArgs (n : Nat) (bound : n < 2 ^ 64 := by decide) : BlockArgs :=
  { verify := witnessVerifier
    fCheckPOW := false
    fCheckMerkleRoot := true
    ctx := branchContext
    coins := CoinSet.empty
    block := branchBlock n bound }

/--
The rule runs on the block.
The hash of the block is not the hash of the mainnet genesis block, and the header has an AuxPoW, so `coinbaseBranchLength` gives a length.
On such a block that passes the four checks before `ConnectBlock`, the test of the active revision compares that length with 30.

The predicate does not say that `AuxPow.check` ran: with `fCheckPOW` false, `validateBlock` runs no test of the AuxPoW.
`auxPowCoinbaseBranchBound_use` states the result of `AuxPow.check` on its block in a clause of its own.
-/
def RunsBranchTest (a : BlockArgs) : Prop :=
  some a.block.header.pure.getHash ≠ genesisHash? WorkNetwork.mainnet ∧
    ∃ n, coinbaseBranchLength a.block.header = some n

/-! ## The checks of the witness blocks -/

/-- The view of the witness context requires the `nBits` of the witness header, for a block with the time of that header. -/
theorem branch_nextWork :
    nextWorkRequired .mainnet (branchPrev :: branchAncestors) branchPure.nTime = .ok 0x1e0ffff0 :=
  eq_ok_of_test (by decide +kernel)

set_option maxRecDepth 1000000 in
/-- The header of the witness blocks does not have the hash of the mainnet genesis block. -/
theorem branch_not_genesis : (some branchPure.getHash == genesisHash? WorkNetwork.mainnet) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
/--
`contextualCheckBlockHeader` accepts the header of the witness blocks on the witness view.
The median time past is the time of an entry of the view (`medianTimePast_mem`), and the time of the header is above the time of every entry.
-/
theorem branch_contextualHeader :
    contextualCheckBlockHeader WorkNetwork.mainnet branchPure branchContext.view
      branchContext.adjustedTime branchContext.lastCheckpointHeight = .ok () := by
  have hok : (medianTimePast (branchPrev :: branchAncestors)).isOk = true := by decide +kernel
  obtain ⟨m, hm⟩ := exists_ok_of_isOk hok
  obtain ⟨entry, hmem, htime⟩ := medianTimePast_mem branchPrev branchAncestors m hm
  have hall : ∀ e ∈ branchPrev :: branchAncestors, e.getBlockTime < branchPure.getBlockTime := by decide +kernel
  have hlt : m < branchPure.getBlockTime := htime ▸ hall entry (List.mem_of_mem_take hmem)
  refine (contextualCheck_eq_ok_iff _ _ branchPrev branchAncestors _ _).mpr
    ⟨m, 0x1e0ffff0, hm, branch_nextWork, ?_, ?_, ?_, ?_, ?_, hlt, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro checkpoint h
    cases h
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The four checks before `ConnectBlock` on a witness block are the result of the body check, for every pair of lock-time arguments. -/
theorem branch_checks (n : Nat) (bound : n < 2 ^ 64) (args : Bool × Int)
    (hcb : checkBlock WorkNetwork.mainnet false true (branchBlock n bound) = .ok ()) :
    checksBeforeConnect false true branchContext args (branchBlock n bound) =
      checkStep .contextualBody
        (contextualCheckBlockBody branchContext.height args.2 args.1 branchContext.segwitActive
          (branchBlock n bound)) fun _ => .ok () :=
  checksBeforeConnect_eq_body (b := branchBlock n bound) branch_not_genesis branch_contextualHeader hcb

/-- If the body checks and `connectBlock` accept a witness block, the four checks before `ConnectBlock` pass on it, and `validateBlock` accepts it. -/
theorem branch_baseline_of (n : Nat) (bound : n < 2 ^ 64)
    (hcb : checkBlock WorkNetwork.mainnet false true (branchBlock n bound) = .ok ())
    (hbody : contextualCheckBlockBody branchContext.height (baselineLockTimeArgs branchContext).2
      (baselineLockTimeArgs branchContext).1 branchContext.segwitActive (branchBlock n bound) = .ok ())
    (hconn : ∃ r, connectBlock witnessVerifier true (connectContextOf branchContext (branchBlock n bound))
      CoinSet.empty (branchBlock n bound) = .ok r) :
    checksBeforeConnect false true branchContext (baselineLockTimeArgs branchContext) (branchBlock n bound) = .ok () ∧
      ∃ r, baselineValidate (branchArgs n bound) = .ok r := by
  obtain ⟨r, hr⟩ := hconn
  have hchecks : checksBeforeConnect false true branchContext (baselineLockTimeArgs branchContext)
      (branchBlock n bound) = .ok () := by
    rw [branch_checks _ _ _ hcb, hbody]
    rfl
  refine ⟨hchecks, r, ?_⟩
  show validateBlock witnessVerifier false true branchContext CoinSet.empty (branchBlock n bound) = .ok r
  rw [validateBlock_eq_checks, hchecks]
  simp only [hr]

set_option maxRecDepth 1000000 in
/-- `validateBlock` accepts the witness block with 30 hashes, and the four checks before `ConnectBlock` pass on it. The kernel evaluates the body checks and `connectBlock`. -/
theorem branch_baseline_30 :
    checksBeforeConnect false true branchContext (baselineLockTimeArgs branchContext) (branchBlock 30) = .ok () ∧
      ∃ r, baselineValidate (branchArgs 30) = .ok r :=
  branch_baseline_of 30 (by decide) (eq_ok_of_isOk (by decide +kernel)) (eq_ok_of_isOk (by decide +kernel))
    (exists_ok_of_isOk (by decide +kernel))

set_option maxRecDepth 1000000 in
/-- `validateBlock` accepts the witness block with 31 hashes, and the four checks before `ConnectBlock` pass on it. The kernel evaluates the body checks and `connectBlock`. -/
theorem branch_baseline_31 :
    checksBeforeConnect false true branchContext (baselineLockTimeArgs branchContext) (branchBlock 31) = .ok () ∧
      ∃ r, baselineValidate (branchArgs 31) = .ok r :=
  branch_baseline_of 31 (by decide) (eq_ok_of_isOk (by decide +kernel)) (eq_ok_of_isOk (by decide +kernel))
    (exists_ok_of_isOk (by decide +kernel))

/-- The hash of a witness block is not the hash of the mainnet genesis block, as a statement about the two options. -/
theorem branch_hash_ne_genesis : some branchPure.getHash ≠ genesisHash? WorkNetwork.mainnet := by
  intro h
  have := branch_not_genesis
  rw [h] at this
  simp at this

set_option maxRecDepth 1000000 in
/-- The header of the witness blocks has the AuxPoW flag and the chain ID `0x62`, the AuxPoW chain ID of mainnet. -/
theorem branchPure_flags :
    branchPure.isAuxpow = true ∧ branchPure.chainId = 0x62 ∧
      branchPure.chainId = (getAuxPowParams WorkNetwork.mainnet 0).auxpowChainId := by
  decide +kernel

/-! ## The witnesses -/

/--
The target `auxPowCoinbaseBranchBound_strict` of design record 0018, section 9.3. Block-level.
Take the made block `branchBlock 31`, whose AuxPoW has a coinbase branch of 31 hashes, with `fCheckPOW` false and `fCheckMerkleRoot` true.

- `validateBlock` accepts the block.
- The active revision rejects it with `RevisionError.coinbaseBranchTooLong 31`.
- The header has the AuxPoW flag and the chain ID `0x62`, the AuxPoW chain ID of mainnet.
- `AuxPow.check` accepts the AuxPoW of the block, with the hash and the chain ID of the header and `fStrictChainId` true.

With `fCheckPOW` false, `validateBlock` runs no test of the AuxPoW, so the first clause alone does not show that a node at the pin accepts the header.
The last clause gives the check of the AuxPoW. No clause states the scrypt digest of the parent header (design record 0018, section 6.6).
-/
theorem auxPowCoinbaseBranchBound_strict :
    (branchArgs 31).fCheckPOW = false ∧
    (∃ r, baselineValidate (branchArgs 31) = .ok r) ∧
    revisedValidate true (branchArgs 31) = .rejected (.inr (.coinbaseBranchTooLong 31)) ∧
    (branchBlock 31).header.pure.isAuxpow = true ∧
    (branchBlock 31).header.pure.chainId = (getAuxPowParams WorkNetwork.mainnet 0).auxpowChainId ∧
    ∃ a, (branchBlock 31).header.auxpow = some a ∧ a.merkleBranch.val.length = 31 ∧
      a.check (branchBlock 31).header.pure.getHash (branchBlock 31).header.pure.chainId true = .ok () := by
  obtain ⟨hchecks, hb⟩ := branch_baseline_31
  refine ⟨rfl, hb, ?_, branchPure_flags.1, branchPure_flags.2.2, branchAux 31, rfl, branchAux_length 31 _,
    branchAux_check 31 _⟩
  have h := (auxPowCoinbaseBranchBound_eq validateEmbedding connectEmbedding witnessVerifier false true
    branchContext CoinSet.empty (branchBlock 31)).2.1 hchecks branch_hash_ne_genesis (branchAux 31) rfl
    (by rw [branchAux_length]; decide)
  rw [branchAux_length] at h
  exact h

/--
The target `auxPowCoinbaseBranchBound_use` of design record 0018, section 9.3. Block-level.
Take the made block `branchBlock 30`: the block of the strictness witness with a coinbase branch of 30 hashes, with `fCheckPOW` false and `fCheckMerkleRoot` true.

- The active revision accepts the block.
- The rule runs on the block (`RunsBranchTest`): the hash is not the genesis hash, and the header has an AuxPoW.
- `AuxPow.check` accepts the AuxPoW of the block, with the hash and the chain ID of the header and `fStrictChainId` true.

With `fCheckPOW` false, the revision runs no test of the AuxPoW other than the rule.
The last clause gives the check of the AuxPoW. No clause states the scrypt digest of the parent header.
-/
theorem auxPowCoinbaseBranchBound_use :
    (∃ r, revisedValidate true (branchArgs 30) = .ok r) ∧ RunsBranchTest (branchArgs 30) ∧
    ∃ a, (branchBlock 30).header.auxpow = some a ∧ a.merkleBranch.val.length = 30 ∧
      a.check (branchBlock 30).header.pure.getHash (branchBlock 30).header.pure.chainId true = .ok () := by
  obtain ⟨_, r, hr⟩ := branch_baseline_30
  refine ⟨⟨r, ?_⟩, ⟨branch_hash_ne_genesis, 30, ?_⟩, branchAux 30, rfl, branchAux_length 30 _, branchAux_check 30 _⟩
  · show validateBlockWithActive validateEmbedding connectEmbedding (blockRevision witnessVerifier) true false true
      branchContext CoinSet.empty (branchBlock 30) = _
    rw [auxPowCoinbaseBranchBound_eq_of_untouched validateEmbedding connectEmbedding witnessVerifier false true
      branchContext CoinSet.empty (.inr ⟨branchAux 30, rfl, by rw [branchAux_length]; decide⟩)]
    have hr' : validateBlock witnessVerifier false true branchContext CoinSet.empty (branchBlock 30) = .ok r := hr
    rw [hr']
    rfl
  · show Option.map (fun a => a.merkleBranch.val.length) (some (branchAux 30)) = some 30
    rw [Option.map_some, branchAux_length]

/--
The target `auxPowCoinbaseBranchBound_softFork` of design record 0018, section 9.3.
The revision is a soft fork of `validateBlock` at the level of one block, in the sense of the framework's `SoftFork`.
The embedding is `embedBaseline`, and the use predicate is `RunsBranchTest`.
The four parts are `auxPowCoinbaseBranchBound_inactive_eq`, `auxPowCoinbaseBranchBound_restricts`, `auxPowCoinbaseBranchBound_strict` and `auxPowCoinbaseBranchBound_use`.

Block-level: the statement is about one block on a supplied coin set and view, for mainnet rules.
It is not a soft-fork claim about the network, and it says nothing about fork choice, convergence or liveness.
Both witnesses have `fCheckPOW` false, so the strictness part is strictness against the baseline that runs no test of the AuxPoW.
-/
theorem auxPowCoinbaseBranchBound_softFork :
    SoftFork embedBaseline baselineVerdict BlockOutcome.verdict RunsBranchTest baselineValidate revisedValidate where
  inactive_eq := fun a =>
    auxPowCoinbaseBranchBound_inactive_eq validateEmbedding connectEmbedding a.verify a.fCheckPOW a.fCheckMerkleRoot
      a.ctx a.coins a.block
  restricts := fun active a h => by
    obtain ⟨r, hr⟩ := BlockOutcome.verdict_eq_accepted_iff.mp h
    have hb : baselineValidate a = .ok r := auxPowCoinbaseBranchBound_restricts hr
    rw [hb]
    rfl
  strict := by
    obtain ⟨-, ⟨r, hb⟩, hr, -⟩ := auxPowCoinbaseBranchBound_strict
    exact ⟨branchArgs 31, by rw [hb]; rfl, by rw [hr]; rfl⟩
  use := by
    obtain ⟨⟨r, hr⟩, hruns, -⟩ := auxPowCoinbaseBranchBound_use
    exact ⟨branchArgs 30, by rw [hr]; rfl, hruns⟩

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
