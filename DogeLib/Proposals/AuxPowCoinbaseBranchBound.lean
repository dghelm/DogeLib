module

public import DogeLib.Proposals.Framework.Block
public import DogeLib.Proposals.Framework.Compatibility
public import DogeLib.Proposals.Framework.Header

/-!
# `Proposals.AuxPowCoinbaseBranchBound`

A proposed revision of the Dogecoin header rules: from an activation height, a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes.
Design record 0018 sets the contract.

The *coinbase branch* is `AuxPow.merkleBranch`: the Merkle branch from the transaction of the AuxPoW to the Merkle root of the parent header.
The *chain branch* is `AuxPow.chainMerkleBranch`.
Dogecoin Core at the pin rejects a chain branch of more than 30 hashes (SOURCES.md, D55, line 90).
It has no test of the length of the coinbase branch, and `AuxPow.check_pad` states that for `AuxPow.check`.

No public document states this rule for Dogecoin.
The sentence above is the statement of the rule, and the definition `branchTest` is the object of every claim (design record 0018, section 2.2).
The baseline is the specification of Dogecoin Core at the pin in SOURCES.md, and Core at the pin has no code of the rule.
DogeLib is a specification library. This module does not argue for or against the activation of the rule.

## Coverage of this module

The module has the rule, the revision on the block path and on the index path, and `checkBounded`.
The theorems of design record 0018, sections 9.2 to 9.4, are in `DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs`.
COVERAGE.md gives the evidence outside the theorems: the proposal executable, the mined blocks, the counts of branch lengths and the runs.

## The rule

`coinbaseBranchLength h` is the number of hashes of the coinbase branch of the header `h`, or `none` for a header without an AuxPoW.
`branchTest active h` rejects with `RevisionError.coinbaseBranchTooLong n` when `active` is true and the length is `some n` with `n > 30`.
It accepts every other header: a header without an AuxPoW, a branch of at most 30 hashes, and every header when `active` is false.
The test reads one length of the header. It reads no view, no coin and no transaction of the block.

## Two paths

Both paths take `branchTest`, and each maps its error into its own result type.

- **The block path.** `blockRevision` sets the test of extension E6 of the block layer, and every other part has its baseline value. `validateBlockWithActive` runs the test after the four checks before `ConnectBlock`, for both values of `fCheckPOW`. A block with the hash of the mainnet genesis block gets no test.
- **The index path.** `revisedStep` and `revisedSequence` are `acceptBlockHeaderWith` and `processNewBlockHeadersWith` with the test. `active` for a header is `Activation.isActive` of the network of the context at the height of the predecessor plus 1. The test runs after steps 1 to 6 of the step pass, and before the entry is added. The genesis hash of the network and a hash that the index holds get no test.

## The place of the test

On both paths the test comes after the baseline header checks, and so after `AuxPow.check` on each path where that check runs (design record 0018, section 6.3, place A).
So a header with a long coinbase branch is folded before the rule rejects it.
A header that a baseline check rejects keeps its baseline error.
The rule bounds the two folds only for a header that the baseline check and the test both accept (`branchTest_folds_le`).

`checkBounded` states the other place, place B: `AuxPow.check` with the test of the branch between test 3 and the two folds.
`checkBounded_eq_ok_iff` shows that it accepts what place A accepts.
No definition of the two paths calls it.

Core at the pin has no code of the rule, so the place of the test and its error are choices of design record 0018 (sections 6.2, 6.3 and 6.5).
A Dogecoin implementation of the rule can make other choices. It then accepts the same headers and can report another error.

## The flag `fCheckPOW`

`validateBlock` runs `checkBlockHeader` only with `fCheckPOW` true.
With `fCheckPOW` false, the baseline runs no test of the AuxPoW, and it accepts a block whose header has any AuxPoW.
The test of the revision runs for both values of the flag.
So the revision restricts the baseline for each value of the flag, and the two baselines differ.
A block that the baseline accepts with `fCheckPOW` false, and that the revision rejects, does not show that the rule rejects a header that a node at the pin accepts (design record 0018, section 6.6).

## Results

The revision adds one rejection to those of the baseline, and no result outside the model.
On the block path the rejections are sums, with the baseline values under `Sum.inl`:

| Type | Value |
| --- | --- |
| `ConnectRejection` | `ConnectBlockError ⊕ RevisionError` |
| `ValidateRejection` | `ValidateError ⊕ RevisionError` |

The unsupported reasons are those of the baseline, `ConnectBlockError` and `ValidateError`.
On the index path the rejections are `HeaderRejection ⊕ RevisionError`, and the type of unsupported reasons of the test is `Empty`.
The rejection has no reject reason, DoS score or reject code of Core, because Core at the pin has no code of the rule.

## Labels

The theorems of `DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs` are rule-level, block-level or index-level.
A rule-level theorem is about `AuxPow.check`, `checkBounded` or the test, for one AuxPoW or one header.
A block-level theorem is about `validateBlock` for one block on a supplied coin set and view.
An index-level theorem is about one call of `revisedStep` or of `revisedSequence` on a supplied index.
None is a claim about the network, and none says anything about fork choice, convergence or liveness.
-/

@[expose] public section

namespace DogeLib.Proposals.AuxPowCoinbaseBranchBound

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Work DogeLib.Proposals.Framework

/-- The bound of the rule: 30 hashes, the constant of Core for the chain branch (SOURCES.md, D55, line 90). -/
def maxCoinbaseBranchLength : Nat := 30

/-- The number of hashes of the coinbase branch of the AuxPoW of a header, or `none` for a header without an AuxPoW. -/
def coinbaseBranchLength (h : BlockHeader) : Option Nat :=
  h.auxpow.map fun a => a.merkleBranch.val.length

/-- The rejection that the revision adds to those of the baseline. -/
inductive RevisionError where
  /-- The header has an AuxPoW, and its coinbase branch has `length` hashes, more than 30. Core at the pin has no reject reason for this rule. -/
  | coinbaseBranchTooLong (length : Nat)
  deriving DecidableEq, Repr

/--
The test of the revision on one full header.
With `active` true, a header whose AuxPoW has a coinbase branch of `n` hashes with `n > 30` is rejected with `RevisionError.coinbaseBranchTooLong n`.
Every other header is accepted: one without an AuxPoW, and one with a branch of at most 30 hashes.
With `active` false every header is accepted.
-/
def branchTest (active : Bool) (h : BlockHeader) : Except RevisionError Unit :=
  match coinbaseBranchLength h with
  | some n => if active && n > maxCoinbaseBranchLength then .error (.coinbaseBranchTooLong n) else .ok ()
  | none => .ok ()

/-! ## Place B: the test inside the check -/

/-- The errors of `checkBounded`: an error of `AuxPow.check`, or the error of the rule. -/
inductive BoundedCheckError where
  /-- A test of `AuxPow.check` fails, with its error. -/
  | check (error : AuxPowCheckError)
  /-- The coinbase branch has `length` hashes, more than 30. -/
  | coinbaseBranchTooLong (length : Nat)
  deriving DecidableEq, Repr

/--
`AuxPow.check` with one more argument `active` and one more test (design record 0018, section 6.3, place B).
The tests are those of `AuxPow.check`, in its order.
After test 3, the bound on the chain branch, and before the two folds, the added test runs.
With `active` true it rejects a coinbase branch of more than 30 hashes, with `BoundedCheckError.coinbaseBranchTooLong`.
An error of a test of `AuxPow.check` is under `BoundedCheckError.check`.

The revision does not call this definition: its two paths run `branchTest` after the baseline checks.
`checkBounded_eq_ok_iff` shows that the two places accept the same payloads.
An implementation that knows the height before the check can use this definition.
-/
def checkBounded (active : Bool) (a : AuxPow) (hashAuxBlock : Hash256) (chainId : Int32) (strictChainId : Bool) :
    Except BoundedCheckError Unit :=
  if a.index ≠ 0 then .error (.check .notCoinbase)
  else if strictChainId && a.parentBlock.chainId == chainId then .error (.check .parentHasChainId)
  else if a.chainMerkleBranch.val.length > 30 then .error (.check .chainBranchTooLong)
  else if active && a.merkleBranch.val.length > maxCoinbaseBranchLength then
    .error (.coinbaseBranchTooLong a.merkleBranch.val.length)
  else
    let rootHash := checkMerkleBranch hashAuxBlock a.chainMerkleBranch.val a.signedChainIndex
    if checkMerkleBranch a.tx.tx.txid a.merkleBranch.val a.signedIndex ≠ a.parentBlock.hashMerkleRoot then
      .error (.check .merkleRootIncorrect)
    else
      match a.tx.tx.inputs.val with
      | [] => .error (.check .noInputs)
      | input :: _ =>
        match searchChainRoot input.scriptSig.bytes.val rootHash.displayBytes with
        | .error e => .error (.check e)
        | .ok (size, nonce) =>
          let h := a.chainMerkleBranch.val.length
          if size ≠ (1 : UInt32) <<< h.toUInt32 then .error (.check .sizeMismatch)
          else if a.chainIndex ≠ getExpectedIndex nonce chainId h then .error (.check .wrongIndex)
          else .ok ()

/-! ## The block path -/

/-- The rejections of `connectBlockWith` and of the tests of the block layer under the revision: those of `ConnectBlock`, or a coinbase branch that is too long. -/
abbrev ConnectRejection : Type := ConnectBlockError ⊕ RevisionError

/-- The results outside the model under the revision: those of `ConnectBlock`. The revision adds none. -/
abbrev ConnectReason : Type := ConnectBlockError

/-- The rejections of `validateBlockWithActive` under the revision. -/
abbrev ValidateRejection : Type := ValidateError ⊕ RevisionError

/-- The results outside the model of `validateBlockWithActive` under the revision: those of `validateBlock`. -/
abbrev ValidateReason : Type := ValidateError

/-- The embedding of the results of `ConnectBlock` into the outcome types of the revision: each baseline rejection under `Sum.inl`. -/
def connectEmbedding : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason :=
  ⟨.inl, id, fun tx input mandatory e => .inl (.script tx input mandatory e), .scriptUnsupported⟩

/-- The embedding of the results of `validateBlock` into the outcome types of the revision. A rejection of the revision keeps its side of the sum, and a baseline value goes under `ValidateError.connect`. -/
def validateEmbedding : ValidateEmbedding ConnectRejection ConnectReason ValidateRejection ValidateReason :=
  ⟨.inl, id, Sum.map .connect id, .connect⟩

/--
The test of the revision as the test of extension E6 of the block layer: `branchTest`, with its error under `Sum.inr`.
The test does not read the height.
-/
def headerTest (active : Bool) (_height : Nat) : HeaderTest ConnectRejection ConnectReason :=
  fun h => .ofExcept .inr (branchTest active h)

/--
The revision at the block level, with the verifier `verify`.
Its test of the full header is `headerTest`.
Its spend check is that of the baseline, and every other part has its baseline value.
-/
def blockRevision (verify : SignatureVerifier) :
    BlockRevision ScriptError Unsupported ConnectRejection ConnectReason where
  spend := fun _ => baselineSpendCheck id id verify
  headerTest := headerTest

/--
The context of one block-level check: the verifier, the two flags of `CheckBlock`, the view and the times, the coin set after the predecessor and the block.
-/
structure BlockArgs where
  /-- The elliptic-curve check. -/
  verify : SignatureVerifier
  /-- `fCheckPOW` of `CheckBlock`. -/
  fCheckPOW : Bool
  /-- `fCheckMerkleRoot` of `CheckBlock`. -/
  fCheckMerkleRoot : Bool
  /-- The view, the times and the version-bits states. -/
  ctx : ValidateContext
  /-- The coin set after the predecessor. -/
  coins : CoinSet
  /-- The block. -/
  block : Block

/-- The baseline: `validateBlock` on the arguments. -/
def baselineValidate (a : BlockArgs) : Except ValidateError ConnectResult :=
  validateBlock a.verify a.fCheckPOW a.fCheckMerkleRoot a.ctx a.coins a.block

/--
The revision: `validateBlockWithActive` with `blockRevision`, for the value `active`.
A rejection is a `ValidateError` of the baseline or a `RevisionError`. A result outside the model is a `ValidateError`.
-/
def revisedValidate (active : Bool) (a : BlockArgs) : BlockOutcome ValidateRejection ValidateReason ConnectResult :=
  validateBlockWithActive validateEmbedding connectEmbedding (blockRevision a.verify) active
    a.fCheckPOW a.fCheckMerkleRoot a.ctx a.coins a.block

/-- The embedded result of a baseline `validateBlock` call in the outcome types of the revision. -/
def embedBaseline (r : Except ValidateError ConnectResult) : BlockOutcome ValidateRejection ValidateReason ConnectResult :=
  validateEmbedding.ofBaseline connectEmbedding id id r

/-- The verdict of a `validateBlock` result: a rejection when the error has a reject reason of Core, and unsupported otherwise. -/
def baselineVerdict : Except ValidateError ConnectResult → Verdict :=
  verdictOfBlockResult fun e => e.rejectReason.isSome

/-! ## The index path -/

/--
The test of the revision on the header index, for an activation on a network.
At the height `height`, the test is `branchTest` with `active` from `Activation.isActive` of the network at that height.
The test has no unsupported result, so the type of its reasons is `Empty`.
-/
def indexTest (activation : Activation) (network : WorkNetwork) (height : Nat) : HeaderTest RevisionError Empty :=
  fun h => .ofExcept id (branchTest (activation.isActive network height) h)

/--
One step of header acceptance under the revision: `acceptBlockHeaderWith` with `indexTest` for the network of the context.
The test runs at the height of the predecessor plus 1, after steps 1 to 6 pass.
-/
def revisedStep (activation : Activation) (ctx : HeaderContext) (index : HeaderIndex) (header : BlockHeader) :
    HeaderIndex × HeaderStepOutcome RevisionError Empty Hash256 :=
  acceptBlockHeaderWith (indexTest activation ctx.network) ctx index header

/-- A sequence of headers under the revision: `processNewBlockHeadersWith` with `indexTest` for the network of the context. -/
def revisedSequence (activation : Activation) (ctx : HeaderContext) (index : HeaderIndex)
    (headers : List BlockHeader) : HeaderIndex × HeaderSequenceOutcome RevisionError Empty :=
  processNewBlockHeadersWith (indexTest activation ctx.network) ctx index headers

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
