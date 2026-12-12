module

public import DogeLib.Proposals.Framework.Block
public import DogeLib.Proposals.Framework.Compatibility

/-!
# `Proposals.No64ByteTransactions`

A proposed revision of the Dogecoin block rules: no transaction of a block has a base serialization of exactly 64 bytes.
Design record 0017 sets the contract.

BIP 54 states the rule for Bitcoin (SOURCES.md, P5): "Transactions whose witness-stripped serialized size is exactly 64 bytes are invalid."
The input of an inner node of the Merkle tree of a block has 64 bytes.
So a transaction of 64 bytes has the form of the input of an inner node (design record 0015, section 5.4).

The baseline is the specification of Dogecoin Core at the pin in SOURCES.md.
Core at the pin has no code of the rule: `CheckTransaction` tests the size only against an upper bound (SOURCES.md, D106, lines 535 and 536).
DogeLib is a specification library. This module does not argue for or against the activation of the rule.

## Coverage of this module

The revision has the rule and nothing else.
`blockRevision` sets the test of extension E5 of the block layer, and every other part has its baseline value.
The module has the rule-level definitions, the revision, and the two sides of the block-level statements: `baselineValidate` and `revisedValidate` on a `BlockArgs`.
`RunsSizeTest` says that the rule runs on a block: the block has at least one transaction, so the test reads at least one size.
The theorems of design record 0017, sections 9.3 and 9.4, are in `DogeLib.Proposals.No64ByteTransactions.Proofs`.

## The rule

`size64 tx` says that `Codec.encode tx` has 64 bytes.
`Codec.encode` of a `Transaction` is the base serialization, the serialization without witness data.
With `active` true, `blockTxTest` rejects a transaction with `size64` true, and gives `RevisionError.size64` with the index of the transaction.
It accepts every other transaction, and with `active` false it accepts every transaction.

`validateBlockWithActive` runs the test on each transaction of the block, the coinbase included, after the four checks before `ConnectBlock` (extension E5).
The test reads no view, no coin and no header field, so the revision has no notion of an applicable block.
A block with the hash of the mainnet genesis block gets the test too.

## Results

The revision adds one rejection to those of the baseline, and no result outside the model.
The rejections are sums, with the baseline values under `Sum.inl`:

| Type | Value |
| --- | --- |
| `ConnectRejection` | `ConnectBlockError ⊕ RevisionError` |
| `ValidateRejection` | `ValidateError ⊕ RevisionError` |

The unsupported reasons are those of the baseline, `ConnectBlockError` and `ValidateError`.
The rejection has no reject reason, DoS score or reject code of Core, because Core at the pin has no code of the rule.

## Differences from BIP 54 and from its reference implementation

The definition follows the sentence of BIP 54 (design record 0017, section 2.3):

- BIP 54 writes "witness-stripped serialized size". The test reads the length of `Codec.encode`, the base serialization.
- BIP 54 states its rules for all blocks after activation and names no mechanism. The revision has an activation height, through `Activation`.
- The reference implementation that BIP 54 names tests the size and the finality of one transaction before the next transaction. The revision tests every size after the whole body check. The two orders accept the same blocks. They can report another reason for a block that fails both tests.
- BIP 54 has other rules. The revision has none of them.

## Labels

The theorems of `DogeLib.Proposals.No64ByteTransactions.Proofs` are rule-level or block-level.
A block-level theorem is about `validateBlock` for one block on a supplied coin set and view.
It is not a claim about the network, and it says nothing about fork choice, convergence or liveness.
-/

@[expose] public section

namespace DogeLib.Proposals.No64ByteTransactions

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Serialization DogeLib.Proposals.Framework

/-- Whether the base serialization of the transaction has exactly 64 bytes, the length of the input of an inner node of the Merkle tree. -/
def size64 (tx : Transaction) : Bool := (Codec.encode tx).length == 64

/-- The rejection that the revision adds to those of the baseline. -/
inductive RevisionError where
  /-- The base serialization of the transaction at `index` has 64 bytes. Core at the pin has no reject reason for this rule. -/
  | size64 (index : Nat)
  deriving DecidableEq, Repr

/-- The rejections of `connectBlockWith` and of the test of extension E5 under the revision: those of `ConnectBlock`, or a transaction of 64 bytes. -/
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
The test of the revision on one transaction of a block (extension E5).
With `active` true, a transaction whose base serialization has 64 bytes is rejected with `RevisionError.size64` and its index.
Every other transaction is accepted, and with `active` false every transaction is accepted.
The test does not read the height.
-/
def blockTxTest (active : Bool) (_height : Nat) : BlockTxTest ConnectRejection ConnectReason :=
  fun index tx => if active && size64 tx then .rejected (.inr (.size64 index)) else .ok ()

/--
The revision at the block level, with the verifier `verify`.
Its test of each transaction of a block is `blockTxTest`.
Its spend check is that of the baseline, and every other part has its baseline value.
-/
def blockRevision (verify : SignatureVerifier) :
    BlockRevision ScriptError Unsupported ConnectRejection ConnectReason where
  spend := fun _ => baselineSpendCheck id id verify
  blockTxTest := blockTxTest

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

/--
The rule runs on the block: the block has at least one transaction.
The test of the revision compares the size of each transaction of a block with 64, so it reads at least one size on such a block.
-/
def RunsSizeTest (a : BlockArgs) : Prop := a.block.transactions ≠ []

end DogeLib.Proposals.No64ByteTransactions
