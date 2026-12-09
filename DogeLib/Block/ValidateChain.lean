module

public import DogeLib.Block.Validate

/-!
# A chain of blocks

`validateChain` runs `validateBlock` on a list of blocks in order, and derives the context of each block from a block index.
Part 1 of this work, `validateBlock`, takes the chain view, the height and the version-bits states as supplied values.
Here they come from the index of design record 0008, which the header of each accepted block extends.

## One step

`validateChainStep` checks one block on a `ChainState`: the index, the coin set after the last block, and the hash of that block.

1. **The link.** With a tip, `hashPrevBlock` of the block is the tip. Without a tip, the block has the hash of the mainnet genesis block. Otherwise the step returns `notLinked`.
2. **The header side.** `acceptBlockHeader` of `DogeLib.Block.HeaderSequence` runs Core's `AcceptBlockHeader` on the index (D33, lines 3205 to 3267), as `AcceptBlock` calls it first (line 3299).
3. **The context.** `chainContext` derives the `ValidateContext` from the index before the step. Core also runs its contextual check before `AddToBlockIndex`.
4. **The block side.** `validateBlock` runs the five checks of `DogeLib.Block.Validate` with that context, on the coin set of the state.

On acceptance, the new state has the index of step 2 and the coin set of step 4.
Its tip is the hash of the block.

A chain from the genesis block starts at `ChainState.empty`.
A chain above an *anchor* starts at a supplied state: an index, a coin set, and the hash of the anchor as the tip.
No definition tests that a supplied state is a state of any chain.

## The context

For a block whose `hashPrevBlock` has the entry `prev` in the index:

- The view is `ancestorView` of `prev`, the view of `contextualCheckInIndex`.
- The last checkpoint is `lastCheckpointInIndex`.
- The CSV and SegWit states come from `versionBitsStateInIndex`: the full walk `versionBitsStateFull` over the entries from height 0 to the aligned boundary.
- The median time past is `medianTimePast` of the view. Where it has no value, the context holds 0, and `contextualCheckBlockHeader` returns the adapter error first.
- The BIP34 ancestor is `ancestorHashAt` at `bip34Height`.

Without that entry, the view is empty, as for the genesis block.

## Properties of the model

Each of these is a difference from a node, or a limit of the definition.

- **The index must reach the genesis block for the version-bits walk.** Core's `GetStateFor` walks back only to the latest period boundary whose median time is below the start time (D102, lines 36 to 51). `versionBitsStateInIndex` walks to height 0. When the chain of the predecessor in the index ends at an anchor, `chainContext` returns `versionBitsBelowAnchor`, which is not a verdict. So a chain above an anchor needs an index with the headers down to the genesis block. The coin set can still start at the anchor.
- **The BIP34 ancestor needs its entry.** For a predecessor at `bip34Height` or above whose ancestor at that height is below an anchor, `chainContext` returns `bip34AncestorBelowAnchor`.
- **The header checks run more often than in Core.** `acceptBlockHeader` skips its checks for a hash that the index already has, so the step also runs `validateBlock`. Take a block with a new hash other than the genesis hash. With `fCheckPOW` true, `checkBlockHeader` runs three times: in `acceptBlockHeader`, at the start of `validateBlock`, and inside `checkBlock`. With `fCheckPOW` false it runs once, in `acceptBlockHeader`. `contextualCheckBlockHeader` runs twice, on the same view: in `acceptBlockHeader` and in `validateBlock`. Each run gives the same result. Core runs `CheckBlockHeader` twice for a new header, in `AcceptBlockHeader` and through `CheckBlock` (D33, lines 3224, 3329 and 2946 to 2949). It runs `ContextualCheckBlockHeader` once (line 3238).
- **`fCheckPOW` does not reach the header side.** `acceptBlockHeader` has no such flag, as `AcceptBlockHeader` has none. A block with a new hash other than the genesis hash needs a valid proof of work for every value of `fCheckPOW`.
- **`scriptsValid` is not modelled.** Core raises the entry of a connected block to `BLOCK_VALID_SCRIPTS` (D114, line 2026). The step leaves the flag of `addToBlockIndex`, which is false. So step 6 of `acceptBlockHeader` walks the failed list for each next header. On an index with an empty failed list, the result is the same.
- **A failed step returns its error alone.** Core marks the entry of a block that fails `CheckBlock` or `ContextualCheckBlock` with `BLOCK_FAILED_VALID` (D33, lines 3329 to 3334), and step 6 of `AcceptBlockHeader` marks entries too. `validateChain` returns the position and the error, and no state.
- **No chain is chosen.** `validateChain` has no fork choice, no reorganization and no undo data. It does not model `ProcessNewBlock` or `ActivateBestChain`. In Core, `ConnectBlock` runs when a block joins the active chain, not in `AcceptBlock`.

## The parametrized form

`validateChainStepWith` takes the genesis hash and the block check as parameters, and `validateChainStep` is its instance at the hash of mainnet and at `validateBlock`.
A proof uses `validateChainStep_ok_iff` of `DogeLib.Block.Proofs.ValidateChain`, or the parametrized form.
A proof that unfolds the step down to a test of a concrete hash fails in the kernel after minutes, as for `validateBlock`.

## Source

The definitions compose `acceptBlockHeader` and `validateBlock`, which adapt Core's statements. They add no rule.
The sources are MIT-licensed, with their licence in `LICENSES/dogecoin-core-MIT.txt`.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction
open DogeLib.Script
open DogeLib.Work

/--
The state between two blocks of a chain: the block index, the coin set after the last block, and the hash of that block.
The caller supplies the first state, and nothing tests that its three fields belong to one chain.
-/
structure ChainState where
  /-- The block index, with the entry of every block so far and of the supplied ancestors. -/
  index : HeaderIndex
  /-- The coin set after the last block. -/
  coins : CoinSet
  /-- The hash of the last block, which the next block must name as its predecessor. `none` before the genesis block. -/
  tip : Option Hash256

/-- The state before the genesis block: an empty index, the empty coin set and no tip. -/
def ChainState.empty : ChainState := ⟨⟨[], []⟩, .empty, none⟩

/-- The version and time of `entry` and of its ancestors in the index, newest first, with at most `fuel` entries. -/
def versionWalk (index : HeaderIndex) : Nat → IndexEntry → List VbEntry
  | 0, _ => []
  | fuel + 1, entry =>
    ⟨entry.header.nVersion, entry.header.nTime⟩ ::
      match entry.prev.bind index.lookup with
      | some parent => versionWalk index fuel parent
      | none => []

/--
The state of a deployment for the block after `prev`: `versionBitsStateFull` over the entries from height 0 to the aligned boundary.
The aligned boundary is the last entry whose height plus one is a multiple of `minerConfirmationWindow`, as `GetStateFor` selects it (D102, lines 32 to 34).

The result is `none` when the walk from `prev` has fewer than `prev.height + 1` entries.
In a well-formed index that is the case of an anchor below `prev`.
Core walks back only to the latest boundary whose median time is below the start time (D102, lines 36 to 51), so Core needs fewer entries.
-/
def versionBitsStateInIndex (dep : Deployment) (index : HeaderIndex) (prev : IndexEntry) : Option ThresholdState :=
  let walk := versionWalk index (prev.height + 1) prev
  if walk.length = prev.height + 1 then
    some (versionBitsStateFull dep ruleChangeActivationThreshold
      (walk.reverse.take ((prev.height + 1) / minerConfirmationWindow * minerConfirmationWindow)))
  else none

/-- What the index lacks for the context of a block: an ancestor below an anchor. Both constructors are adapter errors, not verdicts of Core. -/
inductive ChainContextError where
  /-- The chain of the predecessor does not reach height 0, so the version-bits walk has no value. -/
  | versionBitsBelowAnchor
  /-- The predecessor is at `BIP34Height` or above, and the index lacks its ancestor at that height. -/
  | bip34AncestorBelowAnchor
  deriving DecidableEq, Repr

/--
The context of `validateBlock` for a block with the pure header `header`, from the index before the block.
The module documentation lists the fields.

Without an entry under `hashPrevBlock`, the context has the empty view, no BIP34 ancestor and both states inactive.
That is the context of the genesis block. For any other block, `contextualCheckBlockHeader` then returns `emptyView`.

With that entry, the result is an error when the version-bits walk or the BIP34 ancestor needs an entry below an anchor.
-/
def chainContext (adjustedTime : Int64) (checkpointsEnabled : Bool) (index : HeaderIndex)
    (header : PureBlockHeader) : Except ChainContextError ValidateContext :=
  let lastCheckpoint := lastCheckpointInIndex .mainnet checkpointsEnabled index
  match index.lookup header.hashPrevBlock with
  | none => .ok ⟨[], adjustedTime, lastCheckpoint, false, false, 0, none⟩
  | some prev =>
    match versionBitsStateInIndex csvDeployment index prev,
        versionBitsStateInIndex segwitDeployment index prev with
    | some csv, some segwit =>
      let ancestor := ancestorHashAt index (prev.height + 1) header.hashPrevBlock prev bip34Height
      if bip34Height ≤ prev.height ∧ ancestor = none then .error .bip34AncestorBelowAnchor
      else
        let view := ancestorView .mainnet index prev
        .ok ⟨view, adjustedTime, lastCheckpoint, csv == .active, segwit == .active,
          (match medianTimePast view with | .ok m => m | .error _ => 0), ancestor⟩
    | _, _ => .error .versionBitsBelowAnchor

/-- The failure of one block of a chain: the first of the four steps that fails. -/
inductive ChainStepError where
  /-- The block does not name the last block as its predecessor, or it is not the genesis block at the start. -/
  | notLinked
  /-- `acceptBlockHeader` fails: a rejection of `AcceptBlockHeader`, or an adapter error. -/
  | header (e : HeaderStepError)
  /-- The index lacks an ancestor that the context needs. -/
  | context (e : ChainContextError)
  /-- `validateBlock` fails, with the failure of the first of its five checks. -/
  | block (e : ValidateError)
  deriving DecidableEq, Repr

/--
One block of a chain, with the genesis hash `g` and the block check `validate` as parameters.
`validateChainStep` is this function at the hash of mainnet and at `validateBlock`.
A proof about the step uses this form, in which no test has a concrete hash.
-/
def validateChainStepWith (g : Option Hash256)
    (validate : ValidateContext → CoinSet → Block → Except ValidateError ConnectResult)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (st : ChainState) (b : Block) :
    Except ChainStepError ChainState :=
  let linked := match st.tip with
    | none => some b.header.pure.getHash == g
    | some tip => b.header.pure.hashPrevBlock == tip
  if linked then
    match acceptBlockHeader ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header with
    | (_, .error e) => .error (.header e)
    | (index, .ok hash) =>
      match chainContext adjustedTime checkpointsEnabled st.index b.header.pure with
      | .error e => .error (.context e)
      | .ok ctx =>
        match validate ctx st.coins b with
        | .error e => .error (.block e)
        | .ok r => .ok ⟨index, r.coins, some hash⟩
  else .error .notLinked

/--
One block of a chain: the link, `acceptBlockHeader`, `chainContext` and `validateBlock`, in this order, with the failure of the first step that fails.
The module documentation gives the steps and the properties of the model.

`verify` is the elliptic-curve check of `verifyLegacySpend`. `fCheckPOW` and `fCheckMerkleRoot` are the flags of `validateBlock`, and they do not reach `acceptBlockHeader`.
`adjustedTime` and `checkpointsEnabled` are the two inputs of a `HeaderContext`, with one adjusted time for the whole chain (design record 0008, decision 6).

`validateChainStep_ok_iff` (in `DogeLib.Block.Proofs.ValidateChain`) states an accepted step.
-/
def validateChainStep (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool) (adjustedTime : Int64)
    (checkpointsEnabled : Bool) (st : ChainState) (b : Block) : Except ChainStepError ChainState :=
  validateChainStepWith (genesisHash? .mainnet) (validateBlock verify fCheckPOW fCheckMerkleRoot)
    adjustedTime checkpointsEnabled st b

/--
The blocks of a chain in order, from the state `st`.
The result is the state after the last block, or the position and the failure of the first block that fails.
`position` is the position of the first block of the list, so a call starts with 0.
A failure returns no state.
-/
def validateChain (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool) (adjustedTime : Int64)
    (checkpointsEnabled : Bool) : Nat → ChainState → List Block → Except (Nat × ChainStepError) ChainState
  | _, st, [] => .ok st
  | position, st, b :: rest =>
    match validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b with
    | .error e => .error (position, e)
    | .ok st' => validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled (position + 1) st' rest

end DogeLib.Block
