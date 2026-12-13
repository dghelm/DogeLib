module

public import DogeLib.Block.Validate

/-!
# A chain of blocks

`validateChain` runs `validateBlock` on a list of blocks in order, and derives the context of each block from a block index.
Part 1 of this work, `validateBlock`, takes the chain view, the height and the version-bits states as supplied values.
Here they come from the index of design record 0008, which the header of each accepted block extends.

## One step

`validateChainStep` checks one block on a `ChainState`: the index, the coin set after the last block, the hash of that block, and the supplied version-bits states.

1. **The link.** With a tip, `hashPrevBlock` of the block is the tip. Without a tip, the block has the hash of the mainnet genesis block. Otherwise the step returns `notLinked`.
2. **The header side.** `acceptBlockHeader` of `DogeLib.Block.HeaderSequence` runs Core's `AcceptBlockHeader` on the index (D33, lines 3205 to 3267), as `AcceptBlock` calls it first (line 3299).
3. **The context.** `chainContext` derives the `ValidateContext` from the index before the step. Core also runs its contextual check before `AddToBlockIndex`.
4. **The block side.** `validateBlock` runs the five checks of `DogeLib.Block.Validate` with that context, on the coin set of the state.

On acceptance, the new state has the index of step 2 and the coin set of step 4.
Its tip is the hash of the block, and its supplied version-bits states are those of the state before.

A chain from the genesis block starts at `ChainState.empty`.
A chain above an *anchor* starts at a supplied state: an index, a coin set, the hash of the anchor as the tip, and the version-bits states that the walk needs.
No definition tests that a supplied state is a state of any chain.

## The context

For a block whose `hashPrevBlock` has the entry `prev` in the index:

- The view is `ancestorView` of `prev`, the view of `contextualCheckInIndex`.
- The last checkpoint is `lastCheckpointInIndex`.
- The CSV and SegWit states come from `versionBitsStateBounded`: Core's `GetStateFor` on the index, with the supplied states of the chain state in the place of Core's cache.
- The median time past is `medianTimePast` of the view. Where it has no value, the context holds 0, and `contextualCheckBlockHeader` returns the adapter error first.
- The BIP34 ancestor is `ancestorHashAt` at `bip34Height`.

Without that entry, the view is empty, as for the genesis block.

## Properties of the model

Each of these is a difference from a node, or a limit of the definition.

- **The version-bits walk above an anchor.** `versionBitsStateBounded` walks back as Core's `GetStateFor` does (D102, lines 36 to 51): to a boundary with a supplied state, to a boundary whose median time is below the start time, or below the first period. When the walk reads an entry that the index lacks, `chainContext` returns `versionBitsBelowAnchor`, which is not a verdict. A chain above an anchor then needs a supplied state at a boundary that the index has, with every entry above it. `versionBitsStateBounded_isSome_of_cached` states that this is enough. The walk does not check a supplied state. `versionBitsStateBounded_extends` states what a correct one gives.
- **The walk keeps no result.** Core's `GetStateFor` writes each state that it computes into its cache. The walk here reads the supplied states and writes none, so each block past the CSV start time walks back to the base again.
- **The BIP34 ancestor needs its entry.** For a predecessor at `bip34Height` or above whose ancestor at that height is below an anchor, `chainContext` returns `bip34AncestorBelowAnchor`.
- **The header checks run more often than in Core.** `acceptBlockHeader` skips its checks for a hash that the index already has, so the step also runs `validateBlock`. Take a block with a new hash other than the genesis hash. With `fCheckPOW` true, `checkBlockHeader` runs three times: in `acceptBlockHeader`, at the start of `validateBlock`, and inside `checkBlock`. With `fCheckPOW` false it runs once, in `acceptBlockHeader`. `contextualCheckBlockHeader` runs twice, on the same view: in `acceptBlockHeader` and in `validateBlock`. Each run gives the same result. Core runs `CheckBlockHeader` twice for a new header, in `AcceptBlockHeader` and through `CheckBlock` (D33, lines 3224, 3329 and 2946 to 2949). It runs `ContextualCheckBlockHeader` once (line 3238).
- **`fCheckPOW` does not reach the header side.** `acceptBlockHeader` has no such flag, as `AcceptBlockHeader` has none. A block with a new hash other than the genesis hash needs a valid proof of work for every value of `fCheckPOW`.
- **`scriptsValid` is not modelled.** Core raises the entry of a connected block to `BLOCK_VALID_SCRIPTS` (D114, line 2026). The step leaves the flag of `addToBlockIndex`, which is false. So step 6 of `acceptBlockHeader` walks the failed list for each next header. On an index with an empty failed list, the result is the same.
- **A failed step returns its error alone.** Core marks the entry of a block that fails `CheckBlock` or `ContextualCheckBlock` with `BLOCK_FAILED_VALID` (D33, lines 3329 to 3334), and step 6 of `AcceptBlockHeader` marks entries too. `validateChain` returns the position and the error, and no state.
- **No chain is chosen.** `validateChain` has no fork choice, no reorganization and no undo data. It does not model `ProcessNewBlock` or `ActivateBestChain`. In Core, `ConnectBlock` runs when a block joins the active chain, not in `AcceptBlock`.

## The bounded walk

`versionBitsStateBounded` is Core's `GetStateFor` on the index (D102, lines 24 to 106).
It goes back from the aligned boundary one period at a time.
It stops at a boundary with a supplied state, at a boundary whose median time is below the start time, or below the first period.
The supplied states are a list of pairs of a boundary hash and a state, as Core's `ThresholdConditionCache` holds them.
A chain above an anchor can supply the state at a boundary that the index has, as it supplies the chain work of the anchor.
`chainContext` takes the bounded walk.
`versionBitsStateInIndex` is the full walk from height 0, which the theorems use as the reference.
`versionBitsStateBounded_eq_full` and `versionBitsStateBounded_extends` (in `DogeLib.Block.Proofs.VersionBitsBounded`) relate the two walks.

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
Supplied version-bits states for a chain above an anchor, by the hash of a period boundary: one list for CSV and one for SegWit.
They take the place of Core's `ThresholdConditionCache` (D102, line 38), which holds the states that `GetStateFor` computed.
The state under the hash of a boundary is the state for the block after it.
A chain from the genesis block needs none: `VersionBitsCache.empty`.
No definition tests a supplied state, as none tests the chain work of an anchor.
-/
structure VersionBitsCache where
  /-- The supplied states of the CSV deployment. -/
  csv : List (Hash256 × ThresholdState)
  /-- The supplied states of the SegWit deployment. -/
  segwit : List (Hash256 × ThresholdState)

/-- No supplied state. -/
def VersionBitsCache.empty : VersionBitsCache := ⟨[], []⟩

/--
The state between two blocks of a chain: the block index, the coin set after the last block, the hash of that block, and the supplied version-bits states.
The caller supplies the first state, and nothing tests that its fields belong to one chain.
-/
structure ChainState where
  /-- The block index, with the entry of every block so far and of the supplied ancestors. -/
  index : HeaderIndex
  /-- The coin set after the last block. -/
  coins : CoinSet
  /-- The hash of the last block, which the next block must name as its predecessor. `none` before the genesis block. -/
  tip : Option Hash256
  /-- The supplied version-bits states, which no step changes. Empty for a chain from the genesis block. -/
  versionBits : VersionBitsCache

/-- The state before the genesis block: an empty index, the empty coin set, no tip and no supplied version-bits state. -/
def ChainState.empty : ChainState := ⟨⟨[], []⟩, .empty, none, .empty⟩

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

/--
The median time past at the entry `b` for the version-bits walk: `medianTime` of `b` and its ten predecessors, oldest first.
`GetStateFor` reads `GetMedianTimePast` of a period boundary (D102, lines 44 and 65), and a boundary has a height of 10,079 or more, so Core reads eleven blocks there too.
The result is `none` when the index has fewer than eleven of these entries.
-/
def versionBitsMedianInIndex (index : HeaderIndex) (b : IndexEntry) : Option Int :=
  let walk := versionWalk index versionBitsMedianSpan b
  if walk.length = versionBitsMedianSpan then some (medianTime walk.reverse) else none

/--
The number of blocks that signal `dep` among `b` and the `period - 1` entries before it, as the loop of `GetStateFor` counts them (D102, lines 78 to 85).
The result is `none` when the index has fewer than `period` of these entries.
-/
def versionBitsCountInIndex (dep : Deployment) (period : Nat) (index : HeaderIndex) (b : IndexEntry) :
    Option Nat :=
  let walk := versionWalk index period b
  if walk.length = period then some (signalCount dep walk.reverse) else none

/--
The state of `dep` at the period boundary `b`, whose key is `hash`.
The function is the two loops of `GetStateFor` (D102, lines 36 to 103) as one recursion, with at most `fuel` boundaries.

`cache` holds supplied states by the hash of a boundary, as Core's `ThresholdConditionCache` does.
The function reads the cache first (line 38) and never writes it.
Without a cached state, a median time below the start time gives `DEFINED` (lines 44 to 47).
Otherwise the state comes from the state of the boundary one period before, by Core's switch (lines 63 to 101).
That boundary is the ancestor at `b.height - period`, and a boundary of the first period has the null boundary before it, whose state is `DEFINED` (lines 39 to 43).

The function counts the signals only from `STARTED` before the timeout, as Core does.
`thresholdStep` reads the count in no other case, so the last line passes 0.

The result is `none` when the fuel runs out, or when the index lacks an entry that Core would read.
Such an entry is one of the eleven of the median, the ancestor one period before, or an entry of the counted period.
No definition tests a cached state. `versionBitsStateBounded_extends` (in `DogeLib.Block.Proofs.VersionBitsBounded`) states what a correct one gives.
-/
def versionBitsStateAt (dep : Deployment) (threshold period : Nat) (index : HeaderIndex)
    (cache : List (Hash256 × ThresholdState)) : Nat → Hash256 → IndexEntry → Option ThresholdState
  | 0, _, _ => none
  | fuel + 1, hash, b =>
    match cache.lookup hash with
    | some s => some s
    | none =>
      match versionBitsMedianInIndex index b with
      | none => none
      | some mtp =>
        if mtp < dep.startTime then some .defined
        else
          let before : Option ThresholdState :=
            if b.height < period then some .defined
            else
              match ancestorHashAt index (b.height + 1) hash b (b.height - period) with
              | none => none
              | some h =>
                match index.lookup h with
                | none => none
                | some b' => versionBitsStateAt dep threshold period index cache fuel h b'
          match before with
          | none => none
          | some .started =>
            if dep.timeout ≤ mtp then some .failed
            else
              match versionBitsCountInIndex dep period index b with
              | none => none
              | some count => some (if threshold ≤ count then .lockedIn else .started)
          | some s => some (thresholdStep dep threshold s ⟨mtp, 0⟩)

/--
Core's `GetStateFor` (D102, lines 24 to 106) for the block after `prev`, whose key is `prevHash`, on mainnet.
It is the bounded form of `versionBitsStateInIndex`.
The walk goes back only to a cached boundary, to a boundary whose median time is below the start time, or to the null boundary of the first period.

A predecessor below height 10,079 has the null boundary as its aligned boundary, so the state is `DEFINED` (lines 32 to 34 and 39 to 43).
Otherwise the aligned boundary is the ancestor at `prev.height - (prev.height + 1) % 10080`, and the state is `versionBitsStateAt` of that entry.
`cache` holds supplied states by the hash of a boundary.
The state under the hash of a boundary is the state for the block after it, as Core's cache holds it.
That is the state of the period that starts after the boundary, not of the period that ends at it.

A chain from the genesis block needs no supplied state. A chain above an anchor needs the state of a boundary that the walk reaches before it leaves the index.

The result is `none` when the index lacks an entry that the walk reads.
`versionBitsStateBounded_eq_full` takes a well-formed index that has `prev` under `prevHash`, in which the chain of `prev` reaches height 0.
It proves that the result with the empty cache is then `versionBitsStateInIndex`.
The walk has no cache of its own results. From a boundary at or after the start time it visits every boundary back to the base, for each call.
-/
def versionBitsStateBounded (dep : Deployment) (index : HeaderIndex) (cache : List (Hash256 × ThresholdState))
    (prevHash : Hash256) (prev : IndexEntry) : Option ThresholdState :=
  if prev.height + 1 < minerConfirmationWindow then some .defined
  else
    match ancestorHashAt index (prev.height + 1) prevHash prev
        (prev.height - (prev.height + 1) % minerConfirmationWindow) with
    | none => none
    | some h =>
      match index.lookup h with
      | none => none
      | some b =>
        versionBitsStateAt dep ruleChangeActivationThreshold minerConfirmationWindow index cache
          (b.height / minerConfirmationWindow + 1) h b

/-- What the index lacks for the context of a block: an ancestor below an anchor. Both constructors are adapter errors, not verdicts of Core. -/
inductive ChainContextError where
  /-- The version-bits walk of CSV or of SegWit reads an entry that the index lacks, below an anchor, and no supplied state stops the walk first. -/
  | versionBitsBelowAnchor
  /-- The predecessor is at `BIP34Height` or above, and the index lacks its ancestor at that height. -/
  | bip34AncestorBelowAnchor
  deriving DecidableEq, Repr

/--
The context of `validateBlock` for a block with the pure header `header`, from the index before the block.
The module documentation lists the fields.

Without an entry under `hashPrevBlock`, the context has the empty view, no BIP34 ancestor and both states inactive.
That is the context of the genesis block. For any other block, `contextualCheckBlockHeader` then returns `emptyView`.

With that entry, the CSV and SegWit states are `versionBitsStateBounded` with the supplied states of `cache`.
The result is an error when that walk or the BIP34 ancestor needs an entry below an anchor.
-/
def chainContext (adjustedTime : Int64) (checkpointsEnabled : Bool) (index : HeaderIndex)
    (cache : VersionBitsCache) (header : PureBlockHeader) : Except ChainContextError ValidateContext :=
  let lastCheckpoint := lastCheckpointInIndex .mainnet checkpointsEnabled index
  match index.lookup header.hashPrevBlock with
  | none => .ok ⟨[], adjustedTime, lastCheckpoint, false, false, 0, none⟩
  | some prev =>
    match versionBitsStateBounded csvDeployment index cache.csv header.hashPrevBlock prev,
        versionBitsStateBounded segwitDeployment index cache.segwit header.hashPrevBlock prev with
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
      match chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure with
      | .error e => .error (.context e)
      | .ok ctx =>
        match validate ctx st.coins b with
        | .error e => .error (.block e)
        | .ok r => .ok ⟨index, r.coins, some hash, st.versionBits⟩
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
