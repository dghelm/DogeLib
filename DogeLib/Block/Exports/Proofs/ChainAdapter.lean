module

public import DogeLib.Block.Exports.Validate
public import DogeLib.Block.Proofs.ValidateChain
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# The adapter of `block.validate` and `validateChain`

Two definitions derive the context of a block in a chain.
`validateChain` (in `DogeLib.Block.ValidateChain`) derives it from a block index.
The adapter of `block.validate` (in `DogeLib.Block.Exports.Validate`) derives it from the chain view of a run.
This module relates the two for a run from the genesis block with `check_pow` true.

- `adapterRun_eq_validateChain` (Theorem P): `validateChain` accepts the blocks that the adapter accepted, from `ChainState.empty`, with the tip and the coin set of the adapter.
- `adapterRun_first_rejection`: `validateChain` accepts the blocks before the first block that the adapter does not accept, and returns an error at that block.
- `validateStep_accepted` and `validateStep_not_accepted` state one step, on a state and a run that `AdapterRel` relates.
- `blockValidateWith_run_eq_adapterRun`: the loop of `blockValidateWith` over `blocks_hex` is `adapterRun`. `validateStep_fileHeight`: the height of a record of `blocks_file` is only a check.

## What the theorems need

- `check_pow` is true. `acceptBlockHeader` checks the proof of work for both values of `fCheckPOW`, so with `check_pow` false the adapter can accept a block that `validateChain` rejects.
- The run starts from `emptyRun`: no supplied `chain`, coins or ancestor. `validateStart_emptyRun` shows that a request with an empty `chain`, no coins and no `version_bits_heights` starts there. `DogeLib.Block.Exports.Proofs.ChainAdapterAnchor` states the relation for a supplied start.
- No two accepted blocks have the same header hash, and an accepted block with the genesis hash has version 1. A rejected block can share its header hash with another block.
- The index side has checkpoints disabled, as the adapter passes no checkpoint.

## What the theorems do not say

- Nothing about a request on which a step returns a `Failure`: the adapter then gives no run. Examples are `short_boundary_window`, `outside_model`, `file_height`, `not_linked` and a decoder error.
- Nothing about the version-bits states that the adapter reports. Both sides give `validateBlock` an inactive CSV and SegWit state on these runs, which is all that the proofs use.
- Nothing about the records, the digests or the loop of `validateFileRun`, which is IO code. A known answer of `lake test` runs that loop against `adapterRun`.
- The error of `validateChain` at a rejected block need not be the error of the adapter: `acceptBlockHeader` can fail first.

## The proof

`validateStepWith` has the genesis hash of its link test as a parameter, and its stages are `stepLink`, `runStates` and `stepBlock`.
`validateStepWith_ok` splits an answered step into these stages, and `validateStep_parts` states what they did on a related run.
`AdapterRel.context` shows that `chainContext` gives a context on which `validateBlock` accepts with the same result as on the context of the adapter.
The two contexts differ in the length of the view and in the median time past. `ancestorView_congr_chain` covers the first, and `validateBlock` reads the second only with an active CSV state.
No proof unfolds `validateBlock` or evaluates the hash of the mainnet genesis block.
-/

@[expose] public section
namespace DogeLib.Block.Exports
open DogeLib.Exports
open DogeLib.Block
open DogeLib.Transaction
open DogeLib.Work

/-! ## The stages of a step -/

/-- What an accepted link test says: a block with the hash `g` on an empty view, or a block that names the tip on a view with a predecessor. -/
theorem stepLink_ok {g : Option Hash256} {run : ValidateRun} {index : Nat} {b : Block} {tip : Option Hash256}
    (h : stepLink g run index b = .ok tip) :
    (some b.header.pure.getHash = g ∧ run.view = [] ∧ tip = run.tip) ∨
      (some b.header.pure.getHash ≠ g ∧ run.view ≠ [] ∧ tip = some b.header.pure.hashPrevBlock ∧
        (run.tip = none ∨ run.tip = some b.header.pure.hashPrevBlock)) := by
  unfold stepLink at h
  by_cases hg : some b.header.pure.getHash = g
  · left
    simp only [hg, beq_self_eq_true, ↓reduceIte] at h
    cases hv : run.view with
    | nil => rw [hv] at h; simp at h; exact ⟨hg, rfl, h.symm⟩
    | cons x xs => rw [hv] at h; simp at h
  · right
    have hg' : (some b.header.pure.getHash == g) = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte] at h
    cases hv : run.view with
    | nil => rw [hv] at h; simp at h
    | cons x xs =>
      rw [hv] at h
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨hg, by simp, ?_⟩
      cases ht : run.tip with
      | none =>
        rw [ht] at h
        simp only at h
        split at h
        · cases h
        · cases h; exact ⟨rfl, Or.inl rfl⟩
      | some t =>
        rw [ht] at h
        simp only at h
        split at h
        · rename_i heq
          cases h
          have : t = b.header.pure.hashPrevBlock := eq_of_beq heq
          exact ⟨by rw [this], Or.inr (by rw [this])⟩
        · cases h

/-- The shortcut at a boundary never gives `ACTIVE`. -/
theorem versionBitsStateFromBoundary_ne_active {dep : Deployment} {m : Option Int} {s : ThresholdState}
    (h : versionBitsStateFromBoundary dep m = some s) : s ≠ .active := by
  cases m with
  | none => simp only [versionBitsStateFromBoundary, Option.some.injEq] at h; subst h; decide
  | some mtp =>
    simp only [versionBitsStateFromBoundary, versionBitsShortcut] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h

/-- On the empty view, `viewStates` gives height 0, both states `DEFINED` and the median time 0. -/
theorem viewStates_nil (gap : Nat → Int → Except Failure ThresholdState) :
    viewStates [] gap = .ok (0, .defined, .defined, 0) := by
  simp [viewStates, validateWorkView, pure, Except.pure]

/-- What `viewStates` returns on a view with a predecessor: the height after it, a SegWit state that is not `ACTIVE`, and a predecessor below height 2,147,483,646. -/
theorem viewStates_cons {prev : BlockIndex} {rest : List BlockIndex}
    {gap : Nat → Int → Except Failure ThresholdState} {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (h : viewStates (prev :: rest) gap = .ok (height, csv, seg, mtp)) :
    seg ≠ .active ∧ height = prev.nHeight + 1 ∧ prev.nHeight < 2147483646 := by
  unfold viewStates at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try (simp at h; done)
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, rfl, by omega⟩
    first
      | decide
      | exact versionBitsStateFromBoundary_ne_active (by assumption)

/--
What `runStates` returns.
The new run differs from the old one only in its cache.
On the empty view the height is 0. On a view with the predecessor `prev`, the height is `prev.nHeight + 1`, and `prev.nHeight` is below 2,147,483,646.
The SegWit state is not `ACTIVE`.
-/
theorem runStates_ok {run run' : ValidateRun} {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (h : runStates run = .ok ((height, csv, seg, mtp), run')) :
    (∃ cache, run' = { run with csvCache := cache }) ∧ seg ≠ .active ∧
      (run.view = [] → height = 0) ∧
      (∀ prev rest, run.view = prev :: rest → height = prev.nHeight + 1 ∧ prev.nHeight < 2147483646) := by
  unfold runStates at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨height', csv', seg', mtp'⟩ := v
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
    refine ⟨⟨_, rfl⟩, ?_, ?_, ?_⟩
    · cases hview : run.view with
      | nil => rw [hview, viewStates_nil] at hv; cases hv; decide
      | cons prev rest => rw [hview] at hv; exact (viewStates_cons hv).1
    · intro hview
      rw [hview, viewStates_nil] at hv
      cases hv; rfl
    · intro prev rest hview
      rw [hview] at hv
      exact (viewStates_cons hv).2

/-- The report of the version-bits states changes no field of the run that the chain reads: the view, the ancestor, the coin set and the tip stay. -/
theorem reportVersionBits_ok {options : ValidateOptions} {run run' : ValidateRun}
    (h : reportVersionBits options run = .ok run') :
    run'.view = run.view ∧ run'.ancestor = run.ancestor ∧ run'.coins = run.coins ∧ run'.tip = run.tip := by
  unfold reportVersionBits at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (cases h; done)
    | (rename_i v hstates
       obtain ⟨⟨a, b, c, d⟩, r2⟩ := v
       obtain ⟨⟨cache, rfl⟩, -⟩ := runStates_ok hstates
       cases h
       exact ⟨rfl, rfl, rfl, rfl⟩)

/--
What `stepRecord` returns, by the result of `validateBlock`.
If the block is accepted, the run has the new view entry and the coin set of the result.
Its tip is the hash, and it has the ancestor of the next height.
If the block is not accepted, the run keeps its view, its coin set and its ancestor, and its tip is `tip`.
-/
theorem stepRecord_ok {options : ValidateOptions} {run run' : ValidateRun} {tip : Option Hash256}
    {index height : Nat} {revised : Option Lean.Json} {b : Block}
    {result : Except ValidateError ConnectResult}
    (h : stepRecord options run tip index height revised b result = .ok run') :
    (∃ r, result = .ok r ∧
        run'.view = ⟨height, b.header.pure.nTime, b.header.pure.nBits⟩ :: run.view ∧
        run'.ancestor = (if height == bip34Height then some b.header.pure.getHash else run.ancestor) ∧
        run'.coins = r.coins ∧ run'.tip = some b.header.pure.getHash) ∨
      (∃ e, result = .error e ∧
        run'.view = run.view ∧ run'.ancestor = run.ancestor ∧ run'.coins = run.coins ∧ run'.tip = tip) := by
  unfold stepRecord at h
  cases result with
  | ok r =>
    left
    dsimp only at h
    obtain ⟨h1, h2, h3, h4⟩ := reportVersionBits_ok h
    exact ⟨r, rfl, h1, h2, h3, h4⟩
  | error e =>
    right
    refine ⟨e, rfl, ?_⟩
    dsimp only at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      · cases h

/-- A step that returns a run passed its stages: the decoder, `stepLink`, `runStates` with a CSV state that is not `ACTIVE`, and `stepBlock`. -/
theorem validateStepWith_ok {g : Option Hash256} {options : ValidateOptions} {run run' : ValidateRun}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook}
    (h : validateStepWith g options run bs fileHeight hook = .ok run') :
    ∃ (b : Block) (tip : Option Hash256) (height : Nat) (csv seg : ThresholdState) (mtp : Int) (run2 : ValidateRun),
      Block.decodeComplete options.mode bs = .ok b ∧
      stepLink g run run.records.size b = .ok tip ∧
      runStates run = .ok ((height, csv, seg, mtp), run2) ∧
      csv ≠ .active ∧
      stepBlock options run2 tip run.records.size height csv seg mtp hook b = .ok run' := by
  unfold validateStepWith at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · cases h
  · rename_i b hd
    split at h
    · cases h
    · rename_i tip hl
      split at h
      · cases h
      · rename_i v hs
        obtain ⟨⟨height, csv, seg, mtp⟩, run2⟩ := v
        dsimp only at h
        split at h
        · cases h
        · rename_i hcsv
          refine ⟨b, tip, height, csv, seg, mtp, run2, hd, hl, hs, by simpa using hcsv, ?_⟩
          split at h
          · split at h
            · exact h
            · cases h
          · exact h

/-! ## Two contexts of one block -/

/-- With checkpoints disabled, the index gives no last checkpoint. -/
theorem lastCheckpointInIndex_disabled (index : HeaderIndex) :
    lastCheckpointInIndex .mainnet false index = none := by
  simp [lastCheckpointInIndex]

/-- With an inactive CSV state, `contextualCheckBlockBody` does not read the median time past. -/
theorem contextualCheckBlockBody_inactive (height : Nat) (m m' : Int) (segwitActive : Bool) (b : Block) :
    contextualCheckBlockBody height m false segwitActive b =
      contextualCheckBlockBody height m' false segwitActive b := rfl

/--
`validateBlock` accepts with the same result on two contexts that agree on what it reads with an inactive CSV state.
The two contexts give one result of `contextualCheckBlockHeader`, or the block has the genesis hash.
They have one height, one SegWit flag and one BIP34 ancestor, and both have `csvActive` false.
The median times past can differ.
-/
theorem validateBlock_ok_congr {verify : Script.SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {c1 c2 : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult}
    (hheader : some b.header.pure.getHash = genesisHash? .mainnet ∨
      contextualCheckBlockHeader .mainnet b.header.pure c1.view c1.adjustedTime c1.lastCheckpointHeight =
        contextualCheckBlockHeader .mainnet b.header.pure c2.view c2.adjustedTime c2.lastCheckpointHeight)
    (hheight : c1.height = c2.height) (hcsv1 : c1.csvActive = false) (hcsv2 : c2.csvActive = false)
    (hseg : c1.segwitActive = c2.segwitActive) (hanc : c1.bip34Ancestor = c2.bip34Ancestor) :
    validateBlock verify fCheckPOW fCheckMerkleRoot c1 s b = .ok r ↔
      validateBlock verify fCheckPOW fCheckMerkleRoot c2 s b = .ok r := by
  rw [validateBlock_ok_iff, validateBlock_ok_iff, hheight, hcsv1, hcsv2, hseg, hanc,
    contextualCheckBlockBody_inactive c2.height c1.prevMedianTimePast c2.prevMedianTimePast]
  rcases hheader with hg | hc
  · simp only [hg, true_or, true_and]
  · rw [hc]

/--
The fields of the context that `chainContext` derives.
Without an entry under `hashPrevBlock` it is the context of the genesis block.
With the entry `prev`, the view is `ancestorView` of `prev` and the BIP34 ancestor is `ancestorHashAt` at `bip34Height`.
-/
theorem chainContext_ok_fields {adjustedTime : Int64} {checkpointsEnabled : Bool} {index : HeaderIndex}
    {cache : VersionBitsCache} {header : PureBlockHeader} {ctx : ValidateContext}
    (h : chainContext adjustedTime checkpointsEnabled index cache header = .ok ctx) :
    ctx.adjustedTime = adjustedTime ∧
      ctx.lastCheckpointHeight = lastCheckpointInIndex .mainnet checkpointsEnabled index ∧
      (index.lookup header.hashPrevBlock = none → ctx.view = [] ∧ ctx.bip34Ancestor = none) ∧
      (∀ prev, index.lookup header.hashPrevBlock = some prev →
        ctx.view = ancestorView .mainnet index prev ∧
        ctx.bip34Ancestor = ancestorHashAt index (prev.height + 1) header.hashPrevBlock prev bip34Height) := by
  unfold chainContext at h
  cases hl : index.lookup header.hashPrevBlock with
  | none =>
    simp only [hl] at h
    cases h
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl⟩
    · intro prev hp; cases hp
  | some prev =>
    simp only [hl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro hn; cases hn
        · intro p hp
          cases hp
          exact ⟨rfl, rfl⟩
    · cases h

/-- The whole chain of an entry starts with the entry. -/
theorem ancestorChain_cons (index : HeaderIndex) (e : IndexEntry) :
    ∃ tail, ancestorChain index e = e.toBlockIndex :: tail :=
  ⟨_, rfl⟩

/-- The view of an entry starts with the entry. -/
theorem ancestorView_cons (index : HeaderIndex) (e : IndexEntry) :
    ∃ tail, ancestorView .mainnet index e = e.toBlockIndex :: tail := by
  obtain ⟨n, hn⟩ : ∃ n, contextualViewDepth .mainnet e.toBlockIndex = n + 1 :=
    ⟨contextualViewDepth .mainnet e.toBlockIndex - 1, by
      simp only [contextualViewDepth, nMedianTimeSpan]; omega⟩
  unfold ancestorView
  rw [hn]
  exact ⟨_, rfl⟩

/-- The whole chain of a new entry that is linked to `e` is the new entry and then the whole chain of `e`. -/
theorem ancestorChain_insert_child {index : HeaderIndex} (wf : WellFormed .mainnet index) {hash hp : Hash256}
    {e : IndexEntry} (enew : IndexEntry) (hfresh : index.lookup hash = none) (hl : index.lookup hp = some e)
    (hprev : enew.prev = some hp) (hheight : enew.height = e.height + 1) :
    ancestorChain (index.insert hash enew) enew = enew.toBlockIndex :: ancestorChain index e := by
  have hne : hp ≠ hash := by
    intro heq
    rw [heq, hfresh] at hl
    cases hl
  unfold ancestorChain
  rw [hheight]
  show enew.toBlockIndex ::
      (match enew.prev.bind (index.insert hash enew).lookup with
        | some parent => ancestorWalk (index.insert hash enew) (e.height + 1) parent
        | none => []) = _
  simp only [hprev, Option.bind_some, HeaderIndex.lookup_insert_of_ne _ _ _ _ hne, hl,
    ancestorWalk_insert_fresh index wf _ _ hfresh _ _ e hl]

/-! ## The relation between a chain state and a run -/

/--
The state of a chain and the run of the adapter after the same accepted blocks.

- The tips are equal, and the coin sets are equal.
- Without a tip, the index is empty, and the run has the empty view and no BIP34 ancestor.
- With a tip, the index has its entry. The view of the run is the whole chain of that entry, and the BIP34 ancestor of the run is `ancestorHashAt` of the entry at `bip34Height`. The index is `GenesisRooted`.
- The index has an empty failed list, and no entry has a failure flag.
- The state has no supplied version-bits state.
-/
structure AdapterRel (st : ChainState) (run : ValidateRun) : Prop where
  /-- The tips are equal. -/
  tip : run.tip = st.tip
  /-- The coin sets are equal. -/
  coins : run.coins = st.coins
  /-- Without a tip: the empty index, the empty view and no ancestor. -/
  start : st.tip = none → st.index = ⟨[], []⟩ ∧ run.view = [] ∧ run.ancestor = none
  /-- With a tip: its entry, the chain of the entry as the view, the BIP34 ancestor, and a genesis-rooted index. -/
  entry : ∀ t, st.tip = some t → ∃ e, st.index.lookup t = some e ∧ run.view = ancestorChain st.index e ∧
    run.ancestor = ancestorHashAt st.index (e.height + 1) t e bip34Height ∧ GenesisRooted st.index
  /-- The failed list is empty. -/
  noFailed : st.index.failedBlocks = []
  /-- No entry has a failure flag. -/
  noFlags : ∀ key e, st.index.lookup key = some e → e.failedValid = false ∧ e.failedChild = false
  /-- The state has no supplied version-bits state. -/
  noCache : st.versionBits = .empty

/-- The index of a related state is well formed and quiet. -/
theorem AdapterRel.wf_quiet {st : ChainState} {run : ValidateRun} (hr : AdapterRel st run) :
    WellFormed .mainnet st.index ∧ QuietIndex st.index := by
  cases ht : st.tip with
  | none =>
    rw [(hr.start ht).1]
    exact ⟨wellFormed_emptyIndex .mainnet, quietIndex_empty⟩
  | some t =>
    obtain ⟨e, _, _, _, hg⟩ := hr.entry t ht
    exact ⟨hg.wf, hg.quiet⟩

/--
The link and the context of the index side, for a block that passed the link test of the adapter.

Take a related state and run, and a block.
If the block has the genesis hash, let the view of the run be empty. Otherwise let `hashPrevBlock` of the block be the tip of the state.
Then the block is linked to the state, and `chainContext` gives a context from the index, with checkpoints disabled.
`validateBlock` accepts with one result on that context and on the context of the adapter, for every verifier, both flags and every coin set.
The context of the adapter has the view and the ancestor of the run, no checkpoint, both flags false and any median time `mtp`.
-/
theorem AdapterRel.context {st : ChainState} {run : ValidateRun} (hr : AdapterRel st run) {b : Block}
    (time : Int64) (mtp : Int)
    (hgenesis : some b.header.pure.getHash = genesisHash? .mainnet → run.view = [])
    (hother : some b.header.pure.getHash ≠ genesisHash? .mainnet → st.tip = some b.header.pure.hashPrevBlock) :
    Linked (genesisHash? .mainnet) st b ∧
      ∃ ctx, chainContext time false st.index st.versionBits b.header.pure = .ok ctx ∧
        ∀ (verify : Script.SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool) (s : CoinSet) (r : ConnectResult),
          validateBlock verify fCheckPOW fCheckMerkleRoot
              ⟨run.view, time, none, false, false, mtp, run.ancestor⟩ s b = .ok r ↔
            validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r := by
  obtain ⟨wf, hq⟩ := hr.wf_quiet
  obtain ⟨ctx, hctx, hcsv, hseg⟩ := chainContext_inactive wf hq time false b.header.pure
  rw [← hr.noCache] at hctx
  obtain ⟨htime, hcp, hnone, hsome⟩ := chainContext_ok_fields hctx
  rw [lastCheckpointInIndex_disabled] at hcp
  by_cases hg : some b.header.pure.getHash = genesisHash? .mainnet
  · have hview := hgenesis hg
    have htip : st.tip = none := by
      cases ht : st.tip with
      | none => rfl
      | some t =>
        obtain ⟨e, _, hv, _⟩ := hr.entry t ht
        rw [hview] at hv
        simp [ancestorChain, ancestorWalk] at hv
    obtain ⟨hindex, _, hanc⟩ := hr.start htip
    have hl : st.index.lookup b.header.pure.hashPrevBlock = none := by rw [hindex]; rfl
    obtain ⟨hcview, hcanc⟩ := hnone hl
    refine ⟨by unfold Linked; rw [htip]; exact hg, ctx, hctx, ?_⟩
    intro verify fCheckPOW fCheckMerkleRoot s r
    refine validateBlock_ok_congr (Or.inl hg) ?_ rfl hcsv ?_ ?_
    · simp only [ValidateContext.height, hview, hcview]
    · exact hseg.symm
    · rw [hcanc]; exact hanc
  · have htip := hother hg
    obtain ⟨e, hl, hview, hanc, _⟩ := hr.entry _ htip
    obtain ⟨hcview, hcanc⟩ := hsome e hl
    refine ⟨by unfold Linked; rw [htip], ctx, hctx, ?_⟩
    intro verify fCheckPOW fCheckMerkleRoot s r
    refine validateBlock_ok_congr (Or.inr ?_) ?_ rfl hcsv ?_ ?_
    · simp only [hview, hcview, htime, hcp]
      exact (ancestorView_congr_chain .mainnet st.index wf _ e hl b.header.pure time none).symm
    · obtain ⟨t1, h1⟩ := ancestorChain_cons st.index e
      obtain ⟨t2, h2⟩ := ancestorView_cons st.index e
      simp only [ValidateContext.height, hview, hcview, h1, h2]
    · exact hseg.symm
    · rw [hcanc]; exact hanc

/-! ## One step -/

/--
What a step of the adapter did, on a run that is related to a chain state.

The step read a block `b`. If `b` has the genesis hash, the view was empty. Otherwise `hashPrevBlock` of `b` is the tip of the state.
The step took a height: 0 on the empty view, and the height of the predecessor plus one otherwise, with a predecessor below height 2,147,483,646.
Then `validateBlock` ran with `coreVerifier`, on the view and the ancestor of the run, with no checkpoint and both flags false.

If it accepted, the new run has the new view entry and the coin set of the result.
Its tip is the hash of the block, and it has the ancestor of the next height.
If it did not, the new run keeps its view, its ancestor, its coin set and its tip.
-/
theorem validateStep_parts {st : ChainState} {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook} (hr : AdapterRel st run)
    (h : validateStep options run bs fileHeight hook = .ok run') :
    ∃ (b : Block) (mtp : Int) (height : Nat),
      Block.decodeComplete options.mode bs = .ok b ∧
      (some b.header.pure.getHash = genesisHash? .mainnet → run.view = []) ∧
      (some b.header.pure.getHash ≠ genesisHash? .mainnet → st.tip = some b.header.pure.hashPrevBlock) ∧
      (run.view = [] → height = 0) ∧
      (∀ prev rest, run.view = prev :: rest → height = prev.nHeight + 1 ∧ prev.nHeight < 2147483646) ∧
      ((∃ r, validateBlock Script.coreVerifier options.checkPow options.checkMerkle
            ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ run.coins b = .ok r ∧
          run'.view = ⟨height, b.header.pure.nTime, b.header.pure.nBits⟩ :: run.view ∧
          run'.ancestor = (if height == bip34Height then some b.header.pure.getHash else run.ancestor) ∧
          run'.coins = r.coins ∧ run'.tip = some b.header.pure.getHash) ∨
        (∃ e, validateBlock Script.coreVerifier options.checkPow options.checkMerkle
            ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ run.coins b = .error e ∧
          run'.view = run.view ∧ run'.ancestor = run.ancestor ∧ run'.coins = run.coins ∧
          run'.tip = run.tip)) := by
  unfold validateStep at h
  obtain ⟨b, tip, height, csv, seg, mtp, run2, hd, hl, hs, hcsv, hb⟩ := validateStepWith_ok h
  obtain ⟨⟨cache, rfl⟩, hseg, h0, hcons⟩ := runStates_ok hs
  have hlink := stepLink_ok hl
  have hgen : some b.header.pure.getHash = genesisHash? .mainnet → run.view = [] := by
    intro hg
    rcases hlink with ⟨_, hv, _⟩ | ⟨hne, _⟩
    · exact hv
    · exact absurd hg hne
  have hoth : some b.header.pure.getHash ≠ genesisHash? .mainnet →
      st.tip = some b.header.pure.hashPrevBlock ∧ tip = run.tip := by
    intro hg
    rcases hlink with ⟨he, _⟩ | ⟨_, hv, ht, hrt⟩
    · exact absurd he hg
    · rcases hrt with hnone | hsome
      · rw [hr.tip] at hnone
        exact absurd (hr.start hnone).2.1 hv
      · rw [hr.tip] at hsome
        exact ⟨hsome, by rw [ht, hr.tip, hsome]⟩
  have htip : tip = run.tip := by
    by_cases hg : some b.header.pure.getHash = genesisHash? .mainnet
    · rcases hlink with ⟨_, _, ht⟩ | ⟨hne, _⟩
      · exact ht
      · exact absurd hg hne
    · exact (hoth hg).2
  have hctx : stepContext options { run with csvCache := cache } csv seg mtp =
      ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ := by
    simp [stepContext, hcsv, hseg]
  unfold stepBlock at hb
  rw [hctx] at hb
  refine ⟨b, mtp, height, hd, hgen, fun hg => (hoth hg).1, h0, hcons, ?_⟩
  rcases stepRecord_ok hb with ⟨r, hv, h1, h2, h3, h4⟩ | ⟨e, hv, h1, h2, h3, h4⟩
  · exact Or.inl ⟨r, hv, h1, h2, h3, h4⟩
  · exact Or.inr ⟨e, hv, h1, h2, h3, by rw [h4, htip]⟩

/--
A step of the adapter that does not accept its block: `validateChainStep` returns an error, and the relation stays.

Take a related state `st` and run `run`, and a step of the adapter that returns the run `run'` without a new view entry.
Such a step rejected its block, or the block ended the range.
Then the step read a block `b`, `validateChainStep` returns an error for `b` on `st`, and `st` is related to `run'`.
`validateChainStep` runs with `coreVerifier`, the two flags and the time of the options, and checkpoints disabled.
The error of `validateChainStep` need not be the error of the adapter: `acceptBlockHeader` can fail first.
-/
@[theorem_tag property]
theorem validateStep_not_accepted {st : ChainState} {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook} (hr : AdapterRel st run)
    (h : validateStep options run bs fileHeight hook = .ok run')
    (hrej : run'.view.length ≠ run.view.length + 1) :
    ∃ b, Block.decodeComplete options.mode bs = .ok b ∧
      (∃ e, validateChainStep Script.coreVerifier options.checkPow options.checkMerkle options.time false st b
        = .error e) ∧
      AdapterRel st run' := by
  obtain ⟨b, mtp, height, hd, hgen, hoth, _, _, hcase⟩ := validateStep_parts hr h
  rcases hcase with ⟨r, _, h1, _⟩ | ⟨e, hv, h1, h2, h3, h4⟩
  · rw [h1] at hrej
    simp at hrej
  · refine ⟨b, hd, ?_, ?_⟩
    · obtain ⟨_, ctx, hctx, hcongr⟩ := hr.context options.time mtp hgen hoth
      cases hstep : validateChainStep Script.coreVerifier options.checkPow options.checkMerkle options.time
          false st b with
      | error e' => exact ⟨e', rfl⟩
      | ok st' =>
        exfalso
        obtain ⟨_, ctx', r, _, hctx', hv', _⟩ := validateChainStep_ok_iff.mp hstep
        rw [hctx] at hctx'
        cases hctx'
        rw [← hr.coins] at hv'
        have := (hcongr _ _ _ _ _).mpr hv'
        rw [hv] at this
        cases this
    · exact ⟨by rw [h4]; exact hr.tip, by rw [h3]; exact hr.coins,
        fun ht => by rw [h1, h2]; exact hr.start ht, fun t ht => by rw [h1, h2]; exact hr.entry t ht,
        hr.noFailed, hr.noFlags, hr.noCache⟩

/--
A step of the adapter that accepts its block: `validateChainStep` accepts it too, and the relation holds after.

Take a related state `st` and run `run`, with `check_pow` true.
Take a step of the adapter that returns the run `run'` with a new view entry, so that the step accepted its block.
Then the step read a block `b`.
Suppose that the index of `st` has no entry under the hash of `b`, and that `b` has version 1 if it has the genesis hash.
Then `validateChainStep` accepts `b` on `st` with a state that is related to `run'`.
`validateChainStep` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the time of the options, and checkpoints disabled.

`check_pow` must be true: `acceptBlockHeader` checks the proof of work for both values of `fCheckPOW`.
The hash must be new: for a known hash, `acceptBlockHeader` keeps the old entry, and the adapter adds a view entry.
-/
@[theorem_tag property]
theorem validateStep_accepted {st : ChainState} {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook} (hr : AdapterRel st run)
    (hpow : options.checkPow = true)
    (h : validateStep options run bs fileHeight hook = .ok run')
    (hacc : run'.view.length = run.view.length + 1) :
    ∃ b, Block.decodeComplete options.mode bs = .ok b ∧
      (st.index.lookup b.header.pure.getHash = none →
        (some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1) →
        ∃ st', validateChainStep Script.coreVerifier true options.checkMerkle options.time false st b = .ok st' ∧
          AdapterRel st' run') := by
  obtain ⟨b, mtp, height, hd, hgen, hoth, h0, hcons, hcase⟩ := validateStep_parts hr h
  rcases hcase with ⟨r, hv, h1, h2, h3, h4⟩ | ⟨_, _, h1, _⟩
  case inr =>
    rw [h1] at hacc
    omega
  refine ⟨b, hd, fun hfresh hversion => ?_⟩
  rw [hpow] at hv
  obtain ⟨hlinked, ctx, hctx, hcongr⟩ := hr.context options.time mtp hgen hoth
  obtain ⟨wf, hq⟩ := hr.wf_quiet
  have hvc : validateBlock Script.coreVerifier true options.checkMerkle ctx st.coins b = .ok r := by
    rw [← hr.coins]
    exact (hcongr _ _ _ _ _).mp hv
  obtain ⟨c1, c2, -⟩ := validateBlock_ok_iff.mp hv
  simp only at c2
  have hacc2 : (acceptBlockHeader ⟨.mainnet, options.time, false⟩ st.index b.header).2 =
      .ok b.header.pure.getHash := by
    by_cases hg : some b.header.pure.getHash = genesisHash? .mainnet
    · have htip : st.tip = none := by
        cases ht : st.tip with
        | none => rfl
        | some t =>
          obtain ⟨e, _, hv', _⟩ := hr.entry t ht
          rw [hgen hg] at hv'
          simp [ancestorChain, ancestorWalk] at hv'
      have hindex := (hr.start htip).1
      rw [accept_genesis_insert ⟨.mainnet, options.time, false⟩ st.index b.header wf hg.symm hfresh
        (by rw [hindex]; rfl)]
    · obtain ⟨e, hl, hview, _, _⟩ := hr.entry _ (hoth hg)
      obtain ⟨tail, htail⟩ := ancestorChain_cons st.index e
      refine (accept_eq_ok_iff ⟨.mainnet, options.time, false⟩ st.index b.header wf (fun heq => hg heq.symm)
        hfresh).mpr ⟨?_, e, hl, ?_, ?_, ?_, Or.inr (by rw [hr.noFailed]; simp)⟩
      · exact (c1.resolve_left hg).resolve_left (by simp)
      · simp [IndexEntry.isFailed, hr.noFlags _ e hl]
      · exact (hcons e.toBlockIndex tail (hview.trans htail)).2
      · unfold contextualCheckInIndex
        simp only
        rw [lastCheckpointInIndex_disabled, ancestorView_congr_chain .mainnet st.index wf _ e hl, ← hview]
        exact c2.resolve_left hg
  have hacc1 := accept_ok_addToBlockIndex ⟨.mainnet, options.time, false⟩ st.index b.header hfresh _ hacc2
  have hstep : validateChainStep Script.coreVerifier true options.checkMerkle options.time false st b =
      .ok ⟨addToBlockIndex st.index b.header.pure, r.coins, some b.header.pure.getHash, st.versionBits⟩ :=
    validateChainStep_ok_iff.mpr ⟨hlinked, ctx, r, Prod.ext hacc1 hacc2, hctx, hvc, rfl, rfl, rfl⟩
  refine ⟨_, hstep, ?_⟩
  have hnf := (accept_no_failure ⟨.mainnet, options.time, false⟩ st.index b.header hr.noFlags hr.noFailed).2
  rw [hacc1] at hnf
  refine ⟨h4, h3, (fun ht => by cases ht), ?_, hnf.2, hnf.1, hr.noCache⟩
  intro t ht
  cases ht
  by_cases hg : some b.header.pure.getHash = genesisHash? .mainnet
  · have hview := hgen hg
    have htip : st.tip = none := by
      cases ht : st.tip with
      | none => rfl
      | some t =>
        obtain ⟨e, _, hv', _⟩ := hr.entry t ht
        rw [hview] at hv'
        simp [ancestorChain, ancestorWalk] at hv'
    obtain ⟨hindex, _, hanc⟩ := hr.start htip
    have hadd : addToBlockIndex st.index b.header.pure =
        st.index.insert b.header.pure.getHash
          ⟨b.header.pure, 0, none, false, false, false, blockProof b.header.pure.nBits⟩ := by
      rw [hindex]
      simp [addToBlockIndex, HeaderIndex.lookup]
    refine ⟨_, by rw [hadd]; exact HeaderIndex.lookup_insert_self _ _ _, ?_, ?_,
      validateChainStep_empty_genesisRooted hindex htip hstep (hversion hg)⟩
    · rw [h1, hview, h0 hview]
      simp [ancestorChain, ancestorWalk, IndexEntry.toBlockIndex]
    · rw [h2, h0 hview, hanc]
      simp [ancestorHashAt, bip34Height]
  · obtain ⟨e, hl, hview, hanc, hroot⟩ := hr.entry _ (hoth hg)
    obtain ⟨tail, htail⟩ := ancestorChain_cons st.index e
    have hheight : height = e.height + 1 := (hcons e.toBlockIndex tail (hview.trans htail)).1
    have hadd := addToBlockIndex_of_unknown (index := st.index) b.header.pure e hfresh hl
    have hne : b.header.pure.hashPrevBlock ≠ b.header.pure.getHash := by
      intro heq
      rw [heq, hfresh] at hl
      cases hl
    refine ⟨_, by rw [hadd]; exact HeaderIndex.lookup_insert_self _ _ _, ?_, ?_,
      validateChainStep_genesisRooted hroot hstep⟩
    · rw [h1, hheight, hview, hadd, ancestorChain_insert_child wf _ hfresh hl rfl rfl]
      rfl
    · rw [h2, hheight, hadd]
      rw [ancestorHashAt]
      simp only [HeaderIndex.lookup_insert_of_ne _ _ _ _ hne, hl,
        ancestorHashAt_insert_fresh st.index wf _ _ hfresh _ _ e hl]
      by_cases hb : e.height + 1 = bip34Height
      · simp [hb]
      · have hbeq : (e.height + 1 == bip34Height) = false := by simpa using hb
        simp only [hbeq, hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : e.height + 1 < bip34Height
        · simp only [hlt, ↓reduceIte]
          rw [hanc, ancestorHashAt]
          simp [show e.height ≠ bip34Height by omega, show e.height < bip34Height by omega]
        · simp only [hlt, ↓reduceIte]
          exact hanc

/-! ## A run -/

/-- The first run of a request with an empty `chain` and no coins, without `version_bits_heights` (`validateStart_emptyRun`). -/
def emptyRun : ValidateRun :=
  { view := [], ancestor := none, coins := .empty, tip := none, records := #[], outOfDomain := none }

/-- The empty chain state is related to the empty run. -/
theorem adapterRel_empty : AdapterRel .empty emptyRun :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, (fun t ht => by cases ht), rfl, (fun key e h => by cases h), rfl⟩

/--
The first run of a request with an empty `chain` and no coins is `emptyRun`.
Let `chain` and `coins` be empty arrays, and let the request have no `version_bits_heights`.
If `validateStart` gives a first run, that run is `emptyRun`.
With `version_bits_heights` the first run differs from `emptyRun` in the field `versionBitsStates` alone, which no theorem here reads.
-/
theorem validateStart_emptyRun {fields : Args} {options : ValidateOptions} {start : ValidateRun}
    (hchain : arg fields "chain" = .ok (.arr #[])) (hcoins : arg fields "coins" = .ok (.arr #[]))
    (hheights : fields.get? "version_bits_heights" = none)
    (h : validateStart fields = .ok (options, start)) : start = emptyRun := by
  have hc : argCoins fields = .ok CoinSet.empty := by
    simp [argCoins, hcoins, bind, Except.bind, pure, Except.pure]
  have hv : argVersionBitsHeights fields = .ok none := by
    simp [argVersionBitsHeights, hheights, pure, Except.pure]
  have hm : List.mapM versionedEntryOfJson ([] : List Lean.Json) = .ok [] := rfl
  have hrep : ∀ (mode : TxReadMode) (pow merkle : Bool) (time : Int64) (r : ValidateRun),
      reportVersionBits { mode := mode, checkPow := pow, checkMerkle := merkle, time := time } r = .ok r :=
    fun _ _ _ _ _ => rfl
  unfold validateStart at h
  simp only [bind, Except.bind, pure, Except.pure, hchain, hc, hv, hm, hrep, List.map_nil,
    throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp at h; done)
    | (cases h; rfl)
    | (cases h
       rename_i v _ hs
       cases v <;> first | rfl | (simp at hs; done))

/-- The blocks that `Block.decodeComplete` reads from the byte strings, in order. A byte string that is no block gives none. -/
def decodedBlocks (options : ValidateOptions) (bss : List (List UInt8)) : List Block :=
  bss.filterMap fun bs =>
    match Block.decodeComplete options.mode bs with
    | .ok b => some b
    | .error _ => none

/--
`validateStep` on each byte string in order, as the loops of `blockValidateWith` and `validateFileRun` run it.
The run stops after a step that sets `outOfDomain`, and an error of a step ends it.
The result is the last run, and the blocks that the run accepted, in order.
A step accepted its block when the view of its run has one entry more.
-/
def adapterRun (options : ValidateOptions) (hook : Option BlockHook) :
    ValidateRun → List (List UInt8) → Except Failure (ValidateRun × List Block)
  | run, [] => .ok (run, [])
  | run, bs :: rest =>
    match validateStep options run bs none hook with
    | .error f => .error f
    | .ok next =>
      let accepted := if next.view.length = run.view.length + 1 then decodedBlocks options [bs] else []
      if next.outOfDomain.isSome then .ok (next, accepted)
      else
        match adapterRun options hook next rest with
        | .error f => .error f
        | .ok (final, more) => .ok (final, accepted ++ more)

/-- A chain that accepts `xs` and then fails on `b` fails on `xs ++ [b]`, at the position of `b`. -/
theorem validateChain_append_error {verify : Script.SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {b : Block} {e : ChainStepError} :
    ∀ {xs : List Block} {position : Nat} {st st' : ChainState},
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st xs = .ok st' →
      validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st' b = .error e →
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st (xs ++ [b])
        = .error (position + xs.length, e)
  | [], _, _, _, h, hstep => by
    simp only [validateChain, Except.ok.injEq] at h
    subst h
    simp [validateChain, hstep]
  | x :: xs, position, st, st', h, hstep => by
    unfold validateChain at h
    split at h
    · cases h
    · rename_i st1 hx
      have := validateChain_append_error (xs := xs) h hstep
      simp only [List.cons_append, validateChain, hx, this, List.length_cons]
      congr 2
      omega

/--
Theorem P, for a run from a related state.

Take a related state `st` and run `run`, with `check_pow` true.
Take a run of the adapter over the byte strings `bss` that ends with the run `final` and the accepted blocks `accepted`.
Suppose that no two accepted blocks have the same header hash, and that the index of `st` has none of their hashes.
Suppose also that each accepted block with the genesis hash has version 1.
The three hypotheses are about the accepted blocks alone: a rejected block can share its header hash with another block.
Then `validateChain` accepts the blocks `accepted` from `st`, with a state that is related to `final`.
So the tip and the coin set of the adapter are those of `validateChain` on the blocks that the adapter accepted.

`validateChain` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the time of the options, and checkpoints disabled.
The position `position` is free: it appears only in an error.
-/
theorem adapterRun_validateChain_of_rel {options : ValidateOptions} {hook : Option BlockHook}
    (hpow : options.checkPow = true) :
    ∀ {bss : List (List UInt8)} {run final : ValidateRun} {accepted : List Block} {st : ChainState}
      (position : Nat), AdapterRel st run →
      adapterRun options hook run bss = .ok (final, accepted) →
      accepted.Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash) →
      (∀ b ∈ accepted, st.index.lookup b.header.pure.getHash = none) →
      (∀ b ∈ accepted, some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1) →
      ∃ st', validateChain Script.coreVerifier true options.checkMerkle options.time false position st accepted
          = .ok st' ∧ AdapterRel st' final
  | [], run, final, accepted, st, position, hr, h, _, _, _ => by
    simp only [adapterRun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st, rfl, hr⟩
  | bs :: rest, run, final, accepted, st, position, hr, h, hnodup, hfresh, hversion => by
    unfold adapterRun at h
    cases hstep : validateStep options run bs none hook with
    | error f => rw [hstep] at h; cases h
    | ok next =>
      rw [hstep] at h
      dsimp only at h
      by_cases hacc : next.view.length = run.view.length + 1
      · obtain ⟨b, hd, hchain⟩ := validateStep_accepted hr hpow hstep hacc
        have hone : decodedBlocks options [bs] = [b] := by simp [decodedBlocks, hd]
        simp only [hacc, ↓reduceIte, hone] at h
        split at h
        · cases h
          obtain ⟨st1, hst1, hr1⟩ := hchain (hfresh b (List.mem_singleton_self b))
            (hversion b (List.mem_singleton_self b))
          exact ⟨st1, by simp [validateChain, hst1], hr1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.singleton_append] at hnodup hfresh hversion
            obtain ⟨st1, hst1, hr1⟩ := hchain (hfresh b (List.mem_cons_self ..))
              (hversion b (List.mem_cons_self ..))
            have hindex := (validateChainStep_ok_index hst1).1
            obtain ⟨st', hst', hr'⟩ := adapterRun_validateChain_of_rel hpow (position + 1) hr1 hrest
              (List.pairwise_cons.mp hnodup).2
              (fun b' hb' => by
                rw [hindex]
                cases hl : (addToBlockIndex st.index b.header.pure).lookup b'.header.pure.getHash with
                | none => rfl
                | some entry =>
                  rcases lookup_addToBlockIndex _ _ _ _ hl with hold | ⟨heq, _⟩
                  · rw [hfresh b' (List.mem_cons_of_mem _ hb')] at hold
                    cases hold
                  · exact absurd heq.symm ((List.pairwise_cons.mp hnodup).1 b' hb'))
              (fun b' hb' => hversion b' (List.mem_cons_of_mem _ hb'))
            exact ⟨st', by simp [validateChain, hst1, hst'], hr'⟩
      · obtain ⟨b, hd, _, hr1⟩ := validateStep_not_accepted hr hstep hacc
        simp only [hacc, ↓reduceIte] at h
        split at h
        · cases h
          exact ⟨st, rfl, hr1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.nil_append] at hnodup hfresh hversion
            exact adapterRun_validateChain_of_rel hpow position hr1 hrest hnodup hfresh hversion

/--
Theorem P: the adapter of `block.validate` and `validateChain`, from the genesis block.

Take a run of the adapter from the empty run over the byte strings `bss`, with `check_pow` true.
Let it end with the run `run` and the accepted blocks `accepted`.
Suppose that no two accepted blocks have the same header hash, and that each accepted block with the genesis hash has version 1.
Then `validateChain` accepts the blocks `accepted` from `ChainState.empty`, with a state `st` that is related to `run`.
`AdapterRel st run` gives `run.tip = st.tip` and `run.coins = st.coins`.

`validateChain` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the time of the options, and checkpoints disabled.
The adapter records a rejected block and reads the next, and `validateChain` stops at the first error, so the statement is about the accepted blocks.
`adapterRun_first_rejection` states what `validateChain` does at the first block that the adapter does not accept.

The two hypotheses are about the accepted blocks alone.
A rejected block leaves the tip of the run unchanged, so the same block again, or another block with the same header, passes the link test.
A request can thus hold a block with a changed transaction and then the real block with the same header, and the theorem covers it.
Among the accepted blocks, the first has the genesis hash and each other block names the block before it.
Two accepted blocks with one hash and equal headers name predecessors with one hash, and so on down to the first block.
A later block would then have the genesis hash, and the adapter gives no run for it (`genesis_after_start`).
So the hypothesis on the hashes excludes only a collision: two different headers with one hash.
The theorem says nothing about a request on which a step returns an error, about a request with a supplied `chain`, or about `check_pow` false.
`adapterRun_validateChain_of_anchor` (in `DogeLib.Block.Exports.Proofs.ChainAdapterAnchor`) is the statement for a supplied `chain`.
-/
@[theorem_tag property]
theorem adapterRun_eq_validateChain {options : ValidateOptions} {hook : Option BlockHook}
    {bss : List (List UInt8)} {run : ValidateRun} {accepted : List Block}
    (hpow : options.checkPow = true)
    (h : adapterRun options hook emptyRun bss = .ok (run, accepted))
    (hnodup : accepted.Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash))
    (hversion : ∀ b ∈ accepted, some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1) :
    ∃ st, validateChain Script.coreVerifier true options.checkMerkle options.time false 0 .empty accepted
        = .ok st ∧ AdapterRel st run :=
  adapterRun_validateChain_of_rel hpow 0 adapterRel_empty h hnodup (fun _ _ => rfl) hversion

/-- The blocks that a run accepted are a sublist of the blocks of its byte strings. -/
theorem adapterRun_accepted_sublist {options : ValidateOptions} {hook : Option BlockHook} :
    ∀ {bss : List (List UInt8)} {run final : ValidateRun} {accepted : List Block},
      adapterRun options hook run bss = .ok (final, accepted) →
      accepted.Sublist (decodedBlocks options bss)
  | [], _, _, _, h => by
    simp only [adapterRun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact List.Sublist.refl _
  | bs :: rest, run, final, accepted, h => by
    unfold adapterRun at h
    have hsplit : decodedBlocks options (bs :: rest) = decodedBlocks options [bs] ++ decodedBlocks options rest := by
      simp only [decodedBlocks, List.filterMap_cons, List.filterMap_nil]
      split <;> simp
    have hhead : ∀ nx : ValidateRun,
        (if nx.view.length = run.view.length + 1 then decodedBlocks options [bs] else []).Sublist
          (decodedBlocks options [bs]) := by
      intro nx
      split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    cases hstep : validateStep options run bs none hook with
    | error f => rw [hstep] at h; cases h
    | ok nxt =>
      rw [hstep] at h
      dsimp only at h
      split at h
      · cases h
        rw [hsplit]
        exact (hhead _).trans (List.sublist_append_left _ _)
      · cases hrest : adapterRun options hook nxt rest with
        | error f => rw [hrest] at h; cases h
        | ok v =>
          obtain ⟨final', more⟩ := v
          rw [hrest] at h
          cases h
          rw [hsplit]
          exact List.Sublist.append (hhead _) (adapterRun_accepted_sublist hrest)

/-- A run that accepted as many blocks as it has byte strings accepted the blocks of all of them, in order. -/
theorem adapterRun_all_accepted {options : ValidateOptions} {hook : Option BlockHook}
    {bss : List (List UInt8)} {run final : ValidateRun} {accepted : List Block}
    (h : adapterRun options hook run bss = .ok (final, accepted)) (hall : accepted.length = bss.length) :
    accepted = decodedBlocks options bss := by
  have hsub := adapterRun_accepted_sublist h
  have hlen : (decodedBlocks options bss).length ≤ bss.length := List.length_filterMap_le _ _
  exact hsub.eq_of_length_le (by omega)

/--
The corollary of Theorem P up to the first block that the adapter does not accept.

Take a run of the adapter from the empty run over the byte strings `pre`, with `check_pow` true, that accepted every block.
Let it end with the run `mid`. Then `validateChain` accepts the blocks of `pre` from `ChainState.empty`.
Take one more step, on the byte string `bs`, that returns a run without a new view entry.
Such a step rejected its block, or the block ended the range.
Then the step read a block `b`, and `validateChain` on the blocks of `pre` and then `b` returns an error at the position of `b`.

The hypotheses on the hashes and on the version are those of `adapterRun_eq_validateChain`. The run accepted every block of `pre`, so they are about all of its blocks.
-/
@[theorem_tag property]
theorem adapterRun_first_rejection {options : ValidateOptions} {hook : Option BlockHook}
    {pre : List (List UInt8)} {bs : List UInt8} {mid run' : ValidateRun} {accepted : List Block}
    (hpow : options.checkPow = true)
    (h : adapterRun options hook emptyRun pre = .ok (mid, accepted)) (hall : accepted.length = pre.length)
    (hstep : validateStep options mid bs none hook = .ok run')
    (hrej : run'.view.length ≠ mid.view.length + 1)
    (hnodup : (decodedBlocks options pre).Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash))
    (hversion : ∀ b ∈ decodedBlocks options pre, some b.header.pure.getHash = genesisHash? .mainnet →
      b.header.pure.nVersion = 1) :
    (∃ st, validateChain Script.coreVerifier true options.checkMerkle options.time false 0 .empty
        (decodedBlocks options pre) = .ok st ∧ AdapterRel st mid) ∧
      ∃ b e, Block.decodeComplete options.mode bs = .ok b ∧
        validateChain Script.coreVerifier true options.checkMerkle options.time false 0 .empty
          (decodedBlocks options pre ++ [b]) = .error (pre.length, e) := by
  have heq := adapterRun_all_accepted h hall
  obtain ⟨st, hst, hr⟩ := adapterRun_eq_validateChain hpow h (by rw [heq]; exact hnodup)
    (by rw [heq]; exact hversion)
  rw [heq] at hst
  obtain ⟨b, hd, ⟨e, he⟩, _⟩ := validateStep_not_accepted hr hstep hrej
  rw [hpow] at he
  refine ⟨⟨st, hst, hr⟩, b, e, hd, ?_⟩
  have := validateChain_append_error hst he
  rw [this, ← heq, hall]
  simp

/-- `validateStep_fileHeight` for the parametrized step. -/
theorem validateStepWith_fileHeight {g : Option Hash256} {options : ValidateOptions} {run run' : ValidateRun}
    {bs : List UInt8} {height : Nat} {hook : Option BlockHook}
    (h : validateStepWith g options run bs (some height) hook = .ok run') :
    validateStepWith g options run bs none hook = .ok run' := by
  obtain ⟨b, tip, height', csv, seg, mtp, run2, hd, hl, hs, hcsv, hb⟩ := validateStepWith_ok h
  unfold validateStepWith
  simp only [bind, Except.bind, pure, Except.pure, hd, hl, hs]
  have : (csv == ThresholdState.active) = false := by simpa using hcsv
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact hb

/--
A step with a file height that returns a run returns the same run without the height.
The height of a record of `blocks_file` is only a check, so `adapterRun`, which passes no height, also describes the loop of `validateFileRun`.
-/
theorem validateStep_fileHeight {options : ValidateOptions} {run run' : ValidateRun} {bs : List UInt8}
    {height : Nat} {hook : Option BlockHook}
    (h : validateStep options run bs (some height) hook = .ok run') :
    validateStep options run bs none hook = .ok run' :=
  validateStepWith_fileHeight h

/-! ## The loop of `blockValidateWith` -/

/-- The bytes of one entry of `blocks_hex`, as the loop of `blockValidateWith` reads it. -/
def blockHex (raw : Lean.Json) : Except Failure (List UInt8) :=
  argHex (Std.TreeMap.Raw.ofList [("blocks_hex", raw)] : Args) "blocks_hex"

/-- The loop of `blockValidateWith` over entries that are all hexadecimal bytes is `adapterRun` over these bytes. -/
theorem forIn_steps_eq_adapterRun {options : ValidateOptions} {hook : Option BlockHook} :
    ∀ (raws : List Lean.Json) (run : ValidateRun) (bss : List (List UInt8)), raws.mapM blockHex = .ok bss →
      (forIn raws run fun raw s =>
        (blockHex raw).bind fun bs =>
          (validateStep options s bs none hook).bind fun v =>
            if v.outOfDomain.isSome = true then Except.ok (ForInStep.done v)
            else Except.ok (ForInStep.yield v)) =
        match adapterRun options hook run bss with
        | .error f => .error f
        | .ok r => .ok r.1
  | [], run, bss, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | raw :: rest, run, bss, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hraw : blockHex raw with
    | error f => rw [hraw] at h; cases h
    | ok bs =>
      rw [hraw] at h
      dsimp only at h
      cases hrest : rest.mapM blockHex with
      | error f => rw [hrest] at h; cases h
      | ok bss' =>
        rw [hrest] at h
        cases h
        simp only [List.forIn_cons, bind, Except.bind, hraw, adapterRun]
        cases hstep : validateStep options run bs none hook with
        | error f => rfl
        | ok v =>
          dsimp only
          by_cases hout : v.outOfDomain.isSome = true
          · simp only [hout, ↓reduceIte]
            rfl
          · simp only [hout, Bool.false_eq_true, ↓reduceIte]
            have ih := forIn_steps_eq_adapterRun (options := options) (hook := hook) rest v bss' hrest
            simp only [Except.bind] at ih
            rw [ih]
            cases adapterRun options hook v bss' with
            | error f => rfl
            | ok r => rfl

/--
`blockValidateWith` on a request runs `adapterRun`.

Let the request give the hook `hook`, the options `options` and the first run `start`, and let `blocks_hex` be an array whose entries are the hexadecimal bytes `bss`.
Then the operation returns `validateResult` of the last run of `adapterRun options hook start bss`, or its error.
So a theorem about `adapterRun` is a theorem about the runs of `block.validate` with `blocks_hex`.
The statement does not cover a request with an entry that is not hexadecimal bytes: the operation reads each entry only when the loop reaches it.
-/
theorem blockValidateWith_run_eq_adapterRun (extraArgs : List String) (hookOf : HookReader) (fields : Args)
    {hook : Option BlockHook} {options : ValidateOptions} {start : ValidateRun} {raws : Array Lean.Json}
    {bss : List (List UInt8)} (hhook : hookOf fields = .ok hook)
    (hstart : validateStart fields = .ok (options, start)) (hraws : arg fields "blocks_hex" = .ok (.arr raws))
    (hhex : raws.toList.mapM blockHex = .ok bss) :
    (blockValidateWith extraArgs hookOf).run fields =
      match adapterRun options hook start bss with
      | .error f => .error f
      | .ok r => .ok (validateResult r.1) := by
  unfold blockValidateWith
  simp only [bind, Except.bind, pure, Except.pure, hhook, hstart, hraws]
  rw [← Array.forIn_toList]
  have := forIn_steps_eq_adapterRun (options := options) (hook := hook) raws.toList start bss hhex
  simp only [Except.bind, blockHex] at this
  rw [this]
  cases adapterRun options hook start bss with
  | error f => rfl
  | ok r => rfl

end DogeLib.Block.Exports
