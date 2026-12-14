module

public import DogeLib.Block.Exports.Proofs.ChainAdapterStates
public import DogeLib.Block.Proofs.VersionBitsAnchor
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# The adapter of `block.validate` and `validateChain`, from a supplied start

`DogeLib.Block.Exports.Proofs.ChainAdapter` relates the adapter of `block.validate` to `validateChain` for a run from the genesis block.
This module states the same relation for a run from a supplied start.
On the side of the adapter the start is a `chain` view, coins and `bip34_ancestor_hex`.
On the side of `validateChain` it is a `ChainState` above an anchor.

- `AnchorRel st run t e` is the relation. `t` is the tip of `st`, and `e` is its entry in the index.
- `anchorRel_start` gives the relation from hypotheses on a start state and a start run.
- `adapterRun_validateChain_of_anchor` (Theorem P, supplied start): `validateChain` accepts the blocks that the adapter accepted, from the start state, with the coin set of the adapter.
- `adapterRun_first_rejection_anchor`: `validateChain` accepts the blocks before the first block that the adapter does not accept, and returns an error at that block.
- `validateStep_accepted_anchor` and `validateStep_not_accepted_anchor` state one step.
- `AdapterRel.toAnchorRel`: a state and a run of a chain from the genesis block, after its first block, meet the relation.
- `validateStart_ok_fields`: the first run of a request has no tip, and its view and coin set are those of the arguments.

## What the theorems need

- `check_pow` is true, as in `adapterRun_eq_validateChain`.
- The index of the start state is well formed, with no failure flag, and no entry has a version that signals a deployment.
- The view of the run is a prefix of the whole chain of the tip's entry. It is the whole chain, or it has at least `contextualViewDepth` entries.
- The BIP34 ancestor of the run is `ancestorHashAt` of the entry at `bip34Height`. For a tip at that height or above, the index holds the entry at that height.
- Each supplied version-bits state is `DEFINED`, `STARTED` or `FAILED`, and `versionBitsStateBounded` has a value for the first block, for CSV and for SegWit.
- The first block that the adapter reads names the tip of the state as its predecessor. The view holds no hash, and the adapter does not test this.
- No two accepted blocks have the same header hash, and the index has none of their hashes.

## What the theorems do not say

- Nothing about the version-bits states that the adapter reports. `validateBlock` reads only whether a state is `ACTIVE`, and both sides give an inactive state. The condition on the supplied states accepts a state that is not the state of the chain.
- Nothing about a request on which a step returns a `Failure`, and nothing about `check_pow` false.
- Nothing about a first block that names another predecessor. The adapter can accept such a block, and `validateChain` returns `notLinked` for it.
- No theorem shows that a supplied index, coin set or version-bits state is a state of any chain, or a state of Core.
- The error of `validateChain` at a rejected block need not be the error of the adapter.

## The proof

`AnchorRel.context` gives the context of `chainContext` and shows that `validateBlock` accepts with one result on it and on the context of the adapter.
The version-bits side uses the invariant `VbInv` of `DogeLib.Block.Proofs.VersionBitsAnchor`.
The success of `runStates` gives one fact: the view holds the aligned boundary and the ten entries below it (`AnchorRel.boundary`).
No part of the proof compares a state of the adapter with a state of the index.
-/

@[expose] public section
namespace DogeLib.Block.Exports
open DogeLib.Exports
open DogeLib.Block
open DogeLib.Transaction
open DogeLib.Work

/-! ## The stages of a step, without a relation -/

/-- A call of `runStates` that returns a value ran `viewStates` on the view of the run, with that value. -/
theorem runStates_viewStates {run run' : ValidateRun} {v : Nat × ThresholdState × ThresholdState × Int}
    (h : runStates run = .ok (v, run')) : ∃ gap, viewStates run.view gap = .ok v := by
  unfold runStates at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i v' hv
    obtain ⟨a, b, c, d⟩ := v'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨_, hv⟩

/-- A view on which `viewStates` returns a value passes `validateWorkView`. -/
theorem viewStates_valid {view : List BlockIndex} {gap : Nat → Int → Except Failure ThresholdState}
    {v : Nat × ThresholdState × ThresholdState × Int} (h : viewStates view gap = .ok v) :
    validateWorkView view = .ok () := by
  unfold viewStates at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · assumption

/--
What a step of the adapter did, with no hypothesis on the run.

The step read a block `b` that passed `stepLink` with the tip `tip`.
`viewStates` returned a height and a median time on the view of the run.
Then `validateBlock` ran with `coreVerifier`, on the view and the ancestor of the run, with no checkpoint and both flags false.
If it accepted, the new run has the new view entry, the coin set of the result and the hash of the block as its tip.
If it did not, the new run keeps its view, its ancestor and its coin set, and its tip is `tip`.
-/
theorem validateStep_stages {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook}
    (h : validateStep options run bs fileHeight hook = .ok run') :
    ∃ (b : Block) (tip : Option Hash256) (mtp : Int) (height : Nat) (csv seg : ThresholdState)
        (gap : Nat → Int → Except Failure ThresholdState),
      Block.decodeComplete options.mode bs = .ok b ∧
      stepLink (genesisHash? .mainnet) run run.records.size b = .ok tip ∧
      viewStates run.view gap = .ok (height, csv, seg, mtp) ∧
      (∀ prev rest, run.view = prev :: rest → height = prev.nHeight + 1 ∧ prev.nHeight < 2147483646) ∧
      ((∃ r, validateBlock Script.coreVerifier options.checkPow options.checkMerkle
            ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ run.coins b = .ok r ∧
          run'.view = ⟨height, b.header.pure.nTime, b.header.pure.nBits⟩ :: run.view ∧
          run'.ancestor = (if height == bip34Height then some b.header.pure.getHash else run.ancestor) ∧
          run'.coins = r.coins ∧ run'.tip = some b.header.pure.getHash) ∨
        (∃ e, validateBlock Script.coreVerifier options.checkPow options.checkMerkle
            ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ run.coins b = .error e ∧
          run'.view = run.view ∧ run'.ancestor = run.ancestor ∧ run'.coins = run.coins ∧
          run'.tip = tip)) := by
  unfold validateStep at h
  obtain ⟨b, tip, height, csv, seg, mtp, run2, hd, hl, hs, hcsv, hb⟩ := validateStepWith_ok h
  obtain ⟨gap, hv⟩ := runStates_viewStates hs
  obtain ⟨⟨cache, rfl⟩, hseg, _, hcons⟩ := runStates_ok hs
  have hctx : stepContext options { run with csvCache := cache } csv seg mtp =
      ⟨run.view, options.time, none, false, false, mtp, run.ancestor⟩ := by
    simp [stepContext, hcsv, hseg]
  unfold stepBlock at hb
  rw [hctx] at hb
  refine ⟨b, tip, mtp, height, csv, seg, gap, hd, hl, hv, hcons, ?_⟩
  rcases stepRecord_ok hb with ⟨r, hv', h1, h2, h3, h4⟩ | ⟨e, hv', h1, h2, h3, h4⟩
  · exact Or.inl ⟨r, hv', h1, h2, h3, h4⟩
  · exact Or.inr ⟨e, hv', h1, h2, h3, h4⟩

/-! ## The relation above an anchor -/

/--
A chain state above an anchor and a run of the adapter after the same accepted blocks.
`t` is the tip of the state, and `e` is the entry of `t` in the index.

- The run has no tip yet, or its tip is `t`. The coin sets are equal.
- The view of the run is a prefix of the whole chain of `e`. It is the whole chain, or it has at least `contextualViewDepth` entries.
- The BIP34 ancestor of the run is `ancestorHashAt` of `e` at `bip34Height`, and it is a hash when `e` is at that height or above.
- The index is well formed, with an empty failed list and no failure flag, and no entry has a version that signals a deployment.
- Each supplied version-bits state is `DEFINED`, `STARTED` or `FAILED`, and `VbInv` holds for CSV and for SegWit.

The index can hold entries below the view.
No field says that the index, the coin set or a supplied state belongs to a chain.
-/
structure AnchorRel (st : ChainState) (run : ValidateRun) (t : Hash256) (e : IndexEntry) : Prop where
  /-- The tip of the state is `t`. -/
  stTip : st.tip = some t
  /-- The index has the entry `e` under `t`. -/
  entry : st.index.lookup t = some e
  /-- The run has no tip, or its tip is `t`. -/
  runTip : run.tip = none ∨ run.tip = some t
  /-- The coin sets are equal. -/
  coins : run.coins = st.coins
  /-- The view is a prefix of the whole chain of `e`: the whole chain, or at least `contextualViewDepth` entries. -/
  view : ∃ rest, ancestorChain st.index e = run.view ++ rest ∧
    (rest = [] ∨ contextualViewDepth .mainnet e.toBlockIndex ≤ run.view.length)
  /-- The BIP34 ancestor of the run is that of the index. -/
  ancestor : run.ancestor = ancestorHashAt st.index (e.height + 1) t e bip34Height
  /-- At `bip34Height` or above, the ancestor is a hash. -/
  ancestorSome : bip34Height ≤ e.height → run.ancestor ≠ none
  /-- The index is well formed. -/
  wf : WellFormed .mainnet st.index
  /-- No entry has a version that signals a deployment. -/
  quiet : QuietVersions st.index
  /-- The failed list is empty. -/
  noFailed : st.index.failedBlocks = []
  /-- No entry has a failure flag. -/
  noFlags : ∀ key entry, st.index.lookup key = some entry → entry.failedValid = false ∧ entry.failedChild = false
  /-- Each supplied state of CSV is `DEFINED`, `STARTED` or `FAILED`. -/
  csvCache : CacheNotLockedIn st.versionBits.csv
  /-- Each supplied state of SegWit is `DEFINED`, `STARTED` or `FAILED`. -/
  segwitCache : CacheNotLockedIn st.versionBits.segwit
  /-- The invariant of the walk for CSV. -/
  csv : VbInv csvDeployment st.index st.versionBits.csv t e
  /-- The invariant of the walk for SegWit. -/
  segwit : VbInv segwitDeployment st.index st.versionBits.segwit t e

/-- The view of a related run starts with the entry of the tip. -/
theorem AnchorRel.view_cons {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (hr : AnchorRel st run t e) : ∃ tail, run.view = e.toBlockIndex :: tail := by
  obtain ⟨rest, hchain, hdepth⟩ := hr.view
  obtain ⟨ctail, hc⟩ := ancestorChain_cons st.index e
  cases hview : run.view with
  | nil =>
    exfalso
    rcases hdepth with hnil | hd
    · rw [hview, hnil, hc] at hchain
      cases hchain
    · rw [hview] at hd
      simp only [contextualViewDepth, nMedianTimeSpan, List.length_nil] at hd
      omega
  | cons x tail =>
    rw [hview, hc] at hchain
    simp only [List.cons_append, List.cons.injEq] at hchain
    exact ⟨tail, by rw [hchain.1]⟩

/--
`contextualCheckBlockHeader` gives one result on the view of `chainContext` and on the view of a related run that passes `validateWorkView`.
The two views agree on the entries that the check reads.
-/
theorem AnchorRel.view_congr {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (hr : AnchorRel st run t e) (hvalid : validateWorkView run.view = .ok ()) (header : PureBlockHeader)
    (time : Int64) (checkpoint : Option Nat) :
    contextualCheckBlockHeader .mainnet header (ancestorView .mainnet st.index e) time checkpoint =
      contextualCheckBlockHeader .mainnet header run.view time checkpoint := by
  obtain ⟨rest, hchain, hdepth⟩ := hr.view
  obtain ⟨tail, hview⟩ := hr.view_cons
  obtain ⟨ctail, hc⟩ := ancestorChain_cons st.index e
  rw [ancestorView_congr_chain .mainnet st.index hr.wf t e hr.entry, hc, hview]
  have hcvalid : validateWorkView (e.toBlockIndex :: ctail) = .ok () := by
    rw [← hc]
    exact ancestorWalk_valid .mainnet st.index hr.wf _ t e hr.entry
  refine contextualCheck_congr_prefix .mainnet header e.toBlockIndex ctail tail time checkpoint hcvalid
    (by rw [← hview]; exact hvalid) ?_
  rw [← hc, ← hview, hchain]
  rcases hdepth with hnil | hd
  · rw [hnil, List.append_nil]
  · exact List.take_append_of_le_length hd

/--
Let `viewStates` return a value on the view of a related run.
Then the index of the state has the aligned boundary of the tip, and the eleven entries of its median.
Below height 10,079 there is no aligned boundary.
-/
theorem AnchorRel.boundary {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (hr : AnchorRel st run t e) {gap : Nat → Int → Except Failure ThresholdState} {height : Nat}
    {csv seg : ThresholdState} {mtp : Int} (hv : viewStates run.view gap = .ok (height, csv, seg, mtp)) :
    e.height + 1 < minerConfirmationWindow ∨
      ∃ hb b, ancestorHashAt st.index (e.height + 1) t e
          (e.height - (e.height + 1) % minerConfirmationWindow) = some hb ∧
        st.index.lookup hb = some b ∧
        (versionWalk st.index versionBitsMedianSpan b).length = versionBitsMedianSpan := by
  have hw : minerConfirmationWindow = 10080 := rfl
  obtain ⟨rest, hchain, _⟩ := hr.view
  obtain ⟨tail, hview⟩ := hr.view_cons
  rw [hview] at hv
  have hprev : e.toBlockIndex.nHeight = e.height := rfl
  rcases viewStates_cons_cases hv with ⟨hsmall, _⟩ | ⟨hbig, bv, tail', hd, hbh, hmed, _, _⟩
  · exact Or.inl hsmall
  · right
    rw [hprev] at hbig hd hbh
    rw [← hview] at hd
    have hlen : (e.height + 1) % minerConfirmationWindow ≤ run.view.length := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hdrop : (ancestorChain st.index e).drop ((e.height + 1) % minerConfirmationWindow) =
        bv :: (tail' ++ rest) := by
      rw [hchain, List.drop_append_of_le_length hlen, hd]
      rfl
    have hget : (ancestorChain st.index e)[(e.height + 1) % minerConfirmationWindow]? = some bv := by
      have := congrArg (fun l => l[0]?) hdrop
      simpa [List.getElem?_drop] using this
    obtain ⟨hb, b, h1, h2, _, _, h5⟩ := ancestorChain_getElem? hr.wf _ t e bv hr.entry hget
    refine ⟨hb, b, h1, h2, ?_⟩
    obtain ⟨last, rest2, heq, hdeep, _⟩ := medianTimePast_ok hmed
    cases heq
    have hspan : medianTimeSpan bv = 11 := by
      simp only [medianTimeSpan, nMedianTimeSpan]
      rw [hw] at hbig hbh
      omega
    refine versionWalk_length_of_chain _ ?_
    rw [← h5, hdrop]
    simp only [List.length_cons, List.length_append]
    show 11 ≤ _
    omega

/--
The link and the context of the index side, for a block that names the tip of a related state.

Take a related state and run, a block whose `hashPrevBlock` is the tip, and a value of `viewStates` on the view of the run.
Then the block is linked to the state, and `VbNow` holds for CSV and for SegWit.
`chainContext` gives a context from the index, with checkpoints disabled.
`validateBlock` accepts with one result on that context and on the context of the adapter, for every verifier, both flags and every coin set.
The context of the adapter has the view and the ancestor of the run, no checkpoint, both flags false and any median time `mtp`.
-/
theorem AnchorRel.context {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (hr : AnchorRel st run t e) {b : Block} (time : Int64) (mtp : Int)
    {gap : Nat → Int → Except Failure ThresholdState} {height : Nat} {csv seg : ThresholdState} {m : Int}
    (hv : viewStates run.view gap = .ok (height, csv, seg, m))
    (hprev : b.header.pure.hashPrevBlock = t) :
    Linked (genesisHash? .mainnet) st b ∧
      VbNow csvDeployment st.index st.versionBits.csv t e ∧
      VbNow segwitDeployment st.index st.versionBits.segwit t e ∧
      ∃ ctx, chainContext time false st.index st.versionBits b.header.pure = .ok ctx ∧
        ∀ (verify : Script.SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool) (s : CoinSet) (r : ConnectResult),
          validateBlock verify fCheckPOW fCheckMerkleRoot
              ⟨run.view, time, none, false, false, mtp, run.ancestor⟩ s b = .ok r ↔
            validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r := by
  have hbound := hr.boundary hv
  have hnowc := vbNow_of_inv hr.wf hr.entry hbound hr.csv
  have hnows := vbNow_of_inv hr.wf hr.entry hbound hr.segwit
  obtain ⟨c, hc, hcn⟩ := vbNow_bounded hr.quiet hr.csvCache hnowc
  obtain ⟨s, hs, hsn⟩ := vbNow_bounded hr.quiet hr.segwitCache hnows
  have hcf : (c == ThresholdState.active) = false := by
    cases c <;> first | rfl | exact absurd rfl hcn.ne_active
  have hsf : (s == ThresholdState.active) = false := by
    cases s <;> first | rfl | exact absurd rfl hsn.ne_active
  obtain ⟨tail, hview⟩ := hr.view_cons
  obtain ⟨vtail, hvview⟩ := ancestorView_cons st.index e
  refine ⟨by unfold Linked; rw [hr.stTip]; exact hprev, hnowc, hnows, ?_⟩
  unfold chainContext
  simp only [hprev, hr.entry, hc, hs]
  split
  · rename_i hcond
    exact absurd (hr.ancestor.trans hcond.2) (hr.ancestorSome hcond.1)
  · refine ⟨_, rfl, ?_⟩
    intro verify fCheckPOW fCheckMerkleRoot coins r
    refine validateBlock_ok_congr (Or.inr ?_) ?_ rfl ?_ ?_ ?_
    · simp only [lastCheckpointInIndex_disabled]
      exact (hr.view_congr (viewStates_valid hv) b.header.pure time none).symm
    · simp only [ValidateContext.height, hview, hvview]
    · exact hcf
    · exact hsf.symm
    · exact hr.ancestor

/-! ## One step -/

/-- The block of a step on a related run names the tip, when the run has a tip or the block is the first block. -/
theorem AnchorRel.step_prev {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (hr : AnchorRel st run t e) {b : Block} {index : Nat} {tip : Option Hash256}
    (hl : stepLink (genesisHash? .mainnet) run index b = .ok tip)
    (hfirst : run.tip = none → b.header.pure.hashPrevBlock = t) :
    some b.header.pure.getHash ≠ genesisHash? .mainnet ∧ b.header.pure.hashPrevBlock = t ∧ tip = some t := by
  obtain ⟨tail, hview⟩ := hr.view_cons
  rcases stepLink_ok hl with ⟨_, hnil, _⟩ | ⟨hne, _, ht, hrt⟩
  · rw [hview] at hnil
    cases hnil
  · have hp : b.header.pure.hashPrevBlock = t := by
      rcases hrt with hnone | hsome
      · exact hfirst hnone
      · rcases hr.runTip with h0 | h1
        · rw [h0] at hsome
          cases hsome
        · rw [h1] at hsome
          exact (Option.some.inj hsome).symm
    exact ⟨hne, hp, by rw [ht, hp]⟩

/--
A step of the adapter that does not accept its block, on a run above an anchor: `validateChainStep` returns an error.

Take a related state `st` and run `run`, and a step of the adapter that returns the run `run'` without a new view entry.
Such a step rejected its block, or the block ended the range.
Then the step read a block `b`, and `validateChainStep` returns an error for `b` on `st`.
`validateChainStep` runs with `coreVerifier`, the two flags and the time of the options, and checkpoints disabled.
The error need not be the error of the adapter. For a block that does not name the tip of `st`, it is `notLinked`.

The run `run'` has a tip.
If `run` has a tip, or `b` names the tip of `st` as its predecessor, then `st` is related to `run'`.
-/
@[theorem_tag property]
theorem validateStep_not_accepted_anchor {st : ChainState} {run run' : ValidateRun} {t : Hash256}
    {e : IndexEntry} {options : ValidateOptions} {bs : List UInt8} {fileHeight : Option Nat}
    {hook : Option BlockHook} (hr : AnchorRel st run t e)
    (h : validateStep options run bs fileHeight hook = .ok run')
    (hrej : run'.view.length ≠ run.view.length + 1) :
    ∃ b, Block.decodeComplete options.mode bs = .ok b ∧
      (∃ err, validateChainStep Script.coreVerifier options.checkPow options.checkMerkle options.time false st b
        = .error err) ∧
      run'.tip ≠ none ∧
      ((run.tip = none → b.header.pure.hashPrevBlock = t) → AnchorRel st run' t e) := by
  obtain ⟨b, tip, mtp, height, csv, seg, gap, hd, hl, hv, _, hcase⟩ := validateStep_stages h
  rcases hcase with ⟨r, _, h1, _⟩ | ⟨err, hverr, h1, h2, h3, h4⟩
  · rw [h1] at hrej
    simp at hrej
  refine ⟨b, hd, ?_, ?_, ?_⟩
  · cases hstep : validateChainStep Script.coreVerifier options.checkPow options.checkMerkle options.time
        false st b with
    | error e' => exact ⟨e', rfl⟩
    | ok st' =>
      exfalso
      obtain ⟨hlinked, ctx', r, _, hctx', hv', _⟩ := validateChainStep_ok_iff.mp hstep
      have hp : b.header.pure.hashPrevBlock = t := by
        unfold Linked at hlinked
        rw [hr.stTip] at hlinked
        exact hlinked
      obtain ⟨_, _, _, ctx, hctx, hcongr⟩ := hr.context options.time mtp hv hp
      rw [hctx] at hctx'
      cases hctx'
      rw [← hr.coins] at hv'
      have := (hcongr _ _ _ _ _).mpr hv'
      rw [hverr] at this
      cases this
  · obtain ⟨tail, hview⟩ := hr.view_cons
    rcases stepLink_ok hl with ⟨_, hnil, _⟩ | ⟨_, _, ht, _⟩
    · rw [hview] at hnil
      cases hnil
    · rw [h4, ht]
      simp
  · intro hfirst
    obtain ⟨_, _, htip⟩ := hr.step_prev hl hfirst
    exact ⟨hr.stTip, hr.entry, Or.inr (by rw [h4, htip]), by rw [h3]; exact hr.coins,
      by rw [h1]; exact hr.view, by rw [h2]; exact hr.ancestor, by rw [h2]; exact hr.ancestorSome,
      hr.wf, hr.quiet, hr.noFailed, hr.noFlags, hr.csvCache, hr.segwitCache, hr.csv, hr.segwit⟩

/--
A step of the adapter that accepts its block, on a run above an anchor: `validateChainStep` accepts it too, and the relation holds after.

Take a related state `st` and run `run`, with `check_pow` true.
Take a step of the adapter that returns the run `run'` with a new view entry, so that the step accepted its block.
Then the step read a block `b`, and the tip of `run'` is the hash of `b`.
Suppose that `run` has a tip, or that `b` names the tip of `st` as its predecessor.
Suppose also that the index of `st` has no entry under the hash of `b`.
Then `validateChainStep` accepts `b` on `st` with a state that is related to `run'`. The tip of that state is the hash of `b`.
`validateChainStep` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the time of the options, and checkpoints disabled.

The first hypothesis is needed: a run without a tip takes `hashPrevBlock` of its first block as its tip, and no test compares it with the supplied view.
-/
@[theorem_tag property]
theorem validateStep_accepted_anchor {st : ChainState} {run run' : ValidateRun} {t : Hash256} {e : IndexEntry}
    {options : ValidateOptions} {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook}
    (hr : AnchorRel st run t e) (hpow : options.checkPow = true)
    (h : validateStep options run bs fileHeight hook = .ok run')
    (hacc : run'.view.length = run.view.length + 1) :
    ∃ b, Block.decodeComplete options.mode bs = .ok b ∧ run'.tip = some b.header.pure.getHash ∧
      ((run.tip = none → b.header.pure.hashPrevBlock = t) →
        st.index.lookup b.header.pure.getHash = none →
        ∃ st' e', validateChainStep Script.coreVerifier true options.checkMerkle options.time false st b
            = .ok st' ∧ AnchorRel st' run' b.header.pure.getHash e') := by
  obtain ⟨b, tip, mtp, height, csv, seg, gap, hd, hl, hv, hcons, hcase⟩ := validateStep_stages h
  rcases hcase with ⟨r, hvb, h1, h2, h3, h4⟩ | ⟨_, _, h1, _⟩
  case inr =>
    rw [h1] at hacc
    omega
  refine ⟨b, hd, h4, fun hfirst hfresh => ?_⟩
  rw [hpow] at hvb
  obtain ⟨hg, hp, _⟩ := hr.step_prev hl hfirst
  obtain ⟨hlinked, hnowc, hnows, ctx, hctx, hcongr⟩ := hr.context options.time mtp hv hp
  obtain ⟨tail, hview⟩ := hr.view_cons
  have hle : st.index.lookup b.header.pure.hashPrevBlock = some e := by rw [hp]; exact hr.entry
  have hheight : height = e.height + 1 := (hcons _ _ hview).1
  have hvc : validateBlock Script.coreVerifier true options.checkMerkle ctx st.coins b = .ok r := by
    rw [← hr.coins]
    exact (hcongr _ _ _ _ _).mp hvb
  obtain ⟨c1, c2, -⟩ := validateBlock_ok_iff.mp hvb
  simp only at c2
  have hheader : checkBlockHeader .mainnet b.header = .ok () := (c1.resolve_left hg).resolve_left (by simp)
  have hacc2 : (acceptBlockHeader ⟨.mainnet, options.time, false⟩ st.index b.header).2 =
      .ok b.header.pure.getHash := by
    refine (accept_eq_ok_iff ⟨.mainnet, options.time, false⟩ st.index b.header hr.wf (fun heq => hg heq.symm)
      hfresh).mpr ⟨hheader, e, hle, ?_, ?_, ?_, Or.inr (by rw [hr.noFailed]; simp)⟩
    · simp [IndexEntry.isFailed, hr.noFlags _ e hr.entry]
    · exact (hcons _ _ hview).2
    · unfold contextualCheckInIndex
      simp only
      rw [lastCheckpointInIndex_disabled, hr.view_congr (viewStates_valid hv)]
      exact c2.resolve_left hg
  have hacc1 := accept_ok_addToBlockIndex ⟨.mainnet, options.time, false⟩ st.index b.header hfresh _ hacc2
  have hadd := addToBlockIndex_of_unknown (index := st.index) b.header.pure e hfresh hle
  have hstep : validateChainStep Script.coreVerifier true options.checkMerkle options.time false st b =
      .ok ⟨addToBlockIndex st.index b.header.pure, r.coins, some b.header.pure.getHash, st.versionBits⟩ :=
    validateChainStep_ok_iff.mpr ⟨hlinked, ctx, r, Prod.ext hacc1 hacc2, hctx, hvc, rfl, rfl, rfl⟩
  have hwf' := (validateChainStep_ok_index hstep).2 hr.wf
  have hnf := (accept_no_failure ⟨.mainnet, options.time, false⟩ st.index b.header hr.noFlags hr.noFailed).2
  rw [hacc1] at hnf
  have hne : b.header.pure.hashPrevBlock ≠ b.header.pure.getHash := by
    intro heq
    rw [heq, hfresh] at hle
    cases hle
  simp only [hadd] at hstep hwf' hnf
  refine ⟨_, ⟨b.header.pure, e.height + 1, some b.header.pure.hashPrevBlock, false, false, false,
    e.chainWork + blockProof b.header.pure.nBits⟩, hstep, ?_⟩
  obtain ⟨rest, hchain, hdepth⟩ := hr.view
  refine ⟨rfl, HeaderIndex.lookup_insert_self _ _ _, Or.inr h4, h3, ?_, ?_, ?_, hwf', ?_, hnf.2, hnf.1,
    hr.csvCache, hr.segwitCache, ?_, ?_⟩
  · refine ⟨rest, ?_, ?_⟩
    · rw [h1, hheight, ancestorChain_insert_child hr.wf _ hfresh hle rfl rfl, hchain]
      rfl
    · rcases hdepth with hnil | hd
      · exact Or.inl hnil
      · right
        rw [h1, List.length_cons]
        have hmono := contextualViewDepth_antitone .mainnet e.toBlockIndex
          (⟨e.height + 1, b.header.pure.nTime, b.header.pure.nBits⟩ : BlockIndex) (Nat.le_succ _)
          (by
            have := (hcons _ _ hview).2
            show e.height + 1 < 2147483647
            have he : e.toBlockIndex.nHeight = e.height := rfl
            omega)
        exact Nat.le_trans hmono (Nat.le_succ_of_le hd)
  · rw [h2, hheight]
    rw [ancestorHashAt]
    simp only [HeaderIndex.lookup_insert_of_ne _ _ _ _ hne, hle,
      ancestorHashAt_insert_fresh st.index hr.wf _ _ hfresh _ _ e hle]
    by_cases hb : e.height + 1 = bip34Height
    · simp [hb]
    · have hbeq : (e.height + 1 == bip34Height) = false := by simpa using hb
      simp only [hbeq, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : e.height + 1 < bip34Height
      · simp only [hlt, ↓reduceIte]
        rw [hr.ancestor, ancestorHashAt]
        simp [show e.height ≠ bip34Height by omega, show e.height < bip34Height by omega]
      · simp only [hlt, ↓reduceIte]
        rw [hp]
        exact hr.ancestor
  · intro hge
    rw [h2, hheight]
    by_cases hb : (e.height + 1 == bip34Height) = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine hr.ancestorSome ?_
      have hbne : e.height + 1 ≠ bip34Height := by simpa using hb
      have hge' : bip34Height ≤ e.height + 1 := hge
      omega
  · intro key entry hlk dep
    rw [HeaderIndex.lookup_insert] at hlk
    split at hlk
    · cases hlk
      exact versionBitsCondition_false_of_checkBlockHeader b.header dep hheader
    · exact hr.quiet key entry hlk dep
  · exact vbInv_child hr.wf hle _ hfresh rfl rfl (by rw [hp]; exact hnowc)
  · exact vbInv_child hr.wf hle _ hfresh rfl rfl (by rw [hp]; exact hnows)

/-! ## The start -/

/--
The relation at a supplied start.

Take a chain state `st` with the tip `t` and its entry `e`, and a run `run` of the adapter.
The hypotheses are the conditions that the module comment lists.
The index is well formed, with no failure flag and no signalling version.
The view of the run is a prefix of the whole chain of `e`: the whole chain, or at least `contextualViewDepth` entries.
The coin sets are equal, and the BIP34 ancestor of the run is that of the index.
Each supplied state is `DEFINED`, `STARTED` or `FAILED`, and `versionBitsStateBounded` has a value for the block after `e`, for CSV and for SegWit.
Then `AnchorRel st run t e` holds.

A caller can compute each hypothesis on its index, its supplied states and the run.
`checkWellFormed` is the executable form of `WellFormed`, and `versionBitsStateBounded_isSome_of_cached` gives the last hypothesis from one supplied state.
The hypotheses do not say that the supplied states are the states of a chain: the last two accept each state that is not `LOCKED_IN` or `ACTIVE`.
-/
theorem anchorRel_start {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    (htip : st.tip = some t) (hentry : st.index.lookup t = some e)
    (hwf : WellFormed .mainnet st.index) (hnoFailed : st.index.failedBlocks = [])
    (hnoFlags : ∀ key entry, st.index.lookup key = some entry → entry.failedValid = false ∧ entry.failedChild = false)
    (hquiet : QuietVersions st.index)
    (hview : ∃ rest, ancestorChain st.index e = run.view ++ rest ∧
      (rest = [] ∨ contextualViewDepth .mainnet e.toBlockIndex ≤ run.view.length))
    (hcoins : run.coins = st.coins)
    (hancestor : run.ancestor = ancestorHashAt st.index (e.height + 1) t e bip34Height)
    (hancestorSome : bip34Height ≤ e.height → run.ancestor ≠ none)
    (hrunTip : run.tip = none ∨ run.tip = some t)
    (hcsvCache : CacheNotLockedIn st.versionBits.csv) (hsegwitCache : CacheNotLockedIn st.versionBits.segwit)
    (hcsv : (versionBitsStateBounded csvDeployment st.index st.versionBits.csv t e).isSome = true)
    (hsegwit : (versionBitsStateBounded segwitDeployment st.index st.versionBits.segwit t e).isSome = true) :
    AnchorRel st run t e :=
  ⟨htip, hentry, hrunTip, hcoins, hview, hancestor, hancestorSome, hwf, hquiet, hnoFailed, hnoFlags,
    hcsvCache, hsegwitCache,
    vbInv_of_now hentry ((versionBitsStateBounded_isSome_iff _ _ _ _ _).mp hcsv),
    vbInv_of_now hentry ((versionBitsStateBounded_isSome_iff _ _ _ _ _).mp hsegwit)⟩

/--
A state and a run that `AdapterRel` relates, with a tip, meet `AnchorRel`.
So the relation above an anchor also holds on a chain from the genesis block, after its first block.
-/
theorem AdapterRel.toAnchorRel {st : ChainState} {run : ValidateRun} (hr : AdapterRel st run) {t : Hash256}
    (ht : st.tip = some t) : ∃ e, AnchorRel st run t e := by
  obtain ⟨e, hl, hview, hanc, hroot⟩ := hr.entry t ht
  have hcache : st.versionBits.csv = [] ∧ st.versionBits.segwit = [] := by
    rw [hr.noCache]
    exact ⟨rfl, rfl⟩
  have hbounded : ∀ dep, (versionBitsStateBounded dep st.index [] t e).isSome = true := by
    intro dep
    obtain ⟨s, hs, _⟩ := versionBitsStateBounded_not_active hroot.wf hroot.quiet dep hl
    rw [hs]
    rfl
  refine ⟨e, anchorRel_start ht hl hroot.wf hr.noFailed hr.noFlags hroot.quiet.quiet
    ⟨[], by rw [hview, List.append_nil], Or.inl rfl⟩ hr.coins hanc ?_ (Or.inr (by rw [hr.tip, ht]))
    (by rw [hcache.1]; exact cacheNotLockedIn_nil) (by rw [hcache.2]; exact cacheNotLockedIn_nil)
    (by rw [hcache.1]; exact hbounded _) (by rw [hcache.2]; exact hbounded _)⟩
  intro hge
  rw [hanc]
  exact ancestorHashAt_isSome hroot.wf hroot.quiet bip34Height (e.height + 1) t e hl (by omega) hge

/-! ## A run -/

/--
Theorem P, from a supplied start.

Take a state `st` and a run `run` that `AnchorRel` relates, with the tip `t`, and `check_pow` true.
Take a run of the adapter over the byte strings `bss` that ends with the run `final` and the accepted blocks `accepted`.
Suppose that `run` has a tip, or that the block of the first byte string names `t` as its predecessor.
Suppose that no two accepted blocks have the same header hash, and that the index of `st` has none of their hashes.
The two hypotheses on the hashes are about the accepted blocks alone.
Then `validateChain` accepts the blocks `accepted` from `st`, with a state that is related to `final`.
So the coin set of the adapter is that of `validateChain` on the blocks that the adapter accepted. After a first accepted block the tips are equal.

`validateChain` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the time of the options, and checkpoints disabled.
The position `position` is free: it appears only in an error.

The theorem says nothing about a request on which a step returns an error, about `check_pow` false, or about the version-bits states that the adapter reports.
It does not show that `st` is a state of any chain: `anchorRel_start` lists what a caller must establish.
-/
@[theorem_tag property]
theorem adapterRun_validateChain_of_anchor {options : ValidateOptions} {hook : Option BlockHook}
    (hpow : options.checkPow = true) :
    ∀ {bss : List (List UInt8)} {run final : ValidateRun} {accepted : List Block} {st : ChainState}
      {t : Hash256} {e : IndexEntry} (position : Nat), AnchorRel st run t e →
      adapterRun options hook run bss = .ok (final, accepted) →
      (run.tip = none → ∀ b ∈ decodedBlocks options (bss.take 1), b.header.pure.hashPrevBlock = t) →
      accepted.Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash) →
      (∀ b ∈ accepted, st.index.lookup b.header.pure.getHash = none) →
      ∃ st' t' e', validateChain Script.coreVerifier true options.checkMerkle options.time false position st
          accepted = .ok st' ∧ AnchorRel st' final t' e'
  | [], run, final, accepted, st, t, e, position, hr, h, _, _, _ => by
    simp only [adapterRun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st, t, e, rfl, hr⟩
  | bs :: rest, run, final, accepted, st, t, e, position, hr, h, hfirst, hnodup, hfresh => by
    unfold adapterRun at h
    cases hstep : validateStep options run bs none hook with
    | error f => rw [hstep] at h; cases h
    | ok next =>
      rw [hstep] at h
      dsimp only at h
      by_cases hacc : next.view.length = run.view.length + 1
      · obtain ⟨b, hd, htip, hchain⟩ := validateStep_accepted_anchor hr hpow hstep hacc
        have hone : decodedBlocks options [bs] = [b] := by simp [decodedBlocks, hd]
        have hfirst' : run.tip = none → b.header.pure.hashPrevBlock = t := fun hn =>
          hfirst hn b (by rw [List.take_succ_cons, List.take_zero, hone]; exact List.mem_singleton_self b)
        simp only [hacc, ↓reduceIte, hone] at h
        split at h
        · cases h
          obtain ⟨st1, e1, hst1, hr1⟩ := hchain hfirst' (hfresh b (List.mem_singleton_self b))
          exact ⟨st1, _, e1, by simp [validateChain, hst1], hr1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.singleton_append] at hnodup hfresh
            obtain ⟨st1, e1, hst1, hr1⟩ := hchain hfirst' (hfresh b (List.mem_cons_self ..))
            have hindex := (validateChainStep_ok_index hst1).1
            obtain ⟨st', t', e', hst', hr'⟩ := adapterRun_validateChain_of_anchor hpow (position + 1) hr1 hrest
              (fun hn => by rw [htip] at hn; cases hn)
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
            exact ⟨st', t', e', by simp [validateChain, hst1, hst'], hr'⟩
      · obtain ⟨b, hd, _, htip, hrel⟩ := validateStep_not_accepted_anchor hr hstep hacc
        have hone : decodedBlocks options [bs] = [b] := by simp [decodedBlocks, hd]
        have hr1 := hrel fun hn =>
          hfirst hn b (by rw [List.take_succ_cons, List.take_zero, hone]; exact List.mem_singleton_self b)
        simp only [hacc, ↓reduceIte] at h
        split at h
        · cases h
          exact ⟨st, t, e, rfl, hr1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.nil_append] at hnodup hfresh
            exact adapterRun_validateChain_of_anchor hpow position hr1 hrest
              (fun hn => absurd hn htip) hnodup hfresh

/--
The corollary of Theorem P from a supplied start, up to the first block that the adapter does not accept.

Take a state `st` and a run `run` that `AnchorRel` relates, with the tip `t`, and `check_pow` true.
Take a run of the adapter from `run` over the byte strings `pre` that accepted every block, and let it end with the run `mid`.
Then `validateChain` accepts the blocks of `pre` from `st`.
Take one more step, on the byte string `bs`, that returns a run without a new view entry.
Then the step read a block `b`, and `validateChain` on the blocks of `pre` and then `b` returns an error at the position of `b`.

The hypotheses on the first block and on the hashes are those of `adapterRun_validateChain_of_anchor`, for the blocks of `pre`.
With an empty `pre` they say nothing, so the statement then has no hypothesis on a block.
`validateChain` then returns an error for the first block that the adapter does not accept, whatever its predecessor is.
The error need not be the error of the adapter.
-/
@[theorem_tag property]
theorem adapterRun_first_rejection_anchor {options : ValidateOptions} {hook : Option BlockHook}
    {pre : List (List UInt8)} {bs : List UInt8} {run mid run' : ValidateRun} {accepted : List Block}
    {st : ChainState} {t : Hash256} {e : IndexEntry} (hpow : options.checkPow = true)
    (hr : AnchorRel st run t e)
    (h : adapterRun options hook run pre = .ok (mid, accepted)) (hall : accepted.length = pre.length)
    (hstep : validateStep options mid bs none hook = .ok run')
    (hrej : run'.view.length ≠ mid.view.length + 1)
    (hfirst : run.tip = none → ∀ b ∈ decodedBlocks options (pre.take 1), b.header.pure.hashPrevBlock = t)
    (hnodup : (decodedBlocks options pre).Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash))
    (hfresh : ∀ b ∈ decodedBlocks options pre, st.index.lookup b.header.pure.getHash = none) :
    (∃ st' t' e', validateChain Script.coreVerifier true options.checkMerkle options.time false 0 st
        (decodedBlocks options pre) = .ok st' ∧ AnchorRel st' mid t' e') ∧
      ∃ b err, Block.decodeComplete options.mode bs = .ok b ∧
        validateChain Script.coreVerifier true options.checkMerkle options.time false 0 st
          (decodedBlocks options pre ++ [b]) = .error (pre.length, err) := by
  have heq := adapterRun_all_accepted h hall
  obtain ⟨st', t', e', hst, hr'⟩ := adapterRun_validateChain_of_anchor hpow 0 hr h hfirst
    (by rw [heq]; exact hnodup) (by rw [heq]; exact hfresh)
  rw [heq] at hst
  obtain ⟨b, hd, ⟨err, he⟩, _⟩ := validateStep_not_accepted_anchor hr' hstep hrej
  rw [hpow] at he
  refine ⟨⟨st', t', e', hst, hr'⟩, b, err, hd, ?_⟩
  have := validateChain_append_error hst he
  rw [this, ← heq, hall]
  simp

/-! ## An index from linked headers -/

/--
The index of an anchor and of headers above it.
The anchor has the pure header `anchor`, the height `base`, the chain work `work` and no predecessor.
`addToBlockIndex` adds each header of `above`, oldest first.
-/
def anchorIndex (anchor : PureBlockHeader) (base : Nat) (work : ArithUint256) (above : List PureBlockHeader) :
    HeaderIndex :=
  above.foldl addToBlockIndex
    ((⟨[], []⟩ : HeaderIndex).insert anchor.getHash ⟨anchor, base, none, false, false, false, work⟩)

/-- The view of headers above an entry at `height`, newest first, before the view `view` of that entry. -/
def extendView : Nat → List BlockIndex → List PureBlockHeader → List BlockIndex
  | _, view, [] => view
  | height, view, header :: rest =>
    extendView (height + 1) (⟨height + 1, header.nTime, header.nBits⟩ :: view) rest

/-- The hash of the last header of a list, or `t` for the empty list. -/
def lastHash : Hash256 → List PureBlockHeader → Hash256
  | t, [] => t
  | _, header :: rest => lastHash header.getHash rest

/--
The headers link from the hash `t` in order, with new hashes and no signal.
Each header names the header before it as its predecessor, and the first names `t`.
No hash is in `keys` or is the hash of an earlier header, and no version signals a deployment.
A caller can compute each of these conditions on the headers.
-/
def LinkedFresh : Hash256 → List Hash256 → List PureBlockHeader → Prop
  | _, _, [] => True
  | t, keys, header :: rest =>
    header.hashPrevBlock = t ∧ header.getHash ∉ keys ∧
      (∀ dep, versionBitsCondition dep header.nVersion = false) ∧
      LinkedFresh header.getHash (header.getHash :: keys) rest

/--
What `AnchorRel` needs of an index, for the tip `t` with the entry `e`.
The index is well formed, with no failure flag and no signalling version, and the whole chain of `e` is `view`.
Each key of the index is in `keys`.
-/
structure AnchorIndex (index : HeaderIndex) (t : Hash256) (e : IndexEntry) (view : List BlockIndex)
    (keys : List Hash256) : Prop where
  /-- The index has `e` under `t`. -/
  entry : index.lookup t = some e
  /-- The index is well formed. -/
  wf : WellFormed .mainnet index
  /-- No entry has a version that signals a deployment. -/
  quiet : QuietVersions index
  /-- The failed list is empty. -/
  noFailed : index.failedBlocks = []
  /-- No entry has a failure flag. -/
  noFlags : ∀ key entry, index.lookup key = some entry → entry.failedValid = false ∧ entry.failedChild = false
  /-- The whole chain of `e` is `view`. -/
  chain : ancestorChain index e = view
  /-- Each key of the index is in `keys`. -/
  keys : ∀ key entry, index.lookup key = some entry → key ∈ keys

/-- The index of one anchor above height 0, with a version that does not signal, meets `AnchorIndex`. -/
theorem anchorIndex_single (anchor : PureBlockHeader) (base : Nat) (work : ArithUint256) (hbase : 0 < base)
    (hbound : base < 2147483647) (hquiet : ∀ dep, versionBitsCondition dep anchor.nVersion = false) :
    AnchorIndex (anchorIndex anchor base work []) anchor.getHash ⟨anchor, base, none, false, false, false, work⟩
      [⟨base, anchor.nTime, anchor.nBits⟩] [anchor.getHash] := by
  have hlook : ∀ key entry, (anchorIndex anchor base work []).lookup key = some entry →
      key = anchor.getHash ∧ entry = ⟨anchor, base, none, false, false, false, work⟩ := by
    intro key entry hl
    simp only [anchorIndex, List.foldl_nil] at hl
    rw [HeaderIndex.lookup_insert] at hl
    split at hl
    · rename_i hk
      cases hl
      exact ⟨hk, rfl⟩
    · cases hl
  refine ⟨HeaderIndex.lookup_insert_self _ _ _, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact wellFormed_insert _ (wellFormed_emptyIndex .mainnet) _ _ rfl rfl (fun prev hp => by cases hp)
      (fun _ hz => by simp only at hz; omega) hbound
  · intro key entry hl dep
    obtain ⟨_, rfl⟩ := hlook key entry hl
    exact hquiet dep
  · intro key entry hl
    obtain ⟨_, rfl⟩ := hlook key entry hl
    exact ⟨rfl, rfl⟩
  · simp [ancestorChain, ancestorWalk, IndexEntry.toBlockIndex]
  · intro key entry hl
    obtain ⟨rfl, _⟩ := hlook key entry hl
    exact List.mem_singleton_self _

/-- `addToBlockIndex` of a header that names the tip, with a new hash and no signal, keeps `AnchorIndex`. The new entry is the tip. -/
theorem AnchorIndex.add {index : HeaderIndex} {t : Hash256} {e : IndexEntry} {view : List BlockIndex}
    {keys : List Hash256} (h : AnchorIndex index t e view keys) (header : PureBlockHeader)
    (hlink : header.hashPrevBlock = t) (hnew : header.getHash ∉ keys)
    (hquiet : ∀ dep, versionBitsCondition dep header.nVersion = false) (hbound : e.height + 1 < 2147483647) :
    AnchorIndex (addToBlockIndex index header) header.getHash
      ⟨header, e.height + 1, some header.hashPrevBlock, false, false, false, e.chainWork + blockProof header.nBits⟩
      (⟨e.height + 1, header.nTime, header.nBits⟩ :: view) (header.getHash :: keys) := by
  have hfresh : index.lookup header.getHash = none := by
    cases hl : index.lookup header.getHash with
    | none => rfl
    | some x => exact absurd (h.keys _ x hl) hnew
  have hle : index.lookup header.hashPrevBlock = some e := by rw [hlink]; exact h.entry
  rw [addToBlockIndex_of_unknown (index := index) header e hfresh hle]
  refine ⟨HeaderIndex.lookup_insert_self _ _ _, ?_, ?_, h.noFailed, ?_, ?_, ?_⟩
  · exact wellFormed_insert _ h.wf _ _ hfresh rfl
      (fun prev hp => by cases hp; exact ⟨rfl, e, hle, rfl⟩) (fun hp => by cases hp) hbound
  · intro key entry hl dep
    rw [HeaderIndex.lookup_insert] at hl
    split at hl
    · cases hl
      exact hquiet dep
    · exact h.quiet key entry hl dep
  · intro key entry hl
    rw [HeaderIndex.lookup_insert] at hl
    split at hl
    · cases hl
      exact ⟨rfl, rfl⟩
    · exact h.noFlags key entry hl
  · rw [ancestorChain_insert_child h.wf _ hfresh hle rfl rfl, h.chain]
    rfl
  · intro key entry hl
    rw [HeaderIndex.lookup_insert] at hl
    split at hl
    · rename_i hk
      rw [hk]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h.keys key entry hl)

/-- `AnchorIndex` after the headers `above`, which link from the tip with new hashes and no signal. -/
theorem AnchorIndex.extend :
    ∀ (above : List PureBlockHeader) {index : HeaderIndex} {t : Hash256} {e : IndexEntry}
      {view : List BlockIndex} {keys : List Hash256}, AnchorIndex index t e view keys →
      LinkedFresh t keys above → e.height + above.length < 2147483647 →
      ∃ e' keys', AnchorIndex (above.foldl addToBlockIndex index) (lastHash t above) e'
          (extendView e.height view above) keys' ∧ e'.height = e.height + above.length
  | [], _, _, e, _, keys, h, _, _ => ⟨e, keys, h, rfl⟩
  | header :: rest, _, _, e, _, _, h, hlinks, hbound => by
    obtain ⟨hlink, hnew, hquiet, hrest⟩ := hlinks
    simp only [List.length_cons] at hbound
    have hstep := h.add header hlink hnew hquiet (by omega)
    obtain ⟨e', keys', h', hheight⟩ := AnchorIndex.extend rest hstep hrest (by simp only; omega)
    exact ⟨e', keys', h', by simp only at hheight; rw [hheight, List.length_cons]; omega⟩

/--
The index of an anchor and of linked headers above it meets `AnchorIndex`.

Take an anchor above height 0 and headers `above` that link from its hash (`LinkedFresh`), with heights below 2,147,483,647.
Let no version signal a deployment, and let the hashes of the anchor and of the headers all differ.
Then `anchorIndex` is well formed, with no failure flag and no signalling version.
Its entry under the hash of the last header is at the height `base + above.length`, and the whole chain of that entry is `extendView` of the headers.
So a caller gets the conditions of `anchorRel_start` on the index from tests on the headers, without a run of `checkWellFormed`.
The theorem does not say that the headers are those of any chain.
-/
theorem anchorIndex_ok (anchor : PureBlockHeader) (base : Nat) (work : ArithUint256) (above : List PureBlockHeader)
    (hbase : 0 < base) (hbound : base + above.length < 2147483647)
    (hquiet : ∀ dep, versionBitsCondition dep anchor.nVersion = false)
    (hlinks : LinkedFresh anchor.getHash [anchor.getHash] above) :
    ∃ e keys, AnchorIndex (anchorIndex anchor base work above) (lastHash anchor.getHash above) e
        (extendView base [⟨base, anchor.nTime, anchor.nBits⟩] above) keys ∧ e.height = base + above.length :=
  AnchorIndex.extend above (anchorIndex_single anchor base work hbase (by omega) hquiet) hlinks hbound

/--
The relation at a supplied start whose index meets `AnchorIndex`: `anchorRel_start` with the conditions on the index from `AnchorIndex`.
`anchorIndex_ok` gives `AnchorIndex` for the index of an anchor and linked headers, so the name of this theorem is `anchorRel_of_headers`.
The view of the run is a prefix of `view`: all of it, or at least `contextualViewDepth` entries.
The other hypotheses are those of `anchorRel_start` on the coin set, the BIP34 ancestor, the tip of the run and the supplied version-bits states.
-/
theorem anchorRel_of_headers {st : ChainState} {run : ValidateRun} {t : Hash256} {e : IndexEntry}
    {view : List BlockIndex} {keys : List Hash256} (hindex : AnchorIndex st.index t e view keys)
    (htip : st.tip = some t)
    (hview : ∃ rest, view = run.view ++ rest ∧
      (rest = [] ∨ contextualViewDepth .mainnet e.toBlockIndex ≤ run.view.length))
    (hcoins : run.coins = st.coins)
    (hancestor : run.ancestor = ancestorHashAt st.index (e.height + 1) t e bip34Height)
    (hancestorSome : bip34Height ≤ e.height → run.ancestor ≠ none)
    (hrunTip : run.tip = none ∨ run.tip = some t)
    (hcsvCache : CacheNotLockedIn st.versionBits.csv) (hsegwitCache : CacheNotLockedIn st.versionBits.segwit)
    (hcsv : (versionBitsStateBounded csvDeployment st.index st.versionBits.csv t e).isSome = true)
    (hsegwit : (versionBitsStateBounded segwitDeployment st.index st.versionBits.segwit t e).isSome = true) :
    AnchorRel st run t e :=
  anchorRel_start htip hindex.entry hindex.wf hindex.noFailed hindex.noFlags hindex.quiet
    (by rw [hindex.chain]; exact hview) hcoins hancestor hancestorSome hrunTip hcsvCache hsegwitCache hcsv hsegwit

/-! ## The first run of a request -/

/--
The first run of a `block.validate` request.
If `validateStart` gives a first run, the run has no tip.
Its view is the entries of the argument `chain`, and its coin set is `argCoins` of the request.
Its BIP34 ancestor is a hash exactly when the view has a predecessor at `bip34Height` or above.
So a first run meets the condition of `anchorRel_start` on the tip of the run.
-/
theorem validateStart_ok_fields {fields : Args} {options : ValidateOptions} {start : ValidateRun}
    (h : validateStart fields = .ok (options, start)) :
    start.tip = none ∧
      (∃ entries versioned, arg fields "chain" = .ok (.arr entries) ∧
        entries.toList.mapM versionedEntryOfJson = .ok versioned ∧ start.view = versioned.map (·.1)) ∧
      argCoins fields = .ok start.coins ∧
      start.ancestor.isSome = (match start.view with
        | [] => false
        | prev :: _ => decide (bip34Height ≤ prev.nHeight)) := by
  unfold validateStart at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨_, rfl⟩ := h
       obtain ⟨h1, h2, h3, h4⟩ := reportVersionBits_ok ‹reportVersionBits _ _ = Except.ok _›
       simp only at h1 h2 h3 h4
       refine ⟨h4, ⟨_, _, ‹arg fields "chain" = _›, ‹List.mapM versionedEntryOfJson _ = _›, h1⟩,
         by rw [h3]; assumption, ?_⟩
       rw [h1, h2]
       simp_all)

end DogeLib.Block.Exports
