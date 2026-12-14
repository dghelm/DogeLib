module

public import DogeLib.Block.Exports.Proofs.ChainAdapter
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# The version-bits states of the adapter of `block.validate`

`runStates` (in `DogeLib.Block.Exports.Validate`) derives the CSV and SegWit states for the next block of a run.
`chainContext` derives them from the block index with `versionBitsStateBounded`.
This module proves that the two agree on a run from the genesis block with `check_pow` true.

- `runStates_eq_bounded` (Theorem A, for one call): on a state and a run that `AdapterRel` and `AdapterStatesRel` relate, the states of `runStates` are those of `versionBitsStateBounded` for the entry of the tip, with no supplied state.
- `adapterRun_states_eq_bounded` (Theorem A): the same for the run after `adapterRun` from the empty run, with the state of `validateChain` on the accepted blocks.
- `adapterRun_statesRel_of_rel`: both relations hold after a run of the adapter, so the theorem also covers each call of `runStates` of a later step, and each state that the adapter reports.

## What the theorems need and do not say

The hypotheses are those of `adapterRun_eq_validateChain`.
The theorems say nothing where `runStates` returns an error.
They say nothing about a request with a supplied `chain`, and nothing about `check_pow` false.
`DogeLib.Block.Exports.Proofs.ChainAdapterAnchor` relates the accepted blocks and the coin set for a supplied `chain`, and not these states.
On these runs the view reaches height 0, so the walk of the CSV window always reaches its base or the null boundary, and `csvWalkOrAssume` never takes the assumed state `FAILED` of a short history.
Where a supplied `chain` has a short history, the adapter takes that assumption, and these theorems do not apply.

## The proof

On these runs the index is quiet: no entry signals a deployment.
`versionBitsStateBounded` is then the full walk over the complete periods of the chain (`versionBitsStateBounded_quiet`).
`runStates` has four ways to a state, and each gives the state of that full walk:

- Below the first boundary both states are `DEFINED`.
- Below the CSV start, and for SegWit at every boundary, the shortcut at the aligned boundary is the full walk on a quiet chain (`fullWalkAt_of_shortcut`, from `versionBits_shortcut`).
- From the CSV start on, the walk of the CSV window, `csvWindowState`, goes back to a boundary below the start time, or to the null boundary below the first period. `versionBitsWalk_reset` shows that the walk over the boundaries above a real base is the full walk. Above the null boundary it is the full walk from its first boundary (`csvWindowState_quiet`).
- A cached state is the state of the full walk at its boundary, which is a field of `AdapterStatesRel`.

`median_bridge` relates the two medians: `Work.medianTimePast` on the view of the adapter, and `medianTime` on the period of the chain.
The two sort the same eleven times.
The signal counts are 0 on both sides, so the proof compares no count.
-/

@[expose] public section
namespace DogeLib.Block.Exports
open DogeLib.Exports
open DogeLib.Block
open DogeLib.Transaction
open DogeLib.Work

/-! ## The two medians -/

/-- The sorted list of a reversed list of integers is the sorted list of the list. -/
theorem mergeSort_reverse_int (l : List Int) : l.reverse.mergeSort = l.mergeSort := by
  have total : ∀ a b : Int, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have trans : ∀ a b c : Int, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at *
    omega
  refine List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true) ?_
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
    ((List.mergeSort_perm _ _).trans ((List.reverse_perm l).trans (List.mergeSort_perm _ _).symm))
  intro a b _ _ h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  omega

/-- A slice of the reversed list: the last `c` of the first `a + b` entries from the end. -/
theorem reverse_slice {α : Type} (l : List α) (a b c : Nat) (hab : a + b ≤ l.length) (hc : c ≤ b) :
    ((l.reverse.drop a).take b).drop (b - c) = ((l.drop (l.length - a - b)).take c).reverse := by
  rw [List.drop_reverse, List.take_reverse, List.drop_reverse]
  congr 1
  have h1 : (List.take (l.length - a) l).length = l.length - a := by
    rw [List.length_take]; omega
  rw [h1]
  have h2 : (List.drop (l.length - a - b) (List.take (l.length - a) l)).length = b := by
    rw [List.length_drop, h1]; omega
  rw [h2, List.drop_take, List.take_take]
  congr 1
  omega

/-- What `medianTimePast` returns: the element at the middle index of the sorted times of the first entries. -/
theorem medianTimePast_ok {view : List BlockIndex} {m : Int} (h : medianTimePast view = .ok m) :
    ∃ last rest, view = last :: rest ∧ medianTimeSpan last ≤ rest.length + 1 ∧
      m = (sortedTimes view (medianTimeSpan last)).getD (medianTimeSpan last / 2) 0 := by
  unfold medianTimePast at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i last rest _
      split at h
      · rename_i deep
        simp only [Except.ok.injEq] at h
        refine ⟨last, rest, rfl, deep, ?_⟩
        rw [← h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
      · cases h

/-- The times of the entries of a walk are the same in its two forms. -/
theorem ancestorWalk_map_nTime (index : HeaderIndex) :
    ∀ (n : Nat) (e : IndexEntry),
      (ancestorWalk index n e).map (·.nTime) = (versionWalk index n e).map (·.nTime)
  | 0, _ => rfl
  | n + 1, e => by
    simp only [ancestorWalk, versionWalk, List.map_cons, IndexEntry.toBlockIndex]
    congr 1
    cases e.prev.bind index.lookup with
    | none => rfl
    | some parent => exact ancestorWalk_map_nTime index n parent

/--
The median time past of the adapter at a period boundary is the median of that boundary in the chain.

Let the chain of `e` reach height 0, and let `(i + 1) * period` be at most its length, with a period of at least eleven blocks.
Let `X` be a view whose first eleven entries are those of the whole chain of `e` from the boundary of period `i` down, and whose first entry is at height 10 or above.
If `medianTimePast` gives `m` on `X`, then `m` is the median of `periodBoundary` at `i`.
-/
theorem median_bridge {index : HeaderIndex} {e : IndexEntry} (hr : ReachesGenesis index e) (dep : Deployment)
    (period : Nat) (hperiod : versionBitsMedianSpan ≤ period) (i : Nat)
    (hk : i * period + period ≤ e.height + 1) (X : List BlockIndex) (m : Int)
    (hX : X.take versionBitsMedianSpan =
      ((ancestorChain index e).drop (e.height + 1 - (i * period + period))).take versionBitsMedianSpan)
    (hhead : ∀ last rest, X = last :: rest → 10 ≤ last.nHeight)
    (hm : medianTimePast X = .ok m) :
    m = (periodBoundary dep period (versionChain index e) i).mtp := by
  obtain ⟨last, rest, hXeq, _, rfl⟩ := medianTimePast_ok hm
  have hspan : medianTimeSpan last = versionBitsMedianSpan := by
    have := hhead last rest hXeq
    simp only [medianTimeSpan, nMedianTimeSpan, versionBitsMedianSpan]
    omega
  have hlen : (versionWalk index (e.height + 1) e).length = e.height + 1 := hr
  have hslice := reverse_slice (versionWalk index (e.height + 1) e) (i * period) period versionBitsMedianSpan
    (by rw [hlen]; exact hk) hperiod
  rw [hlen] at hslice
  have hd : e.height + 1 - i * period - period = e.height + 1 - (i * period + period) := by omega
  rw [hd] at hslice
  simp only [periodBoundary, versionChain, hslice, medianTime, hspan, sortedTimes, hX, ancestorChain]
  have hmap : (((ancestorWalk index (e.height + 1) e).drop (e.height + 1 - (i * period + period))).take
        versionBitsMedianSpan).map BlockIndex.getBlockTime =
      ((((versionWalk index (e.height + 1) e).drop (e.height + 1 - (i * period + period))).take
        versionBitsMedianSpan).map fun x => (x.nTime.toNat : Int)) := by
    have h1 := congrArg (fun l => ((l.drop (e.height + 1 - (i * period + period))).take
      versionBitsMedianSpan).map fun (t : UInt32) => (t.toNat : Int)) (ancestorWalk_map_nTime index (e.height + 1) e)
    have hfun : BlockIndex.getBlockTime = fun x => (x.nTime.toNat : Int) := rfl
    rw [hfun]
    simpa [List.map_take, List.map_drop, Function.comp_def] using h1
  have hcount : ((((versionWalk index (e.height + 1) e).drop (e.height + 1 - (i * period + period))).take
      versionBitsMedianSpan).map fun x => (x.nTime.toNat : Int)).length = versionBitsMedianSpan := by
    simp only [List.length_map, List.length_take, List.length_drop, hlen]
    omega
  rw [hmap, List.map_reverse, mergeSort_reverse_int, List.length_mergeSort, hcount]

/-! ## The view of a run -/

/-- The entry at position `j` of a walk in a well-formed index is at the height of the first entry minus `j`. -/
theorem ancestorWalk_getElem?_height {index : HeaderIndex} (wf : WellFormed .mainnet index) :
    ∀ (n : Nat) (h : Hash256) (e : IndexEntry) (j : Nat) (x : BlockIndex), index.lookup h = some e →
      (ancestorWalk index n e)[j]? = some x → x.nHeight = e.height - j
  | 0, _, _, _, _, _, hx => by simp [ancestorWalk] at hx
  | n + 1, h, e, 0, x, _, hx => by
    simp only [ancestorWalk, List.getElem?_cons_zero, Option.some.injEq] at hx
    rw [← hx]
    rfl
  | n + 1, h, e, j + 1, x, hl, hx => by
    simp only [ancestorWalk, List.getElem?_cons_succ] at hx
    cases hp : e.prev with
    | none => simp [hp] at hx
    | some p =>
      obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink h e p hl hp
      simp only [hp, Option.bind_some, hpl] at hx
      have := ancestorWalk_getElem?_height wf n p parent j x hpl hx
      omega

/--
What `viewStates` returns on a view with a predecessor, by the place of the predecessor.
Below the first boundary both states are `DEFINED`, and the median time is 0.
Otherwise the view has the aligned boundary at height `k`, and `mtp` is its median time past.
The SegWit state is the shortcut at `mtp`. The CSV state is `DEFINED` below the CSV start, and otherwise the result of `gap` at the boundary.
-/
theorem viewStates_cons_cases {prev : BlockIndex} {rest : List BlockIndex}
    {gap : Nat → Int → Except Failure ThresholdState} {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (h : viewStates (prev :: rest) gap = .ok (height, csv, seg, mtp)) :
    (prev.nHeight + 1 < minerConfirmationWindow ∧ csv = .defined ∧ seg = .defined ∧ mtp = 0) ∨
      (¬ prev.nHeight + 1 < minerConfirmationWindow ∧
        ∃ b tail, (prev :: rest).drop ((prev.nHeight + 1) % minerConfirmationWindow) = b :: tail ∧
          b.nHeight = prev.nHeight - (prev.nHeight + 1) % minerConfirmationWindow ∧
          medianTimePast (b :: tail) = .ok mtp ∧
          versionBitsShortcut segwitDeployment mtp = some seg ∧
          ((mtp < csvDeployment.startTime ∧ csv = .defined) ∨
            (¬ mtp < csvDeployment.startTime ∧
              gap (prev.nHeight - (prev.nHeight + 1) % minerConfirmationWindow) mtp = .ok csv))) := by
  have hw : minerConfirmationWindow = 10080 := rfl
  have hto : ¬ prev.nHeight + 1 < 10080 →
      ((prev.nHeight : Int) - ((prev.nHeight : Int) + 1) % ((10080 : Nat) : Int)).toNat =
        prev.nHeight - (prev.nHeight + 1) % 10080 := by
    intro hge
    omega
  have hdrop : ¬ prev.nHeight + 1 < 10080 →
      prev.nHeight - (prev.nHeight - (prev.nHeight + 1) % 10080) = (prev.nHeight + 1) % 10080 := by
    intro hge
    omega
  unfold viewStates at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hw,
    versionBitsStateFromBoundary] at h
  by_cases hsmall : prev.nHeight + 1 < 10080
  · left
    have hneg : (prev.nHeight : Int) - ((prev.nHeight : Int) + 1) % ((10080 : Nat) : Int) < 0 := by omega
    simp only [hneg, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨_, rfl, rfl, rfl⟩ := h
         exact ⟨hsmall, rfl, rfl, rfl⟩)
  · right
    have hneg : ¬ (prev.nHeight : Int) - ((prev.nHeight : Int) + 1) % ((10080 : Nat) : Int) < 0 := by omega
    simp only [hneg, ↓reduceIte, hto hsmall, hdrop hsmall] at h
    refine ⟨hsmall, ?_⟩
    rw [hw]
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨_, rfl, rfl, rfl⟩ := h
         exact ⟨_, _, ‹List.drop _ _ = _ :: _›, ‹_ = prev.nHeight - _›,
           by rw [← ‹List.drop _ _ = _ :: _›]; assumption,
           ‹versionBitsShortcut segwitDeployment _ = some _›,
           Or.inl ⟨‹_ < csvDeployment.startTime›, rfl⟩⟩)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨_, rfl, rfl, rfl⟩ := h
         exact ⟨_, _, ‹List.drop _ _ = _ :: _›, ‹_ = prev.nHeight - _›,
           by rw [← ‹List.drop _ _ = _ :: _›]; assumption,
           ‹versionBitsShortcut segwitDeployment _ = some _›,
           Or.inr ⟨‹¬ _ < csvDeployment.startTime›, ‹gap _ _ = Except.ok _›⟩⟩)

/-! ## The full walk on a quiet index -/

/-- The chain of an entry of a well-formed quiet index reaches height 0, and no entry of it signals. -/
theorem versionChain_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) :
    ReachesGenesis index e ∧
      ∀ x ∈ versionChain index e, ∀ dep, versionBitsCondition dep x.nVersion = false := by
  obtain ⟨hlen, hmem⟩ := versionWalk_quiet wf hq e.height t e hl rfl
  exact ⟨hlen, fun x hx => hmem x (List.mem_reverse.mp hx)⟩

/-- On a quiet chain, each period boundary has the signal count 0. -/
theorem periodBoundary_count_zero (dep : Deployment) (period : Nat) (chain : List VbEntry)
    (hquiet : ∀ x ∈ chain, versionBitsCondition dep x.nVersion = false) (i : Nat) :
    (periodBoundary dep period chain i).conditionCount = 0 := by
  simp only [periodBoundary, signalCount, List.countP_eq_zero]
  intro x hx
  rw [hquiet x (List.drop_subset _ _ (List.take_subset _ _ hx))]
  exact Bool.false_ne_true

/--
On a quiet chain, the shortcut at the last boundary gives the state of the full walk.
The chain has at least `i + 1` periods, and `s` is the shortcut at the median time of the boundary of period `i`.
-/
theorem fullWalkAt_of_shortcut (dep : Deployment) (chain : List VbEntry)
    (hquiet : ∀ x ∈ chain, versionBitsCondition dep x.nVersion = false) (i : Nat)
    (hlen : (i + 1) * minerConfirmationWindow ≤ chain.length) {s : ThresholdState}
    (hs : versionBitsShortcut dep (periodBoundary dep minerConfirmationWindow chain i).mtp = some s) :
    fullWalkAt dep ruleChangeActivationThreshold minerConfirmationWindow chain (i + 1) = s := by
  have hp : 0 < minerConfirmationWindow := by decide
  have hi : i * minerConfirmationWindow ≤ chain.length := by
    rw [Nat.succ_mul] at hlen
    omega
  rw [fullWalkAt, chainBoundaries_take_succ dep _ hp chain i hlen]
  refine versionBits_shortcut dep ruleChangeActivationThreshold (by decide) _ _ s ?_ hs
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rw [chainBoundaries_take dep _ hp chain i hi] at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact periodBoundary_count_zero dep _ chain hquiet j
  · rw [List.mem_singleton.mp hx]
    exact periodBoundary_count_zero dep _ chain hquiet i

/-- The state of `chainContext` for an entry of a well-formed quiet index, with no supplied state: the full walk over the complete periods of its chain. -/
theorem versionBitsStateBounded_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (hq : QuietIndex index) (dep : Deployment) {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) :
    versionBitsStateBounded dep index [] t e =
      some (fullWalkAt dep ruleChangeActivationThreshold minerConfirmationWindow (versionChain index e)
        ((e.height + 1) / minerConfirmationWindow)) := by
  rw [versionBitsStateBounded_eq_full_of_rooted wf hq.rooted dep hl,
    versionBitsStateInIndex_eq_fullWalkAt dep (versionChain_quiet wf hq hl).1]

/--
The states of `viewStates` on the whole chain of an entry of a quiet index.
The SegWit state is the state of the full walk.
The CSV state is the state of the full walk, `DEFINED` below the CSV start. Or the median time of the aligned boundary is at or after the start, and the state is the result of `gap` at that boundary.
In the second case the median time that `gap` gets is the median of the last boundary of the chain.
-/
theorem viewStates_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e)
    {gap : Nat → Int → Except Failure ThresholdState} {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (h : viewStates (ancestorChain index e) gap = .ok (height, csv, seg, mtp)) :
    seg = fullWalkAt segwitDeployment ruleChangeActivationThreshold minerConfirmationWindow
        (versionChain index e) ((e.height + 1) / minerConfirmationWindow) ∧
      ((csv = fullWalkAt csvDeployment ruleChangeActivationThreshold minerConfirmationWindow
          (versionChain index e) ((e.height + 1) / minerConfirmationWindow) ∧
          mtp < csvDeployment.startTime) ∨
        (¬ e.height + 1 < minerConfirmationWindow ∧ ¬ mtp < csvDeployment.startTime ∧
          mtp = (periodBoundary csvDeployment minerConfirmationWindow (versionChain index e)
            ((e.height + 1) / minerConfirmationWindow - 1)).mtp ∧
          gap (e.height - (e.height + 1) % minerConfirmationWindow) mtp = .ok csv)) := by
  obtain ⟨hr, hquiet⟩ := versionChain_quiet wf hq hl
  have hw : minerConfirmationWindow = 10080 := rfl
  obtain ⟨tail, hview⟩ := ancestorChain_cons index e
  rw [hview] at h
  have hprev : e.toBlockIndex.nHeight = e.height := rfl
  rcases viewStates_cons_cases h with ⟨hsmall, rfl, rfl, rfl⟩ | ⟨hbig, b, tail', hd, hb, hmed, hseg, hcsv⟩
  · rw [hprev] at hsmall
    have hdiv : (e.height + 1) / minerConfirmationWindow = 0 := Nat.div_eq_of_lt hsmall
    rw [hdiv, fullWalkAt_zero, fullWalkAt_zero]
    exact ⟨rfl, Or.inl ⟨rfl, by decide⟩⟩
  · rw [hprev] at hbig hb hd hcsv
    rw [← hview] at hd
    have hbig' : ¬ e.height + 1 < 10080 := hbig
    obtain ⟨i, hi⟩ : ∃ i, (e.height + 1) / minerConfirmationWindow = i + 1 :=
      ⟨(e.height + 1) / minerConfirmationWindow - 1, by rw [hw]; omega⟩
    have hlen := versionChain_length hr
    have hik : i * minerConfirmationWindow + minerConfirmationWindow ≤ e.height + 1 := by
      rw [hw] at hi ⊢
      omega
    have hmod : e.height + 1 - (i * minerConfirmationWindow + minerConfirmationWindow) =
        (e.height + 1) % minerConfirmationWindow := by
      rw [hw] at hi ⊢
      omega
    have hbridge : ∀ dep, mtp = (periodBoundary dep minerConfirmationWindow (versionChain index e) i).mtp := by
      intro dep
      refine median_bridge hr dep minerConfirmationWindow (by decide) i hik (b :: tail') mtp ?_ ?_ hmed
      · rw [hmod, hd]
      · intro last rest hlast
        cases hlast
        rw [hb, hw]
        omega
    have hlenw : (i + 1) * minerConfirmationWindow ≤ (versionChain index e).length := by
      rw [hlen, Nat.succ_mul]
      exact hik
    refine ⟨?_, ?_⟩
    · rw [hi]
      exact (fullWalkAt_of_shortcut segwitDeployment _ (fun x hx => hquiet x hx _) i hlenw
        (by rw [← hbridge]; exact hseg)).symm
    · rcases hcsv with ⟨hlt, rfl⟩ | ⟨hnone, hgap⟩
      · left
        rw [hi]
        have hcsv : versionBitsShortcut csvDeployment mtp = some .defined := by
          simp [versionBitsShortcut, hlt]
        exact ⟨(fullWalkAt_of_shortcut csvDeployment _ (fun x hx => hquiet x hx _) i hlenw
          (by rw [← hbridge]; exact hcsv)).symm, hlt⟩
      · right
        refine ⟨hbig, hnone, ?_, hgap⟩
        rw [hi, Nat.add_sub_cancel]
        exact hbridge csvDeployment

/-! ## The walk of the CSV window -/

/-- The median time past at a height of the view of `csvWindowState`: its own function `mtpAt`, as a definition. -/
def csvMtpAt (view : Array BlockIndex) (top : Nat) (h : Nat) : Except Failure (Option Int) := do
  if h < (top + 1 - view.size) + min 10 h || top < h then return none
  match Work.medianTimePast (view.extract (top - h) (top - h + 11)).toList with
  | .ok m => pure (some m)
  | .error _ => throw shortWindowError

/-- What `csvMtpAt` returns on a view that is a list, when it gives a median: the median time past of the eleven entries from that height down. -/
theorem csvMtpAt_ok {view : List BlockIndex} {top h : Nat} {m : Int}
    (hm : csvMtpAt view.toArray top h = .ok (some m)) :
    h ≤ top ∧ medianTimePast ((view.drop (top - h)).take 11) = .ok m := by
  unfold csvMtpAt at hm
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    List.extract_toArray, List.extract_eq_take_drop] at hm
  split at hm
  · simp at hm
  · rename_i hcond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hcond
    split at hm
    · rename_i m' hmed
      simp only [Except.ok.injEq, Option.some.injEq] at hm
      subst hm
      have h11 : top - h + 11 - (top - h) = 11 := by omega
      rw [h11] at hmed
      exact ⟨hcond.2, hmed⟩
    · cases hm

/--
What `csvBackwardWalk` returns when it finds a base.
`first` is the height of the lowest boundary above the base, and the walk passed `n` boundaries, from `first` to the start height `k`, one period apart.
The result holds, before the entries of `acc`, one pair for each of them, oldest first: its height and its median time, which is not below the start time.
The base is a boundary one period below `first` whose median time is below the start time, or Core's null boundary, and then `first` is below one period and `n` is positive.
-/
theorem csvBackwardWalk_spec (mtpAt : Nat → Except Failure (Option Int)) :
    ∀ (fuel k : Nat) (acc : List (Nat × Int)) (base : CsvBase) (above : List (Nat × Int)),
      csvBackwardWalk mtpAt fuel k acc = .ok (some (base, above)) →
      ∃ (first n : Nat) (news : List (Nat × Int)), above = news ++ acc ∧
        k + minerConfirmationWindow = first + n * minerConfirmationWindow ∧ news.length = n ∧
        ((∃ b, base = .boundary b ∧ first = b + minerConfirmationWindow ∧
            ∃ m0, mtpAt b = .ok (some m0) ∧ m0 < csvDeployment.startTime) ∨
          (base = .genesis ∧ first < minerConfirmationWindow ∧ 0 < n)) ∧
        ∀ t, t < n → ∃ m, news[t]? = some (first + t * minerConfirmationWindow, m) ∧
          mtpAt (first + t * minerConfirmationWindow) = .ok (some m) ∧ ¬ m < csvDeployment.startTime
  | 0, _, _, _, _, h => by simp [csvBackwardWalk, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, k, acc, base, above, h => by
    rw [csvBackwardWalk] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hm : mtpAt k with
    | error f => rw [hm] at h; cases h
    | ok mo =>
      rw [hm] at h
      dsimp only at h
      cases mo with
      | none => simp at h
      | some m =>
        dsimp only at h
        by_cases hlt : m < csvDeployment.startTime
        · simp only [hlt, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨k + minerConfirmationWindow, 0, [], rfl, by simp, rfl,
            Or.inl ⟨k, rfl, rfl, m, hm, hlt⟩, fun t ht => by omega⟩
        · simp only [hlt, ↓reduceIte] at h
          by_cases hk : k < minerConfirmationWindow
          · simp only [hk, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨k, 1, [(k, m)], rfl, by simp, rfl, Or.inr ⟨rfl, hk, by decide⟩, ?_⟩
            intro t ht
            have : t = 0 := by omega
            subst this
            exact ⟨m, by simp, by simpa using hm, hlt⟩
          · simp only [hk, ↓reduceIte] at h
            obtain ⟨first, n, news, rfl, hkn, hlen, hbase, hall⟩ :=
              csvBackwardWalk_spec mtpAt fuel (k - minerConfirmationWindow) ((k, m) :: acc) base above h
            have hsub : k - minerConfirmationWindow + minerConfirmationWindow = k :=
              Nat.sub_add_cancel (Nat.le_of_not_lt hk)
            have hkeq : k = first + n * minerConfirmationWindow := by rw [← hsub]; exact hkn
            refine ⟨first, n + 1, news ++ [(k, m)], by simp, by rw [Nat.succ_mul]; omega, by simp [hlen], ?_, ?_⟩
            · rcases hbase with hb | ⟨hg, hf, _⟩
              · exact Or.inl hb
              · exact Or.inr ⟨hg, hf, by omega⟩
            · intro t ht
              by_cases htn : t < n
              · obtain ⟨m', h1, h2, h3⟩ := hall t htn
                refine ⟨m', ?_, h2, h3⟩
                rw [List.getElem?_append_left (by omega), h1]
              · have : t = n := by omega
                subst this
                refine ⟨m, ?_, by rw [← hkeq]; exact hm, hlt⟩
                rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, ← hkeq]
                rfl

/-- The periods of a list of boundaries: the first `i`, then the boundary `i`, then the `n` after it. -/
theorem map_range_split {α : Type} (f : Nat → α) (i : Nat) :
    ∀ n, (List.range (i + 1 + n)).map f =
      (List.range i).map f ++ f i :: (List.range n).map (fun t => f (i + 1 + t))
  | 0 => by simp [List.range_succ]
  | n + 1 => by
    rw [← Nat.add_assoc, List.range_succ, List.map_append, map_range_split f i n, List.range_succ]
    simp

/-- Whether the version at the position `offset + i` of the versions of a run signals CSV, as `csvWindowState` tests it. An entry without a version does not signal. -/
def windowSignals (versions : Array (Option UInt32)) (offset i : Nat) : Bool :=
  match versions[offset + i]? with
  | some (some v) => versionBitsCondition csvDeployment v
  | _ => false

/-- A state that `csvWindowState` returns is the walk over the boundaries of its backward walk, each with its count of signalling versions. -/
theorem csvWindowState_ok {view : Array BlockIndex} {versions : Array (Option UInt32)} {top aligned : Nat}
    {s : ThresholdState} (h : csvWindowState view versions top aligned = .ok (some s)) :
    ∃ base above, csvBackwardWalk (csvMtpAt view top) (aligned / minerConfirmationWindow + 1) aligned []
        = .ok (some (base, above)) ∧
      s = csvWindowFold versions top above := by
  unfold csvWindowState at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i v hwalk
    split at h
    · injection h with h'
      cases h'
    · rename_i base above
      split at h
      · injection h with h'
        injection h' with h''
        exact ⟨base, above, hwalk, h''.symm⟩
      · cases h

/-- `csvWindowFold` with the count of each period written with `windowSignals`. -/
theorem csvWindowFold_eq (versions : Array (Option UInt32)) (top : Nat) (above : List (Nat × Int)) :
    csvWindowFold versions top above =
      versionBitsWalk csvDeployment ruleChangeActivationThreshold (above.map fun (x : Nat × Int) =>
        (⟨x.2, (List.range minerConfirmationWindow).countP (windowSignals versions (top - x.1))⟩ :
          PeriodBoundary)) := rfl

/-- The median time that `csvMtpAt` gives at a period boundary of the whole chain of an entry is the median of that boundary in the chain. -/
theorem csvMtpAt_bridge {index : HeaderIndex} (wf : WellFormed .mainnet index) {t : Hash256} {e : IndexEntry}
    (hl : index.lookup t = some e) (hr : ReachesGenesis index e) (dep : Deployment) (i : Nat)
    (hik : i * minerConfirmationWindow + minerConfirmationWindow ≤ e.height + 1) {m : Int}
    (hm : csvMtpAt (ancestorChain index e).toArray e.height
      (i * minerConfirmationWindow + minerConfirmationWindow - 1) = .ok (some m)) :
    m = (periodBoundary dep minerConfirmationWindow (versionChain index e) i).mtp := by
  have hw : minerConfirmationWindow = 10080 := rfl
  obtain ⟨_, hmed⟩ := csvMtpAt_ok hm
  have hd : e.height - (i * minerConfirmationWindow + minerConfirmationWindow - 1) =
      e.height + 1 - (i * minerConfirmationWindow + minerConfirmationWindow) := by
    rw [hw] at hik ⊢
    omega
  rw [hd] at hmed
  refine median_bridge hr dep minerConfirmationWindow (by decide) i hik _ m ?_ ?_ hmed
  · rw [List.take_take]
    rfl
  · intro last rest hlast
    have h0 : (((ancestorChain index e).drop (e.height + 1 -
        (i * minerConfirmationWindow + minerConfirmationWindow))).take 11)[0]? = some last := by
      rw [hlast]
      rfl
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero] at h0
    have := ancestorWalk_getElem?_height wf (e.height + 1) t e _ last hl h0
    rw [this]
    have hW : 10 < minerConfirmationWindow := by decide
    omega

set_option maxRecDepth 20000 in
/--
On a quiet index, the boundaries that the backward walk of `csvWindowState` passed on the whole chain of an entry, each with its count, are the period boundaries of the chain from period `p0` on.
-/
theorem windowBoundaries_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) (versions : List (Option UInt32))
    (hv : ∀ v, some v ∈ versions → versionBitsCondition csvDeployment v = false)
    (p0 n : Nat) (news : List (Nat × Int)) (hn : news.length = n)
    (hperiods : ∀ j, j < p0 + n → j * minerConfirmationWindow + minerConfirmationWindow ≤ e.height + 1)
    (hall : ∀ t, t < n → ∃ m, news[t]? = some ((p0 + t) * minerConfirmationWindow + minerConfirmationWindow - 1, m) ∧
      csvMtpAt (ancestorChain index e).toArray e.height
        ((p0 + t) * minerConfirmationWindow + minerConfirmationWindow - 1) = .ok (some m)) :
    (news.map fun (x : Nat × Int) =>
      (⟨x.2, (List.range minerConfirmationWindow).countP
        (windowSignals versions.toArray (e.height - x.1))⟩ : PeriodBoundary)) =
      (List.range n).map fun t =>
        periodBoundary csvDeployment minerConfirmationWindow (versionChain index e) (p0 + t) := by
  obtain ⟨hr, hquiet⟩ := versionChain_quiet wf hq hl
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · obtain ⟨m, h1, h2⟩ := hall j hj
    have hmtp := csvMtpAt_bridge wf hl hr csvDeployment (p0 + j) (hperiods _ (by omega)) h2
    have hcount := periodBoundary_count_zero csvDeployment minerConfirmationWindow (versionChain index e)
      (fun x hx => hquiet x hx _) (p0 + j)
    rw [List.getElem?_map, h1, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.some.injEq]
    have hzero : (List.range minerConfirmationWindow).countP (windowSignals versions.toArray
        (e.height - ((p0 + j) * minerConfirmationWindow + minerConfirmationWindow - 1))) = 0 := by
      rw [List.countP_eq_zero]
      intro a _
      unfold windowSignals
      split
      · rename_i v heq
        have hmem : some v ∈ versions := List.mem_of_getElem? (by simpa using heq)
        rw [hv v hmem]
        exact Bool.false_ne_true
      · exact Bool.false_ne_true
    rw [hzero, hmtp]
    cases hpb : periodBoundary csvDeployment minerConfirmationWindow (versionChain index e) (p0 + j)
    rw [hpb] at hcount
    simp only at hcount
    rw [hcount]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/--
On a quiet index, a state that `csvWindowState` gives at the aligned boundary of the whole chain of an entry is the state of the full walk.
`versions` are the versions of the run, none of which signals CSV.
The predecessor is at or above the first boundary.
The base of the walk is a boundary below the CSV start, or Core's null boundary below the first period.
-/
theorem csvWindowState_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) (versions : List (Option UInt32))
    (hv : ∀ v, some v ∈ versions → versionBitsCondition csvDeployment v = false)
    (hbig : ¬ e.height + 1 < minerConfirmationWindow) {s : ThresholdState}
    (h : csvWindowState (ancestorChain index e).toArray versions.toArray e.height
      (e.height - (e.height + 1) % minerConfirmationWindow) = .ok (some s)) :
    s = fullWalkAt csvDeployment ruleChangeActivationThreshold minerConfirmationWindow
      (versionChain index e) ((e.height + 1) / minerConfirmationWindow) := by
  obtain ⟨hr, _⟩ := versionChain_quiet wf hq hl
  have hw : minerConfirmationWindow = 10080 := rfl
  have hbig' : ¬ e.height + 1 < 10080 := hbig
  have hlen := versionChain_length hr
  obtain ⟨base, above, hwalk, rfl⟩ := csvWindowState_ok h
  obtain ⟨first, n, news, rfl, hk, hnews, hbase, hall⟩ := csvBackwardWalk_spec _ _ _ _ _ _ hwalk
  rw [List.append_nil, csvWindowFold_eq]
  rcases hbase with ⟨b, -, hfirst, m0, hm0, hlt0⟩ | ⟨-, hfirst, hn⟩
  · -- The base is the boundary of period `i0`, and the chain has `i0 + 1 + n` periods.
    obtain ⟨i0, hbase⟩ : ∃ i0, b = i0 * minerConfirmationWindow + minerConfirmationWindow - 1 :=
      ⟨(e.height + 1) / minerConfirmationWindow - n - 1, by rw [hw] at hk hfirst ⊢; omega⟩
    have hq' : (e.height + 1) / minerConfirmationWindow = i0 + 1 + n := by
      rw [hw] at hk hbase hfirst ⊢
      omega
    have hperiods : ∀ j, j < i0 + 1 + n →
        j * minerConfirmationWindow + minerConfirmationWindow ≤ e.height + 1 := by
      intro j hj
      rw [hw] at hq' ⊢
      omega
    have hbase0 : (periodBoundary csvDeployment minerConfirmationWindow (versionChain index e) i0).mtp
        < csvDeployment.startTime := by
      rw [hbase] at hm0
      rw [← csvMtpAt_bridge wf hl hr csvDeployment i0 (hperiods i0 (by omega)) hm0]
      exact hlt0
    have hlist := windowBoundaries_quiet wf hq hl versions hv (i0 + 1) n news hnews
      (fun j hj => hperiods j hj) (fun j hj => by
        obtain ⟨m, h1, h2, _⟩ := hall j hj
        have hheight : first + j * minerConfirmationWindow =
            (i0 + 1 + j) * minerConfirmationWindow + minerConfirmationWindow - 1 := by
          rw [hfirst, hbase, hw]
          omega
        rw [hheight] at h1 h2
        exact ⟨m, h1, h2⟩)
    rw [hlist, fullWalkAt, hq',
      chainBoundaries_take csvDeployment _ (by decide) _ _ (by
        rw [hlen, ← hq']
        exact Nat.div_mul_le_self _ _),
      map_range_split, versionBitsWalk_reset csvDeployment _ _ _ _ hbase0]
  · -- Core's null boundary: the walk passed every boundary of the chain.
    have hf : first = minerConfirmationWindow - 1 := by
      rw [hw] at hk hfirst ⊢
      omega
    have hq' : (e.height + 1) / minerConfirmationWindow = n := by
      rw [hw] at hk hf ⊢
      omega
    have hperiods : ∀ j, j < 0 + n →
        j * minerConfirmationWindow + minerConfirmationWindow ≤ e.height + 1 := by
      intro j hj
      rw [hw] at hq' ⊢
      omega
    have hlist := windowBoundaries_quiet wf hq hl versions hv 0 n news hnews hperiods (fun j hj => by
        obtain ⟨m, h1, h2, _⟩ := hall j hj
        have hheight : first + j * minerConfirmationWindow =
            (0 + j) * minerConfirmationWindow + minerConfirmationWindow - 1 := by
          rw [hf, hw]
          omega
        rw [hheight] at h1 h2
        exact ⟨m, h1, h2⟩)
    rw [hlist, fullWalkAt, hq',
      chainBoundaries_take csvDeployment _ (by decide) _ _ (by
        rw [hlen, ← hq']
        exact Nat.div_mul_le_self _ _)]
    simp only [Nat.zero_add]

/--
On a quiet index, a state that `csvWalkOrAssume` gives at the aligned boundary of the whole chain of an entry is the state of the full walk.
The walk gives it by `csvWindowState_quiet`. The assumed `FAILED` at or after the timeout is the shortcut, which is the full walk on a quiet chain.
`mtp` is the median time of the aligned boundary.
-/
theorem csvWalkOrAssume_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) (versions : List (Option UInt32))
    (hv : ∀ v, some v ∈ versions → versionBitsCondition csvDeployment v = false)
    (hbig : ¬ e.height + 1 < minerConfirmationWindow) {mtp : Int}
    (hmtp : mtp = (periodBoundary csvDeployment minerConfirmationWindow (versionChain index e)
      ((e.height + 1) / minerConfirmationWindow - 1)).mtp) {s : ThresholdState}
    (h : csvWalkOrAssume (ancestorChain index e).toArray versions.toArray e.height
      (e.height - (e.height + 1) % minerConfirmationWindow) mtp = .ok s) :
    s = fullWalkAt csvDeployment ruleChangeActivationThreshold minerConfirmationWindow
      (versionChain index e) ((e.height + 1) / minerConfirmationWindow) := by
  have hw : minerConfirmationWindow = 10080 := rfl
  cases hwin : csvWindowState (ancestorChain index e).toArray versions.toArray e.height
      (e.height - (e.height + 1) % minerConfirmationWindow) with
  | error f =>
    simp [csvWalkOrAssume, hwin, bind, Except.bind] at h
  | ok r =>
    cases r with
    | some s' =>
      have hs : s = s' := by
        simp [csvWalkOrAssume, hwin, bind, Except.bind, pure, Except.pure] at h
        exact h.symm
      subst hs
      exact csvWindowState_quiet wf hq hl versions hv hbig hwin
    | none =>
      by_cases hT : csvDeployment.timeout ≤ mtp
      · have hs : s = .failed := by
          simp [csvWalkOrAssume, hwin, hT, bind, Except.bind, pure, Except.pure] at h
          exact h.symm
        subst hs
        obtain ⟨hr, hquiet⟩ := versionChain_quiet wf hq hl
        have hlen := versionChain_length hr
        obtain ⟨i, hi⟩ : ∃ i, (e.height + 1) / minerConfirmationWindow = i + 1 :=
          ⟨(e.height + 1) / minerConfirmationWindow - 1, by rw [hw] at hbig ⊢; omega⟩
        rw [hi, Nat.add_sub_cancel] at hmtp
        have hlenw : (i + 1) * minerConfirmationWindow ≤ (versionChain index e).length := by
          rw [hlen, ← hi]
          exact Nat.div_mul_le_self _ _
        have hST : csvDeployment.startTime ≤ csvDeployment.timeout := by decide
        have hsc : versionBitsShortcut csvDeployment
            (periodBoundary csvDeployment minerConfirmationWindow (versionChain index e) i).mtp = some .failed := by
          rw [← hmtp]
          have hS : ¬ mtp < csvDeployment.startTime := by omega
          simp [versionBitsShortcut, hS, hT]
        rw [hi]
        exact (fullWalkAt_of_shortcut csvDeployment _ (fun x hx => hquiet x hx _) i hlenw hsc).symm
      · simp [csvWalkOrAssume, hwin, hT, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-! ## The states of a related run -/

/--
What a run holds for its version-bits states, beside `AdapterRel`.

- No version of the run signals CSV.
- Without a tip, the run has no cached state.
- With a tip, a cached state at the height `k` is the state of the full walk over the first `k + 1` entries of the chain of the tip. `k` is the height of a period boundary of that chain.
-/
structure AdapterStatesRel (st : ChainState) (run : ValidateRun) : Prop where
  /-- No version of the run signals CSV. -/
  quiet : ∀ v, some v ∈ run.versions → versionBitsCondition csvDeployment v = false
  /-- Without a tip, no cached state. -/
  start : st.tip = none → run.csvCache = none
  /-- A cached state is the state of the full walk at its boundary. -/
  cache : ∀ t e k s, st.tip = some t → st.index.lookup t = some e → run.csvCache = some (k, s) →
    (k + 1) % minerConfirmationWindow = 0 ∧ k ≤ e.height ∧
      s = fullWalkAt csvDeployment ruleChangeActivationThreshold minerConfirmationWindow
        (versionChain st.index e) ((k + 1) / minerConfirmationWindow)

/-- The empty run has no version and no cached state. -/
theorem adapterStatesRel_empty : AdapterStatesRel .empty emptyRun := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    cases hv
  · intro _
    rfl
  · intro t e k s ht
    cases ht

/--
Theorem A, for one call of `runStates`.

Take a state `st` and a run `run` that `AdapterRel` and `AdapterStatesRel` relate, and let `runStates` return the states `csv` and `seg` and the run `run'`.
If `st` has the tip `t` with the entry `e`, then `csv` and `seg` are the states of `versionBitsStateBounded` for `e`, with no supplied state.
Those are the two states from which `chainContext` derives the flags of the next block.
The state `st` and the run `run'` are related as before.

The statement covers each way of `runStates`: the state below the first boundary, the shortcut below the CSV start and for SegWit, the walk of the CSV window, the assumed state of a short history and a cached state.
It says nothing when `runStates` returns an error.
It does so for a first boundary without a cached state whose median time is from the CSV start time, inclusive, to the timeout, exclusive.
-/
@[theorem_tag property]
theorem runStates_eq_bounded {st : ChainState} {run run' : ValidateRun} (hr : AdapterRel st run)
    (hs : AdapterStatesRel st run) {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (h : runStates run = .ok ((height, csv, seg, mtp), run')) :
    (∀ t e, st.tip = some t → st.index.lookup t = some e →
      versionBitsStateBounded csvDeployment st.index [] t e = some csv ∧
      versionBitsStateBounded segwitDeployment st.index [] t e = some seg) ∧
    AdapterStatesRel st run' := by
  have hw : minerConfirmationWindow = 10080 := rfl
  unfold runStates at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨height', csv', seg', mtp'⟩ := v
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
    cases ht : st.tip with
    | none =>
      obtain ⟨_, hview, _⟩ := hr.start ht
      refine ⟨?_, hs.quiet, ?_, ?_⟩
      · intro t e ht'
        try rw [ht] at ht'
        cases ht'
      · intro _
        simp only [hview, List.isEmpty_nil, Bool.true_or, ↓reduceIte]
        exact hs.start ht
      · intro t e k s ht'
        try rw [ht] at ht'
        cases ht'
    | some t =>
      obtain ⟨e, hl, hview, _, hroot⟩ := hr.entry t ht
      obtain ⟨tail, htail⟩ := ancestorChain_cons st.index e
      have htop : (run.view.head?.map (·.nHeight)).getD 0 = e.height := by
        rw [hview, htail]
        rfl
      rw [htop] at hv
      rw [hview] at hv
      obtain ⟨hseg, hcsv⟩ := viewStates_quiet hroot.wf hroot.quiet hl hv
      have hfull : height' ≥ 0 ∧ csv' = fullWalkAt csvDeployment ruleChangeActivationThreshold
          minerConfirmationWindow (versionChain st.index e) ((e.height + 1) / minerConfirmationWindow) := by
        refine ⟨Nat.zero_le _, ?_⟩
        rcases hcsv with ⟨hc, _⟩ | ⟨hbig, _, hmtp, hgap⟩
        · exact hc
        · have hbig' : ¬ e.height + 1 < 10080 := hbig
          unfold runCsvState at hgap
          cases hcache : run.csvCache with
          | none =>
            rw [hcache] at hgap
            dsimp only at hgap
            rw [hview] at hgap
            exact csvWalkOrAssume_quiet hroot.wf hroot.quiet hl run.versions hs.quiet hbig hmtp hgap
          | some ks =>
            obtain ⟨k, s⟩ := ks
            rw [hcache] at hgap
            dsimp only at hgap
            by_cases hk : (k == e.height - (e.height + 1) % minerConfirmationWindow) = true
            · rw [ite_eq_left hk] at hgap
              cases hgap
              obtain ⟨_, _, hsk⟩ := hs.cache t e k csv' ht hl hcache
              have hkeq : k = e.height - (e.height + 1) % minerConfirmationWindow := eq_of_beq hk
              rw [hsk]
              congr 1
              rw [hkeq, hw]
              omega
            · rw [ite_eq_right hk, hview] at hgap
              exact csvWalkOrAssume_quiet hroot.wf hroot.quiet hl run.versions hs.quiet hbig hmtp hgap
      refine ⟨?_, hs.quiet, ?_, ?_⟩
      rotate_left
      · intro ht'
        try rw [ht] at ht'
        cases ht'
      rotate_left
      · intro t' e' ht' hl'
        try rw [ht] at ht'
        cases ht'
        rw [hl] at hl'
        cases hl'
        rw [versionBitsStateBounded_quiet hroot.wf hroot.quiet csvDeployment hl,
          versionBitsStateBounded_quiet hroot.wf hroot.quiet segwitDeployment hl, hseg, hfull.2]
        exact ⟨rfl, rfl⟩
      · intro t' e' k s ht' hl' hcache
        try rw [ht] at ht'
        cases ht'
        rw [hl] at hl'
        cases hl'
        dsimp only at hcache
        split at hcache
        · exact hs.cache t e k s ht hl hcache
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hcache
          obtain ⟨rfl, rfl⟩ := hcache
          have hbig : ¬ e.height + 1 < 10080 := by
            rcases hcsv with ⟨_, hsome⟩ | ⟨hbig, _⟩
            · simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hcond
              exact absurd hsome hcond.2
            · exact hbig
          rw [htop, hfull.2, hw]
          refine ⟨by omega, by omega, ?_⟩
          congr 1
          omega

/-! ## The relation along a step -/

/-- `AdapterRel` reads the view, the ancestor, the coin set and the tip of a run, and no other field. -/
theorem AdapterRel.congr {st : ChainState} {run run' : ValidateRun} (hr : AdapterRel st run)
    (hview : run'.view = run.view) (hanc : run'.ancestor = run.ancestor) (hcoins : run'.coins = run.coins)
    (htip : run'.tip = run.tip) : AdapterRel st run' :=
  ⟨by rw [htip]; exact hr.tip, by rw [hcoins]; exact hr.coins, fun ht => by rw [hview, hanc]; exact hr.start ht,
    fun t ht => by rw [hview, hanc]; exact hr.entry t ht, hr.noFailed, hr.noFlags, hr.noCache⟩

/-- `AdapterStatesRel` reads the versions and the cached state of a run, and no other field. -/
theorem AdapterStatesRel.congr {st : ChainState} {run run' : ValidateRun} (hs : AdapterStatesRel st run)
    (hversions : run'.versions = run.versions) (hcache : run'.csvCache = run.csvCache) :
    AdapterStatesRel st run' :=
  ⟨by rw [hversions]; exact hs.quiet, fun ht => by rw [hcache]; exact hs.start ht,
    fun t e k s ht hl hc => hs.cache t e k s ht hl (by rw [← hcache]; exact hc)⟩

/-- The report of the version-bits states returns its run, or the run of one call of `runStates` with one more reported state. -/
theorem reportVersionBits_cases {options : ValidateOptions} {run run' : ValidateRun}
    (h : reportVersionBits options run = .ok run') :
    run' = run ∨
      ∃ (height : Nat) (csv seg : ThresholdState) (mtp : Int) (run2 : ValidateRun),
        runStates run = .ok ((height, csv, seg, mtp), run2) ∧ run'.versions = run2.versions ∧
          run'.csvCache = run2.csvCache := by
  unfold reportVersionBits at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; exact Or.inl rfl)
    | (cases h; done)
    | (rename_i v hstates
       obtain ⟨⟨a, b, c, d⟩, r2⟩ := v
       cases h
       exact Or.inr ⟨a, b, c, d, r2, hstates, rfl, rfl⟩)

/-- The run that `stepRecord` gives to `reportVersionBits` for an accepted block: the versions gain the version of the block, and the cached state stays. -/
theorem stepRecord_accepted {options : ValidateOptions} {run run' : ValidateRun} {tip : Option Hash256}
    {index height : Nat} {revised : Option Lean.Json} {b : Block} {r : ConnectResult}
    (h : stepRecord options run tip index height revised b (.ok r) = .ok run') :
    ∃ mid : ValidateRun, reportVersionBits options mid = .ok run' ∧
      mid.versions = some b.header.pure.nVersion :: run.versions ∧ mid.csvCache = run.csvCache ∧
      mid.view = ⟨height, b.header.pure.nTime, b.header.pure.nBits⟩ :: run.view := by
  unfold stepRecord at h
  exact ⟨_, h, rfl, rfl, rfl⟩

/-- A block that `stepRecord` does not accept leaves the versions and the cached state of the run. -/
theorem stepRecord_rejected {options : ValidateOptions} {run run' : ValidateRun} {tip : Option Hash256}
    {index height : Nat} {revised : Option Lean.Json} {b : Block} {e : ValidateError}
    (h : stepRecord options run tip index height revised b (.error e) = .ok run') :
    run'.versions = run.versions ∧ run'.csvCache = run.csvCache := by
  unfold stepRecord at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- A walk in an index is the same walk after the insertion of an entry under a new hash. -/
theorem versionWalk_insert_fresh {index : HeaderIndex} (wf : WellFormed .mainnet index) (fresh : Hash256)
    (new : IndexEntry) (unknown : index.lookup fresh = none) :
    ∀ (fuel : Nat) (key : Hash256) (entry : IndexEntry), index.lookup key = some entry →
      versionWalk (index.insert fresh new) fuel entry = versionWalk index fuel entry
  | 0, _, _, _ => rfl
  | n + 1, key, entry, found => by
    cases hp : entry.prev with
    | none => simp [versionWalk, hp]
    | some p =>
      obtain ⟨-, parent, hparent, -⟩ := wf.prevLink key entry p found hp
      have ne : p ≠ fresh := by rintro rfl; rw [hparent] at unknown; cases unknown
      simp only [versionWalk, hp, Option.bind_some, HeaderIndex.lookup_insert_of_ne _ _ _ _ ne, hparent,
        versionWalk_insert_fresh wf fresh new unknown n p parent hparent]

/-- The chain of a new entry that is linked to `e` is the chain of `e` and then the new entry. -/
theorem versionChain_insert_child {index : HeaderIndex} (wf : WellFormed .mainnet index) {hash hp : Hash256}
    {e : IndexEntry} (enew : IndexEntry) (hfresh : index.lookup hash = none) (hl : index.lookup hp = some e)
    (hprev : enew.prev = some hp) (hheight : enew.height = e.height + 1) :
    versionChain (index.insert hash enew) enew =
      versionChain index e ++ [⟨enew.header.nVersion, enew.header.nTime⟩] := by
  have hne : hp ≠ hash := by
    intro heq
    rw [heq, hfresh] at hl
    cases hl
  unfold versionChain
  rw [hheight]
  show (⟨enew.header.nVersion, enew.header.nTime⟩ ::
      (match enew.prev.bind (index.insert hash enew).lookup with
        | some parent => versionWalk (index.insert hash enew) (e.height + 1) parent
        | none => [])).reverse = _
  simp only [hprev, Option.bind_some, HeaderIndex.lookup_insert_of_ne _ _ _ _ hne, hl,
    versionWalk_insert_fresh wf _ _ hfresh _ _ e hl, List.reverse_cons]

/-- A step of the adapter that does not accept its block keeps `AdapterStatesRel`. -/
theorem validateStep_not_accepted_states {st : ChainState} {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook} (hr : AdapterRel st run)
    (hs : AdapterStatesRel st run) (h : validateStep options run bs fileHeight hook = .ok run')
    (hrej : run'.view.length ≠ run.view.length + 1) : AdapterStatesRel st run' := by
  unfold validateStep at h
  obtain ⟨b, tip, height, csv, seg, mtp, run2, _, _, hstates, _, hb⟩ := validateStepWith_ok h
  obtain ⟨_, hs2⟩ := runStates_eq_bounded hr hs hstates
  obtain ⟨⟨cache, rfl⟩, _⟩ := runStates_ok hstates
  unfold stepBlock at hb
  generalize validateBlock _ _ _ _ _ _ = result at hb
  cases result with
  | error e =>
    obtain ⟨h1, h2⟩ := stepRecord_rejected hb
    exact hs2.congr h1 h2
  | ok r =>
    exfalso
    obtain ⟨mid, hrep, _, _, hview⟩ := stepRecord_accepted hb
    obtain ⟨h1, _⟩ := reportVersionBits_ok hrep
    rw [h1, hview] at hrej
    simp at hrej

/--
A step of the adapter that accepts its block keeps `AdapterStatesRel`, on the state after the step.

`st'` is the state of `validateChainStep` for the block, which `AdapterRel` relates to the new run, as `validateStep_accepted` gives them.
`check_pow` is true, and a block with the genesis hash has version 1, so the version of the block signals no deployment.
-/
theorem validateStep_accepted_states {st st' : ChainState} {run run' : ValidateRun} {options : ValidateOptions}
    {bs : List UInt8} {fileHeight : Option Nat} {hook : Option BlockHook} {b : Block} (hr : AdapterRel st run)
    (hs : AdapterStatesRel st run) (hpow : options.checkPow = true)
    (h : validateStep options run bs fileHeight hook = .ok run')
    (hacc : run'.view.length = run.view.length + 1)
    (hd : Block.decodeComplete options.mode bs = .ok b)
    (hfresh : st.index.lookup b.header.pure.getHash = none)
    (hversion : some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1)
    (hstep : validateChainStep Script.coreVerifier true options.checkMerkle options.time false st b = .ok st')
    (hr' : AdapterRel st' run') : AdapterStatesRel st' run' := by
  unfold validateStep at h
  obtain ⟨b', tip, height, csv, seg, mtp, run2, hd', _, hstates, _, hb⟩ := validateStepWith_ok h
  rw [hd] at hd'
  cases hd'
  obtain ⟨_, hs2⟩ := runStates_eq_bounded hr hs hstates
  obtain ⟨⟨cache, rfl⟩, _⟩ := runStates_ok hstates
  unfold stepBlock at hb
  generalize hres : validateBlock _ _ _ _ _ _ = result at hb
  cases result with
  | error e =>
    exfalso
    obtain ⟨_, _, hv, _⟩ := validateStep_parts hr h
    rcases stepRecord_ok hb with ⟨r, hr0, _⟩ | ⟨e', _, hview, _⟩
    · cases hr0
    · rw [hview] at hacc
      simp at hacc
  | ok r =>
    obtain ⟨mid, hrep, hmv, hmc, _⟩ := stepRecord_accepted hb
    obtain ⟨h1, h2, h3, h4⟩ := reportVersionBits_ok hrep
    have hrmid : AdapterRel st' mid := hr'.congr h1.symm h2.symm h3.symm h4.symm
    -- The version of the block signals no deployment.
    have hquiet : versionBitsCondition csvDeployment b.header.pure.nVersion = false := by
      rw [hpow] at hres
      obtain ⟨c1, -⟩ := validateBlock_ok_iff.mp hres
      rcases c1 with hg | hf | hc
      · exact versionBitsCondition_false_of_oneOrTwo _ _ (Or.inl (hversion hg))
      · cases hf
      · exact versionBitsCondition_false_of_checkBlockHeader b.header _ hc
    obtain ⟨hlinked, _, _, _, _, _, _, htip', _⟩ := validateChainStep_ok_iff.mp hstep
    have hindex := (validateChainStep_ok_index hstep).1
    have hsmid : AdapterStatesRel st' mid := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        rw [hmv] at hv
        rcases List.mem_cons.mp hv with hv | hv
        · cases hv
          exact hquiet
        · exact hs2.quiet v hv
      · intro ht
        rw [htip'] at ht
        cases ht
      · intro t' e' k s ht' hl' hc
        rw [hmc] at hc
        cases ht : st.tip with
        | none =>
          rw [hs2.start ht] at hc
          cases hc
        | some t =>
          obtain ⟨e, hl, _, _, hroot⟩ := hr.entry t ht
          obtain ⟨hk1, hk2, hk3⟩ := hs2.cache t e k s ht hl hc
          have hprev : b.header.pure.hashPrevBlock = t := by
            unfold Linked at hlinked
            rw [ht] at hlinked
            exact hlinked
          rw [htip'] at ht'
          cases ht'
          have hadd := addToBlockIndex_of_unknown (index := st.index) b.header.pure e hfresh (by rw [hprev]; exact hl)
          rw [hindex, hadd, HeaderIndex.lookup_insert_self] at hl'
          cases hl'
          have hreach := (versionChain_quiet hroot.wf hroot.quiet hl).1
          have hlen := versionChain_length hreach
          refine ⟨hk1, by dsimp only; omega, ?_⟩
          rw [hk3, hindex, hadd,
            versionChain_insert_child hroot.wf _ hfresh (by rw [hprev]; exact hl) rfl rfl]
          have hw : minerConfirmationWindow = 10080 := rfl
          have htake : (k + 1) / minerConfirmationWindow * minerConfirmationWindow ≤
              (versionChain st.index e).length := by
            rw [hlen, hw]
            omega
          simp only [fullWalkAt, List.take_append_of_le_length htake]
    rcases reportVersionBits_cases hrep with rfl | ⟨a, c, d, f, r2, hst2, hv2, hc2⟩
    · exact hsmid
    · exact (runStates_eq_bounded hrmid hsmid hst2).2.congr hv2 hc2

/--
Theorem A, along a run: the relations hold after a run of the adapter from a related state.

Take a state `st` and a run `run` that `AdapterRel` and `AdapterStatesRel` relate, with `check_pow` true.
Take a run of the adapter over the byte strings `bss` that ends with the run `final` and the accepted blocks `accepted`, under the hypotheses of `adapterRun_validateChain_of_rel` on the accepted blocks.
Then `validateChain` accepts the blocks `accepted` from `st`, with a state that both relations relate to `final`.
`runStates_eq_bounded` then applies to `final`: the states that the adapter derives for the next block are those of `chainContext`.
-/
theorem adapterRun_statesRel_of_rel {options : ValidateOptions} {hook : Option BlockHook}
    (hpow : options.checkPow = true) :
    ∀ {bss : List (List UInt8)} {run final : ValidateRun} {accepted : List Block} {st : ChainState}
      (position : Nat), AdapterRel st run → AdapterStatesRel st run →
      adapterRun options hook run bss = .ok (final, accepted) →
      accepted.Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash) →
      (∀ b ∈ accepted, st.index.lookup b.header.pure.getHash = none) →
      (∀ b ∈ accepted, some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1) →
      ∃ st', validateChain Script.coreVerifier true options.checkMerkle options.time false position st accepted
          = .ok st' ∧ AdapterRel st' final ∧ AdapterStatesRel st' final
  | [], run, final, accepted, st, position, hr, hs, h, _, _, _ => by
    simp only [adapterRun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st, rfl, hr, hs⟩
  | bs :: rest, run, final, accepted, st, position, hr, hs, h, hnodup, hfresh, hversion => by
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
          exact ⟨st1, by simp [validateChain, hst1], hr1,
            validateStep_accepted_states hr hs hpow hstep hacc hd (hfresh b (List.mem_singleton_self b))
              (hversion b (List.mem_singleton_self b)) hst1 hr1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.singleton_append] at hnodup hfresh hversion
            obtain ⟨st1, hst1, hr1⟩ := hchain (hfresh b (List.mem_cons_self ..))
              (hversion b (List.mem_cons_self ..))
            have hs1 := validateStep_accepted_states hr hs hpow hstep hacc hd (hfresh b (List.mem_cons_self ..))
              (hversion b (List.mem_cons_self ..)) hst1 hr1
            have hindex := (validateChainStep_ok_index hst1).1
            obtain ⟨st', hst', hr', hs'⟩ := adapterRun_statesRel_of_rel hpow (position + 1) hr1 hs1 hrest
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
            exact ⟨st', by simp [validateChain, hst1, hst'], hr', hs'⟩
      · obtain ⟨b, hd, _, hr1⟩ := validateStep_not_accepted hr hstep hacc
        have hs1 := validateStep_not_accepted_states hr hs hstep hacc
        simp only [hacc, ↓reduceIte] at h
        split at h
        · cases h
          exact ⟨st, rfl, hr1, hs1⟩
        · cases hrest : adapterRun options hook next rest with
          | error f => rw [hrest] at h; cases h
          | ok v =>
            obtain ⟨final', more⟩ := v
            rw [hrest] at h
            cases h
            rw [List.nil_append] at hnodup hfresh hversion
            exact adapterRun_statesRel_of_rel hpow position hr1 hs1 hrest hnodup hfresh hversion

/--
Theorem A: the version-bits states of the adapter of `block.validate` are those of `chainContext`.

Take a run of the adapter from the empty run over the byte strings `bss`, with `check_pow` true, under the hypotheses of `adapterRun_eq_validateChain`.
Let it end with the run `run`, and let `st` be the state of `validateChain` on the accepted blocks, with the tip `t` and its entry `e`.
If `runStates` returns the states `csv` and `seg` on `run`, they are `versionBitsStateBounded` of CSV and of SegWit for `e`, with no supplied state.
Those are the states from which `chainContext` derives the flags of the next block, and the states that the adapter reports in `version_bits_states`.

The statement is about each run that the adapter can reach from the genesis block, so it covers each call of `runStates` of a later step too.
It says nothing where `runStates` returns an error, and nothing about a request with a supplied `chain`.
-/
@[theorem_tag property]
theorem adapterRun_states_eq_bounded {options : ValidateOptions} {hook : Option BlockHook}
    {bss : List (List UInt8)} {run run' : ValidateRun} {accepted : List Block}
    (hpow : options.checkPow = true)
    (h : adapterRun options hook emptyRun bss = .ok (run, accepted))
    (hnodup : accepted.Pairwise (fun a b => a.header.pure.getHash ≠ b.header.pure.getHash))
    (hversion : ∀ b ∈ accepted, some b.header.pure.getHash = genesisHash? .mainnet → b.header.pure.nVersion = 1)
    {height : Nat} {csv seg : ThresholdState} {mtp : Int}
    (hstates : runStates run = .ok ((height, csv, seg, mtp), run')) :
    ∃ st, validateChain Script.coreVerifier true options.checkMerkle options.time false 0 .empty accepted
        = .ok st ∧
      ∀ t e, st.tip = some t → st.index.lookup t = some e →
        versionBitsStateBounded csvDeployment st.index [] t e = some csv ∧
        versionBitsStateBounded segwitDeployment st.index [] t e = some seg := by
  obtain ⟨st, hst, hr, hs⟩ := adapterRun_statesRel_of_rel hpow 0 adapterRel_empty adapterStatesRel_empty h
    hnodup (fun _ _ => rfl) hversion
  exact ⟨st, hst, (runStates_eq_bounded hr hs hstates).1⟩

end DogeLib.Block.Exports
