module

public import DogeLib.Block.Proofs.VersionBits
public import DogeLib.Block.Proofs.VersionBitsBounded

/-!
# The bounded version-bits walk above an anchor, on an index with no signal

`versionBitsStateBounded` (in `DogeLib.Block.ValidateChain`) can return `none` on an index that ends at an anchor.
This module states when it has a value along a chain that grows above an anchor, and that the value is not `LOCKED_IN` and not `ACTIVE`.
`DogeLib.Block.Exports.Proofs.ChainAdapterAnchor` uses it for the context of `chainContext`.

Two conditions on the input:

- `QuietVersions`: no entry of the index has a version that signals a deployment.
- `CacheNotLockedIn`: each supplied state is `DEFINED`, `STARTED` or `FAILED`.

Under both, `versionBitsStateAt_notLockedIn` shows that each value of the walk is not `LOCKED_IN` and not `ACTIVE`.
The condition accepts a supplied state that is not the state of the chain. No theorem here says that a value is the state of Core.

## The invariant

`VbAt` says that `versionBitsStateAt` has a value at a period boundary.
`VbNow` says that the walk of `versionBitsStateBounded` has a value for the block after an entry (`versionBitsStateBounded_isSome_iff`).
`VbInv` is what a chain keeps from one block to the next: a value at the last boundary below the entry, or at the entry itself.

- `vbNow_of_inv`: `VbInv` gives `VbNow` when the index has the aligned boundary and the ten entries below it.
- `vbInv_child`: `VbNow` of an entry gives `VbInv` of a new entry above it.
- `vbInv_of_now`: `VbNow` gives `VbInv`, for the first entry.

`versionBitsStateAt_isSome_step` is one unfolding of the walk at a boundary.
The period of a count is in the index, because the boundary one period before is.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Work

/-! ## The two conditions -/

/-- No entry of the index has a version that signals a deployment. It is the second condition of `QuietIndex`, without the condition on anchors. -/
def QuietVersions (index : HeaderIndex) : Prop :=
  ∀ hash entry, index.lookup hash = some entry → ∀ dep, versionBitsCondition dep entry.header.nVersion = false

/-- Each supplied state is `DEFINED`, `STARTED` or `FAILED`. -/
def CacheNotLockedIn (cache : List (Hash256 × ThresholdState)) : Prop :=
  ∀ p ∈ cache, p.2.notLockedIn

/-- The empty list of supplied states meets `CacheNotLockedIn`. -/
theorem cacheNotLockedIn_nil : CacheNotLockedIn [] := by
  intro p hp
  cases hp

/-- A state that the lookup finds in a list with `CacheNotLockedIn` is not locked in. -/
theorem cacheNotLockedIn_lookup {cache : List (Hash256 × ThresholdState)} (hc : CacheNotLockedIn cache)
    {h : Hash256} {s : ThresholdState} (hl : cache.lookup h = some s) : s.notLockedIn := by
  induction cache with
  | nil => simp at hl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [List.lookup_cons] at hl
    split at hl
    · cases hl
      exact hc (k, s) (List.mem_cons_self ..)
    · exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hl

/-- On an index with no signal, no entry of a walk signals. -/
theorem versionWalk_quietVersions {index : HeaderIndex} (hq : QuietVersions index) (dep : Deployment) :
    ∀ (n : Nat) (h : Hash256) (e : IndexEntry), index.lookup h = some e →
      ∀ x ∈ versionWalk index n e, versionBitsCondition dep x.nVersion = false
  | 0, _, _, _, x, hx => by simp [versionWalk] at hx
  | n + 1, h, e, hl, x, hx => by
    simp only [versionWalk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hq h e hl dep
    · cases hp : e.prev with
      | none => simp [hp] at hx
      | some p =>
        cases hpl : index.lookup p with
        | none => simp [hp, hpl] at hx
        | some parent =>
          simp only [hp, Option.bind_some, hpl] at hx
          exact versionWalk_quietVersions hq dep n p parent hpl x hx

/-- On an index with no signal, a count of `versionBitsCountInIndex` is 0. -/
theorem versionBitsCountInIndex_quiet {index : HeaderIndex} (hq : QuietVersions index) (dep : Deployment)
    (period : Nat) {h : Hash256} {b : IndexEntry} (hl : index.lookup h = some b) {c : Nat}
    (hcnt : versionBitsCountInIndex dep period index b = some c) : c = 0 := by
  unfold versionBitsCountInIndex at hcnt
  simp only at hcnt
  split at hcnt
  · cases hcnt
    simp only [signalCount, List.countP_eq_zero]
    intro x hx
    rw [versionWalk_quietVersions hq dep period h b hl x (List.mem_reverse.mp hx)]
    exact Bool.false_ne_true
  · cases hcnt

/--
On an index with no signal, with supplied states that are not locked in, each value of `versionBitsStateAt` is `DEFINED`, `STARTED` or `FAILED`.
The statement holds for every deployment, period and positive threshold, and the index can end at an anchor.
It says nothing where the walk has no value.
-/
theorem versionBitsStateAt_notLockedIn {index : HeaderIndex} (hq : QuietVersions index) (dep : Deployment)
    (threshold period : Nat) (hthr : 0 < threshold) {cache : List (Hash256 × ThresholdState)}
    (hc : CacheNotLockedIn cache) :
    ∀ (fuel : Nat) (h : Hash256) (b : IndexEntry) (s : ThresholdState), index.lookup h = some b →
      versionBitsStateAt dep threshold period index cache fuel h b = some s → s.notLockedIn
  | 0, _, _, _, _, hs => by simp [versionBitsStateAt] at hs
  | fuel + 1, h, b, s, hl, hs => by
    rw [versionBitsStateAt] at hs
    cases hcl : cache.lookup h with
    | some s' =>
      rw [hcl] at hs
      cases hs
      exact cacheNotLockedIn_lookup hc hcl
    | none =>
      simp only [hcl] at hs
      cases hm : versionBitsMedianInIndex index b with
      | none => simp [hm] at hs
      | some mtp =>
        simp only [hm] at hs
        by_cases hlt : mtp < dep.startTime
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          exact ThresholdState.notLockedIn_of_ne (by decide) (by decide)
        · simp only [hlt, ↓reduceIte] at hs
          by_cases hsmall : b.height < period
          · simp only [hsmall, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            exact thresholdStep_notLockedIn dep threshold _ _ (ThresholdState.notLockedIn_of_ne (by decide) (by decide)) rfl hthr
          · simp only [hsmall, ↓reduceIte] at hs
            cases ha : ancestorHashAt index (b.height + 1) h b (b.height - period) with
            | none => simp [ha] at hs
            | some hj =>
              simp only [ha] at hs
              cases hla : index.lookup hj with
              | none => simp [hla] at hs
              | some a =>
                simp only [hla] at hs
                cases hs0 : versionBitsStateAt dep threshold period index cache fuel hj a with
                | none => simp [hs0] at hs
                | some s0 =>
                  have h0 := versionBitsStateAt_notLockedIn hq dep threshold period hthr hc fuel hj a s0 hla hs0
                  rw [hs0] at hs
                  rcases ThresholdState.notLockedIn_cases h0 with rfl | rfl | rfl
                  · simp only [Option.some.injEq] at hs
                    subst hs
                    exact thresholdStep_notLockedIn dep threshold _ _ (ThresholdState.notLockedIn_of_ne (by decide) (by decide)) rfl hthr
                  · dsimp only at hs
                    split at hs
                    · cases hs
                      exact ThresholdState.notLockedIn_of_ne (by decide) (by decide)
                    · cases hcnt : versionBitsCountInIndex dep period index b with
                      | none => simp [hcnt] at hs
                      | some c =>
                        have hzero := versionBitsCountInIndex_quiet hq dep period hl hcnt
                        subst hzero
                        have hno : ¬ threshold ≤ 0 := by omega
                        simp only [hcnt, hno, ↓reduceIte, Option.some.injEq] at hs
                        subst hs
                        exact ThresholdState.notLockedIn_of_ne (by decide) (by decide)
                  · simp only [Option.some.injEq] at hs
                    subst hs
                    exact thresholdStep_notLockedIn dep threshold _ _ (ThresholdState.notLockedIn_of_ne (by decide) (by decide)) rfl hthr

/-! ## The chain of an entry -/

/-- The two walks of an entry have the same number of entries. -/
theorem versionWalk_length_eq_ancestorWalk (index : HeaderIndex) :
    ∀ (n : Nat) (e : IndexEntry), (versionWalk index n e).length = (ancestorWalk index n e).length
  | 0, _ => rfl
  | n + 1, e => by
    simp only [versionWalk, ancestorWalk, List.length_cons]
    cases e.prev.bind index.lookup with
    | none => rfl
    | some parent => simp only [versionWalk_length_eq_ancestorWalk index n parent]

/-- A walk of `n` entries from `b` has `n` entries when the whole chain of `b` has at least `n`. -/
theorem versionWalk_length_of_chain {index : HeaderIndex} {b : IndexEntry} (n : Nat)
    (hn : n ≤ (ancestorChain index b).length) : (versionWalk index n b).length = n := by
  have hle := ancestorWalk_length_le index (b.height + 1) b
  unfold ancestorChain at hn
  rw [versionWalk_length_eq_ancestorWalk, ← ancestorWalk_take index b n (b.height + 1) (by omega),
    List.length_take]
  omega

/--
The entry at position `j` of the whole chain of an entry of a well-formed index.
`ancestorHashAt` finds it at the height `e.height - j`, and the chain from position `j` is the whole chain of that entry.
-/
theorem ancestorChain_getElem? {index : HeaderIndex} (wf : WellFormed .mainnet index) :
    ∀ (j : Nat) (t : Hash256) (e : IndexEntry) (x : BlockIndex), index.lookup t = some e →
      (ancestorChain index e)[j]? = some x →
      ∃ hb b, ancestorHashAt index (e.height + 1) t e (e.height - j) = some hb ∧ index.lookup hb = some b ∧
        b.height = e.height - j ∧ j ≤ e.height ∧ (ancestorChain index e).drop j = ancestorChain index b
  | 0, t, e, _, hl, _ => ⟨t, e, by simp [ancestorHashAt], hl, rfl, Nat.zero_le _, rfl⟩
  | j + 1, t, e, x, hl, hx => by
    unfold ancestorChain at hx
    simp only [ancestorWalk, List.getElem?_cons_succ] at hx
    cases hp : e.prev with
    | none => simp [hp] at hx
    | some p =>
      obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink t e p hl hp
      simp only [hp, Option.bind_some, hpl] at hx
      rw [hheight] at hx
      obtain ⟨hb, b, h1, h2, h3, h4, h5⟩ := ancestorChain_getElem? wf j p parent x hpl hx
      refine ⟨hb, b, ?_, h2, by omega, by omega, ?_⟩
      · rw [ancestorHashAt, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [hp, hpl]
        rw [hheight, show parent.height + 1 - (j + 1) = parent.height - j by omega]
        exact h1
      · rw [← h5]
        unfold ancestorChain
        simp only [ancestorWalk, hp, Option.bind_some, hpl, List.drop_succ_cons, hheight]

/-! ## One unfolding of the walk -/

/--
`versionBitsStateAt` has a value at the boundary `b`, when the index has its median and the state of the boundary before.
The index has the eleven entries of the median of `b`.
Either `b` is below the first period, or `ancestorHashAt` finds the boundary one period before, and the walk has a value there.
The fuel is the number of boundaries down to height 10,079.
-/
theorem versionBitsStateAt_isSome_step {index : HeaderIndex} (wf : WellFormed .mainnet index) (dep : Deployment)
    (cache : List (Hash256 × ThresholdState)) {h : Hash256} {b : IndexEntry} (hl : index.lookup h = some b)
    (hmed : (versionWalk index versionBitsMedianSpan b).length = versionBitsMedianSpan)
    (hprev : b.height < minerConfirmationWindow ∨
      ∃ hj a, ancestorHashAt index (b.height + 1) h b (b.height - minerConfirmationWindow) = some hj ∧
        index.lookup hj = some a ∧
        (versionBitsStateAt dep ruleChangeActivationThreshold minerConfirmationWindow index cache
          (b.height / minerConfirmationWindow) hj a).isSome = true) :
    (versionBitsStateAt dep ruleChangeActivationThreshold minerConfirmationWindow index cache
      (b.height / minerConfirmationWindow + 1) h b).isSome = true := by
  rw [versionBitsStateAt]
  cases hc : cache.lookup h with
  | some s' => rfl
  | none =>
    by_cases hsmall : b.height < minerConfirmationWindow
    · simp only [versionBitsMedianInIndex, hmed, ↓reduceIte, hsmall]
      split <;> rfl
    · rcases hprev with hlt | ⟨hj, a, h1, h2, h3⟩
      · exact absurd hlt hsmall
      · obtain ⟨hr, _⟩ := reachesDown_of_ancestor wf (b.height - minerConfirmationWindow) _ h b hj hl h1
        have hcount : (versionWalk index minerConfirmationWindow b).length = minerConfirmationWindow :=
          versionWalk_length_of_reachesDown hr _ (by omega)
        simp only [versionBitsMedianInIndex, hmed, ↓reduceIte, versionBitsCountInIndex, hcount]
        split
        · rfl
        · simp only [h1, h2]
          cases hs0 : versionBitsStateAt dep ruleChangeActivationThreshold minerConfirmationWindow index cache
              (b.height / minerConfirmationWindow) hj a with
          | none => rw [hs0] at h3; cases h3
          | some s0 =>
            cases s0 with
            | started =>
              dsimp only
              split <;> rfl
            | defined => rfl
            | lockedIn => rfl
            | active => rfl
            | failed => rfl

/-! ## The invariant of a chain above an anchor -/

/-- `versionBitsStateAt` has a value at the period boundary `b` under `h`, with the fuel of `versionBitsStateBounded`. -/
def VbAt (dep : Deployment) (index : HeaderIndex) (cache : List (Hash256 × ThresholdState)) (h : Hash256)
    (b : IndexEntry) : Prop :=
  (versionBitsStateAt dep ruleChangeActivationThreshold minerConfirmationWindow index cache
    (b.height / minerConfirmationWindow + 1) h b).isSome = true

/--
The walk of `versionBitsStateBounded` has a value for the block after `e`, whose key is `t`.
Either `e` is below height 10,079, or the index has the aligned boundary of `e`, and `VbAt` holds there.
-/
def VbNow (dep : Deployment) (index : HeaderIndex) (cache : List (Hash256 × ThresholdState)) (t : Hash256)
    (e : IndexEntry) : Prop :=
  e.height + 1 < minerConfirmationWindow ∨
    ∃ hb b, ancestorHashAt index (e.height + 1) t e (e.height - (e.height + 1) % minerConfirmationWindow) = some hb ∧
      index.lookup hb = some b ∧ VbAt dep index cache hb b

/--
What a chain above an anchor keeps for a deployment, at the entry `e` under `t`. One of three cases holds:

1. `e` is below height 10,080. This includes height 10,079, where the next walk reads `e` itself as the aligned boundary, and the state before it is `DEFINED`.
2. The index has the last period boundary below the height of `e`, and `VbAt` holds there.
3. `e` is a period boundary, and `VbAt` holds at `e`.
-/
def VbInv (dep : Deployment) (index : HeaderIndex) (cache : List (Hash256 × ThresholdState)) (t : Hash256)
    (e : IndexEntry) : Prop :=
  e.height < minerConfirmationWindow ∨
    (∃ hb b, ancestorHashAt index (e.height + 1) t e (e.height - 1 - e.height % minerConfirmationWindow) = some hb ∧
      index.lookup hb = some b ∧ VbAt dep index cache hb b) ∨
    ((e.height + 1) % minerConfirmationWindow = 0 ∧ VbAt dep index cache t e)

/-- `versionBitsStateBounded` has a value exactly when `VbNow` holds. -/
theorem versionBitsStateBounded_isSome_iff (dep : Deployment) (index : HeaderIndex)
    (cache : List (Hash256 × ThresholdState)) (t : Hash256) (e : IndexEntry) :
    (versionBitsStateBounded dep index cache t e).isSome = true ↔ VbNow dep index cache t e := by
  unfold versionBitsStateBounded VbNow VbAt
  by_cases hsmall : e.height + 1 < minerConfirmationWindow
  · simp [hsmall]
  · simp only [hsmall, ↓reduceIte, false_or]
    cases ha : ancestorHashAt index (e.height + 1) t e (e.height - (e.height + 1) % minerConfirmationWindow) with
    | none => simp
    | some hb =>
      cases hlb : index.lookup hb with
      | none => simp [hlb]
      | some b => simp [hlb]

/-- Under the two conditions, `VbNow` gives a value of `versionBitsStateBounded` that is `DEFINED`, `STARTED` or `FAILED`. -/
theorem vbNow_bounded {dep : Deployment} {index : HeaderIndex} {cache : List (Hash256 × ThresholdState)}
    {t : Hash256} {e : IndexEntry} (hq : QuietVersions index) (hc : CacheNotLockedIn cache)
    (hnow : VbNow dep index cache t e) :
    ∃ s, versionBitsStateBounded dep index cache t e = some s ∧ s.notLockedIn := by
  unfold versionBitsStateBounded
  rcases hnow with hsmall | ⟨hb, b, h1, h2, h3⟩
  · exact ⟨.defined, by simp [hsmall], ThresholdState.notLockedIn_of_ne (by decide) (by decide)⟩
  · by_cases hsmall : e.height + 1 < minerConfirmationWindow
    · exact ⟨.defined, by simp [hsmall], ThresholdState.notLockedIn_of_ne (by decide) (by decide)⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
      exact ⟨s, by simp only [hsmall, ↓reduceIte, h1, h2, hs],
        versionBitsStateAt_notLockedIn hq dep _ _ (by decide) hc _ hb b s h2 hs⟩

/-- `VbNow` of an entry gives `VbInv` of the same entry. A chain above an anchor starts with this step. -/
theorem vbInv_of_now {dep : Deployment} {index : HeaderIndex} {cache : List (Hash256 × ThresholdState)}
    {t : Hash256} {e : IndexEntry} (hl : index.lookup t = some e) (hnow : VbNow dep index cache t e) :
    VbInv dep index cache t e := by
  have hw : minerConfirmationWindow = 10080 := rfl
  rcases hnow with hsmall | ⟨hb, b, h1, h2, h3⟩
  · exact Or.inl (by omega)
  · by_cases hbd : (e.height + 1) % minerConfirmationWindow = 0
    · rw [hbd, Nat.sub_zero, ancestorHashAt, ite_eq_left rfl] at h1
      cases h1
      rw [hl] at h2
      cases h2
      exact Or.inr (Or.inr ⟨hbd, h3⟩)
    · refine Or.inr (Or.inl ⟨hb, b, ?_, h2, h3⟩)
      rw [← h1]
      congr 1
      rw [hw] at hbd ⊢
      omega

/--
`VbInv` gives `VbNow`, when the index has the aligned boundary of `e` and the eleven entries of its median.
The proof is one unfolding of the walk at that boundary, with the state of the boundary before from `VbInv`.
-/
theorem vbNow_of_inv {dep : Deployment} {index : HeaderIndex} {cache : List (Hash256 × ThresholdState)}
    {t : Hash256} {e : IndexEntry} (wf : WellFormed .mainnet index) (hl : index.lookup t = some e)
    (hboundary : e.height + 1 < minerConfirmationWindow ∨
      ∃ hb b, ancestorHashAt index (e.height + 1) t e (e.height - (e.height + 1) % minerConfirmationWindow) = some hb ∧
        index.lookup hb = some b ∧
        (versionWalk index versionBitsMedianSpan b).length = versionBitsMedianSpan)
    (hinv : VbInv dep index cache t e) : VbNow dep index cache t e := by
  have hw : minerConfirmationWindow = 10080 := rfl
  by_cases hsmall : e.height + 1 < minerConfirmationWindow
  · exact Or.inl hsmall
  rcases hboundary with hlt | ⟨hb, b, h1, h2, hmed⟩
  · exact absurd hlt hsmall
  refine Or.inr ⟨hb, b, h1, h2, ?_⟩
  by_cases hbd : (e.height + 1) % minerConfirmationWindow = 0
  · rw [hbd, Nat.sub_zero, ancestorHashAt, ite_eq_left rfl] at h1
    cases h1
    rw [hl] at h2
    cases h2
    rcases hinv with hlt | ⟨hj, a, g1, g2, g3⟩ | ⟨_, g⟩
    · exact versionBitsStateAt_isSome_step wf dep cache hl hmed (Or.inl hlt)
    · by_cases hlow : e.height < minerConfirmationWindow
      · exact versionBitsStateAt_isSome_step wf dep cache hl hmed (Or.inl hlow)
      · have htarget : e.height - 1 - e.height % minerConfirmationWindow = e.height - minerConfirmationWindow := by
          rw [hw] at hbd hlow ⊢
          omega
        rw [htarget] at g1
        obtain ⟨_, a', ha', hah⟩ := reachesDown_of_ancestor wf _ _ t e hj hl g1
        rw [g2] at ha'
        cases ha'
        have hfuel : e.height / minerConfirmationWindow = a.height / minerConfirmationWindow + 1 := by
          rw [hw] at hlow hah ⊢
          omega
        refine versionBitsStateAt_isSome_step wf dep cache hl hmed (Or.inr ⟨hj, a, g1, g2, ?_⟩)
        rw [hfuel]
        exact g3
    · exact g
  · rcases hinv with hlt | ⟨hj, a, g1, g2, g3⟩ | ⟨g, _⟩
    · exfalso
      rw [hw] at hbd hlt hsmall
      omega
    · have htarget : e.height - 1 - e.height % minerConfirmationWindow =
          e.height - (e.height + 1) % minerConfirmationWindow := by
        rw [hw] at hbd ⊢
        omega
      rw [htarget, h1] at g1
      cases g1
      rw [h2] at g2
      cases g2
      exact g3
    · exact absurd g hbd

/-- Each entry of an index is an entry of the index after an insertion under a new hash. -/
theorem subIndex_insert {index : HeaderIndex} {hash : Hash256} (new : IndexEntry)
    (hfresh : index.lookup hash = none) : SubIndex index (index.insert hash new) := by
  intro h e hl
  have hne : h ≠ hash := by
    intro heq
    rw [heq, hfresh] at hl
    cases hl
  rw [HeaderIndex.lookup_insert_of_ne _ _ _ _ hne]
  exact hl

/--
`VbNow` of the entry `e` gives `VbInv` of a new entry above it.
The new entry is under a hash that the index lacks. Its predecessor is `e`, and its height is the height of `e` plus one.
-/
theorem vbInv_child {dep : Deployment} {index : HeaderIndex} {cache : List (Hash256 × ThresholdState)}
    {t hash : Hash256} {e : IndexEntry} (wf : WellFormed .mainnet index) (hl : index.lookup t = some e)
    (enew : IndexEntry) (hfresh : index.lookup hash = none) (hprev : enew.prev = some t)
    (hheight : enew.height = e.height + 1) (hnow : VbNow dep index cache t e) :
    VbInv dep (index.insert hash enew) cache hash enew := by
  have hw : minerConfirmationWindow = 10080 := rfl
  by_cases hsmall : enew.height < minerConfirmationWindow
  · exact Or.inl hsmall
  rcases hnow with hlt | ⟨hb, b, h1, h2, h3⟩
  · exfalso
    omega
  have hsub := subIndex_insert enew hfresh
  have hne : t ≠ hash := by
    intro heq
    rw [heq, hfresh] at hl
    cases hl
  refine Or.inr (Or.inl ⟨hb, b, ?_, hsub hb b h2, ?_⟩)
  · have htarget : enew.height - 1 - enew.height % minerConfirmationWindow =
        e.height - (e.height + 1) % minerConfirmationWindow := by
      rw [hheight, hw]
      omega
    have hlow : e.height - (e.height + 1) % minerConfirmationWindow ≤ e.height := Nat.sub_le _ _
    rw [htarget, ancestorHashAt, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hprev, HeaderIndex.lookup_insert_of_ne _ _ _ _ hne, hl]
    rw [hheight, ancestorHashAt_insert_fresh index wf _ _ hfresh _ _ e hl]
    exact h1
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
    unfold VbAt
    rw [versionBitsStateAt_sub hsub dep _ _ cache _ hb b s hs]
    rfl

end DogeLib.Block
