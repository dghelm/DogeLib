module

public import DogeLib.Block.ValidateChain
public import DogeLib.Block.Proofs.HeaderSequence
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# The bounded version-bits walk

`versionBitsStateBounded` (in `DogeLib.Block.ValidateChain`) is Core's `GetStateFor` on the block index (SOURCES.md, D102).
It walks back from the aligned boundary only to a boundary whose state is known.
`versionBitsStateInIndex` is the full walk: it folds `thresholdStep` over every period from height 0.
This module relates the two.

- `versionBitsStateBounded_eq_full` (Theorem S): take a well-formed index in which the chain of the predecessor reaches height 0. There the bounded walk with the empty cache is the full walk. `versionBitsStateBounded_eq_full_of_cache` states the same for each correct cache, and `versionBitsStateBounded_eq_full_of_rooted` for an index without an anchor.
- `versionBitsStateBounded_extends` (the extension theorem): take a value of the bounded walk on an index, which can end at an anchor. It is the value of the full walk on each complete well-formed index that contains the first one. The supplied states must be correct for that second index.
- `versionBitsStateBounded_isSome_of_cached`: on a well-formed index, the walk has a value when a state is supplied at a period boundary that `ancestorHashAt` finds from the predecessor. So a chain above an anchor needs one supplied state and the entries above its boundary.

No theorem here has a hypothesis on the versions or the times of the entries.
`versionBitsStateBounded_not_active` (in `DogeLib.Block.Proofs.ValidateChain`) uses Theorem S on a quiet index.

## The proof

`versionChain` is the chain of an entry, oldest first, and `periodBoundary` is the boundary of one period of a chain.
`chainBoundaries_take` shows that `chainBoundaries` of the first `k` periods is `periodBoundary` at 0 to `k - 1`.
`ancestor_of_reaches` shows that `ancestorHashAt` finds each ancestor of an entry that reaches height 0.
The chain of the ancestor is then a prefix of the chain of the entry.
`boundary_data` shows that the median and the count that the bounded walk reads at a boundary are those of `periodBoundary`.
`versionBitsStateAt_eq_full` is the induction over the periods, for a general period of at least eleven blocks and a general threshold.
`versionBitsStateAt_sub` shows that a value of the walk stays the same on a larger index.
`reachesDown_of_ancestor`, `ancestorHashAt_trans` and `ancestor_of_reachesDown` give the entries between a predecessor and an ancestor that `ancestorHashAt` finds.

A supplied state is correct (`CacheCorrect`) when it is `versionBitsStateInIndex` of its entry.
No definition tests that condition, so each theorem with a cache takes it as a hypothesis.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Work

/-! ## The boundaries of a chain -/

/-- The boundary of period `i` of a chain: the median time of the last eleven entries of the period, and its signal count. -/
def periodBoundary (dep : Deployment) (period : Nat) (chain : List VbEntry) (i : Nat) : PeriodBoundary :=
  let p := (chain.drop (i * period)).take period
  ⟨medianTime (p.drop (period - versionBitsMedianSpan)), signalCount dep p⟩

/-- The boundaries of the first `k` periods of a chain are `periodBoundary` of the chain at 0 to `k - 1`. -/
theorem chainBoundaries_take (dep : Deployment) (period : Nat) (hp : 0 < period) (chain : List VbEntry)
    (k : Nat) (hk : k * period ≤ chain.length) :
    chainBoundaries dep period (chain.take (k * period)) = (List.range k).map (periodBoundary dep period chain) := by
  unfold chainBoundaries
  have hlen : (chain.take (k * period)).length / period = k := by
    rw [List.length_take, Nat.min_eq_left hk, Nat.mul_div_cancel _ hp]
  rw [hlen]
  apply List.map_congr_left
  intro i hi
  have hi' : i < k := List.mem_range.mp hi
  have hle : (i + 1) * period ≤ k * period := Nat.mul_le_mul_right _ hi'
  have hslice : ((chain.take (k * period)).drop (i * period)).take period =
      (chain.drop (i * period)).take period := by
    rw [List.drop_take, List.take_take]
    congr 1
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  simp only [periodBoundary, hslice]

/-- The boundaries of `k + 1` periods are those of `k` periods and then the boundary of period `k`. -/
theorem chainBoundaries_take_succ (dep : Deployment) (period : Nat) (hp : 0 < period) (chain : List VbEntry)
    (k : Nat) (hk : (k + 1) * period ≤ chain.length) :
    chainBoundaries dep period (chain.take ((k + 1) * period)) =
      chainBoundaries dep period (chain.take (k * period)) ++ [periodBoundary dep period chain k] := by
  have hk' : k * period ≤ chain.length := by
    rw [Nat.add_mul, Nat.one_mul] at hk
    omega
  rw [chainBoundaries_take dep period hp chain (k + 1) hk, chainBoundaries_take dep period hp chain k hk',
    List.range_succ, List.map_append, List.map_singleton]

/-! ## Walks in the index -/

/-- A walk with less fuel is a prefix of a walk with more. -/
theorem versionWalk_take (index : HeaderIndex) :
    ∀ (n m : Nat) (e : IndexEntry), n ≤ m → versionWalk index n e = (versionWalk index m e).take n
  | 0, _, _, _ => by simp [versionWalk]
  | n + 1, 0, _, h => by omega
  | n + 1, m + 1, e, h => by
    simp only [versionWalk, List.take_succ_cons]
    congr 1
    cases hp : e.prev.bind index.lookup with
    | none => simp
    | some parent => exact versionWalk_take index n m parent (by omega)

/-- The chain of an entry: the versions and times of the entry and its ancestors in the index, oldest first. -/
def versionChain (index : HeaderIndex) (e : IndexEntry) : List VbEntry :=
  (versionWalk index (e.height + 1) e).reverse

/-- The chain of the entry `e` in the index reaches height 0: its walk has `e.height + 1` entries. -/
def ReachesGenesis (index : HeaderIndex) (e : IndexEntry) : Prop :=
  (versionWalk index (e.height + 1) e).length = e.height + 1

/-- The chain of an entry that reaches height 0 has one entry for each height. -/
theorem versionChain_length {index : HeaderIndex} {e : IndexEntry} (hr : ReachesGenesis index e) :
    (versionChain index e).length = e.height + 1 := by
  rw [versionChain, List.length_reverse]
  exact hr

/-- The last `n` entries of the chain of `e`, oldest first, are the reversed walk of `n` entries from `e`. -/
theorem versionWalk_reverse_eq_drop {index : HeaderIndex} {e : IndexEntry} (hr : ReachesGenesis index e)
    (n : Nat) (hn : n ≤ e.height + 1) :
    (versionWalk index n e).reverse = (versionChain index e).drop (e.height + 1 - n) := by
  rw [versionWalk_take index n (e.height + 1) e hn, List.reverse_take, hr, versionChain]

/-- A walk of `n ≤ e.height + 1` entries from an entry that reaches height 0 has `n` entries. -/
theorem versionWalk_length_of_reaches {index : HeaderIndex} {e : IndexEntry} (hr : ReachesGenesis index e)
    (n : Nat) (hn : n ≤ e.height + 1) : (versionWalk index n e).length = n := by
  rw [versionWalk_take index n (e.height + 1) e hn, List.length_take, hr]
  omega

/--
The ancestor of an entry that reaches height 0, at each height up to its own.
`ancestorHashAt` gives a key, and the index has an entry `a` under it at that height.
`a` reaches height 0, and the chain of `a` is the first `k + 1` entries of the chain of `e`.
-/
theorem ancestor_of_reaches {index : HeaderIndex} (wf : WellFormed .mainnet index) (k : Nat) :
    ∀ (fuel : Nat) (h : Hash256) (e : IndexEntry), index.lookup h = some e → ReachesGenesis index e →
      e.height < fuel → k ≤ e.height →
      ∃ hk a, ancestorHashAt index fuel h e k = some hk ∧ index.lookup hk = some a ∧ a.height = k ∧
        ReachesGenesis index a ∧ versionChain index a = (versionChain index e).take (k + 1)
  | 0, _, _, _, _, hf, _ => by omega
  | fuel + 1, h, e, hl, hr, hf, hk => by
    rw [ancestorHashAt]
    by_cases heq : e.height = k
    · refine ⟨h, e, by simp [heq], hl, heq, hr, ?_⟩
      rw [List.take_of_length_le]
      rw [versionChain_length hr]; omega
    · rw [ite_eq_right heq, ite_eq_right (by omega)]
      cases hp : e.prev with
      | none =>
        exfalso
        have : versionWalk index (e.height + 1) e = [⟨e.header.nVersion, e.header.nTime⟩] := by
          simp [versionWalk, hp]
        have hlen := hr
        unfold ReachesGenesis at hlen
        rw [this] at hlen
        simp at hlen
        omega
      | some p =>
        obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink h e p hl hp
        have hwalk : versionWalk index (e.height + 1) e =
            ⟨e.header.nVersion, e.header.nTime⟩ :: versionWalk index (parent.height + 1) parent := by
          rw [hheight]
          simp [versionWalk, hp, hpl]
        have hrp : ReachesGenesis index parent := by
          have hlen := hr
          unfold ReachesGenesis at hlen ⊢
          rw [hwalk] at hlen
          simp at hlen
          omega
        obtain ⟨hk', a, h1, h2, h3, h4, h5⟩ :=
          ancestor_of_reaches wf k fuel p parent hpl hrp (by omega) (by omega)
        refine ⟨hk', a, by simp [hpl, h1], h2, h3, h4, ?_⟩
        rw [h5]
        have hchain : versionChain index e = versionChain index parent ++ [⟨e.header.nVersion, e.header.nTime⟩] := by
          simp [versionChain, hwalk]
        rw [hchain, List.take_append_of_le_length]
        rw [versionChain_length hrp]; omega

/-! ## The data of a boundary -/

/-- The full walk over the first `k` periods of a chain. -/
def fullWalkAt (dep : Deployment) (threshold period : Nat) (chain : List VbEntry) (k : Nat) : ThresholdState :=
  versionBitsWalk dep threshold (chainBoundaries dep period (chain.take (k * period)))

/-- The full walk over no period is `DEFINED`. -/
theorem fullWalkAt_zero (dep : Deployment) (threshold period : Nat) (chain : List VbEntry) :
    fullWalkAt dep threshold period chain 0 = .defined := by
  simp [fullWalkAt, chainBoundaries, versionBitsWalk]

/-- The full walk over `k + 1` periods is one step from the full walk over `k` periods. -/
theorem fullWalkAt_succ (dep : Deployment) (threshold period : Nat) (hp : 0 < period) (chain : List VbEntry)
    (k : Nat) (hk : (k + 1) * period ≤ chain.length) :
    fullWalkAt dep threshold period chain (k + 1) =
      thresholdStep dep threshold (fullWalkAt dep threshold period chain k) (periodBoundary dep period chain k) := by
  simp only [fullWalkAt, chainBoundaries_take_succ dep period hp chain k hk, versionBitsWalk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- `thresholdStep` reads the signal count only from `STARTED` before the timeout. -/
theorem thresholdStep_count (dep : Deployment) (threshold : Nat) (s : ThresholdState) (mtp : Int) (c : Nat)
    (h : s ≠ .started ∨ dep.timeout ≤ mtp) :
    thresholdStep dep threshold s ⟨mtp, c⟩ = thresholdStep dep threshold s ⟨mtp, 0⟩ := by
  unfold thresholdStep
  cases s <;> simp_all

/-- The median and the count of a boundary in the index are those of its period in its chain. -/
theorem boundary_data {index : HeaderIndex} (dep : Deployment) (period : Nat)
    (hperiod : versionBitsMedianSpan ≤ period) {b : IndexEntry} (hr : ReachesGenesis index b) (i : Nat)
    (hb : b.height + 1 = i * period + period) :
    versionBitsMedianInIndex index b = some (periodBoundary dep period (versionChain index b) i).mtp ∧
      versionBitsCountInIndex dep period index b =
        some (periodBoundary dep period (versionChain index b) i).conditionCount := by
  have hlen := versionChain_length hr
  have hslice : ((versionChain index b).drop (i * period)).take period = (versionChain index b).drop (i * period) := by
    rw [List.take_of_length_le]
    rw [List.length_drop, hlen]; omega
  constructor
  · unfold versionBitsMedianInIndex
    simp only [versionWalk_length_of_reaches hr versionBitsMedianSpan (by omega), ↓reduceIte,
      versionWalk_reverse_eq_drop hr versionBitsMedianSpan (by omega), periodBoundary, hslice, List.drop_drop]
    congr 3
    omega
  · unfold versionBitsCountInIndex
    simp only [versionWalk_length_of_reaches hr period (by omega), ↓reduceIte,
      versionWalk_reverse_eq_drop hr period (by omega), periodBoundary, hslice]
    congr 3
    omega

/-! ## The bounded walk on an index that reaches height 0 -/

/--
A cache whose states are those of `fullWalkAt`, for a general period and threshold.
Take a cached hash with an entry `e` in the index.
Its state is the full walk over the complete periods of the chain of `e`.
`CacheCorrect` is the form for mainnet.
-/
def CacheFull (dep : Deployment) (threshold period : Nat) (index : HeaderIndex)
    (cache : List (Hash256 × ThresholdState)) : Prop :=
  ∀ h s e, cache.lookup h = some s → index.lookup h = some e →
    s = fullWalkAt dep threshold period (versionChain index e) ((e.height + 1) / period)

/-- The empty cache meets `CacheFull`. -/
theorem cacheFull_nil (dep : Deployment) (threshold period : Nat) (index : HeaderIndex) :
    CacheFull dep threshold period index [] := by
  intro h s e hc
  simp at hc

/--
On a well-formed index, at a boundary whose chain reaches height 0, `versionBitsStateAt` with a correct cache and enough fuel is the full walk.
The boundary `b` ends period `i`: its height plus one is `(i + 1) * period`.
-/
theorem versionBitsStateAt_eq_full {index : HeaderIndex} (wf : WellFormed .mainnet index) (dep : Deployment)
    (threshold period : Nat) (hperiod : versionBitsMedianSpan ≤ period) (cache : List (Hash256 × ThresholdState))
    (hcache : CacheFull dep threshold period index cache) :
    ∀ (i fuel : Nat) (h : Hash256) (b : IndexEntry), index.lookup h = some b → ReachesGenesis index b →
      b.height + 1 = i * period + period → i < fuel →
      versionBitsStateAt dep threshold period index cache fuel h b =
        some (fullWalkAt dep threshold period (versionChain index b) (i + 1)) := by
  have hp : 0 < period := by
    have : 0 < versionBitsMedianSpan := by decide
    omega
  intro i
  induction i with
  | zero =>
    intro fuel h b hl hr hb hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlen := versionChain_length hr
    have hdiv : (b.height + 1) / period = 0 + 1 := by
      rw [hb]; simp [Nat.div_self hp]
    obtain ⟨hmed, hcount⟩ := boundary_data dep period hperiod hr 0 hb
    have hsucc := fullWalkAt_succ dep threshold period hp (versionChain index b) 0 (by rw [hlen]; omega)
    rw [versionBitsStateAt]
    cases hc : cache.lookup h with
    | some s => rw [hcache h s b hc hl, hdiv]
    | none =>
      simp only [hmed, hsucc, fullWalkAt_zero]
      have hlt : b.height < period := by omega
      generalize periodBoundary dep period (versionChain index b) 0 = pb at hcount ⊢
      by_cases hstart : pb.mtp < dep.startTime
      · simp [hstart, thresholdStep]
      · simp only [hstart, ↓reduceIte, hlt]
        rw [← thresholdStep_count dep threshold .defined pb.mtp pb.conditionCount (Or.inl (by decide))]
  | succ j ih =>
    intro fuel h b hl hr hb hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlen := versionChain_length hr
    have hdiv : (b.height + 1) / period = j + 1 + 1 := by
      rw [hb, ← Nat.succ_mul, Nat.mul_div_cancel _ hp]
    obtain ⟨hmed, hcount⟩ := boundary_data dep period hperiod hr (j + 1) hb
    have hsucc := fullWalkAt_succ dep threshold period hp (versionChain index b) (j + 1)
      (by rw [hlen, Nat.succ_mul]; omega)
    rw [versionBitsStateAt]
    cases hc : cache.lookup h with
    | some s => rw [hcache h s b hc hl, hdiv]
    | none =>
      have hge : ¬ b.height < period := by
        rw [Nat.succ_mul] at hb
        omega
      obtain ⟨hk, a, h1, h2, h3, h4, h5⟩ := ancestor_of_reaches wf (b.height - period) (b.height + 1) h b hl hr
        (by omega) (by omega)
      have ha : a.height + 1 = j * period + period := by
        rw [Nat.succ_mul] at hb
        omega
      have hrec := ih fuel hk a h2 h4 ha (by omega)
      have hprev : fullWalkAt dep threshold period (versionChain index a) (j + 1) =
          fullWalkAt dep threshold period (versionChain index b) (j + 1) := by
        have : b.height - period + 1 = (j + 1) * period := by
          rw [Nat.succ_mul]; omega
        simp only [fullWalkAt, h5, this, List.take_take, Nat.min_self]
      simp only [hmed, hsucc, hge, ↓reduceIte, h1, h2, hrec, hprev]
      generalize periodBoundary dep period (versionChain index b) (j + 1) = pb at hcount ⊢
      generalize fullWalkAt dep threshold period (versionChain index b) (j + 1) = s0
      by_cases hstart : pb.mtp < dep.startTime
      · simp [hstart, thresholdStep]
      · simp only [hstart, ↓reduceIte]
        cases s0 with
        | started =>
          by_cases hto : dep.timeout ≤ pb.mtp
          · simp [hto, thresholdStep, hstart]
          · simp [hto, hcount, thresholdStep, hstart]
        | defined => simp only; rw [← thresholdStep_count dep threshold _ pb.mtp pb.conditionCount (Or.inl (by decide))]
        | lockedIn => simp only; rw [← thresholdStep_count dep threshold _ pb.mtp pb.conditionCount (Or.inl (by decide))]
        | active => simp only; rw [← thresholdStep_count dep threshold _ pb.mtp pb.conditionCount (Or.inl (by decide))]
        | failed => simp only; rw [← thresholdStep_count dep threshold _ pb.mtp pb.conditionCount (Or.inl (by decide))]

/-! ## Theorem S: the bounded walk is the full walk -/

/--
A cache of supplied states that are correct for an index.
For each cached hash with an entry `e` in the index, `versionBitsStateInIndex` of `e` has a value, and the cached state is that value.
`versionBitsStateInIndex` of an entry is the state for the block after it, which is also the state that `GetStateFor` holds at its aligned boundary.
The empty cache is correct for every index.
-/
def CacheCorrect (dep : Deployment) (index : HeaderIndex) (cache : List (Hash256 × ThresholdState)) : Prop :=
  ∀ h s e, cache.lookup h = some s → index.lookup h = some e → versionBitsStateInIndex dep index e = some s

/-- The empty cache is correct. -/
theorem cacheCorrect_nil (dep : Deployment) (index : HeaderIndex) : CacheCorrect dep index [] := by
  intro h s e hc
  simp at hc

/-- On an entry that reaches height 0, `versionBitsStateInIndex` is the full walk over the complete periods of its chain. -/
theorem versionBitsStateInIndex_eq_fullWalkAt {index : HeaderIndex} (dep : Deployment) {e : IndexEntry}
    (hr : ReachesGenesis index e) :
    versionBitsStateInIndex dep index e = some (fullWalkAt dep ruleChangeActivationThreshold
      minerConfirmationWindow (versionChain index e) ((e.height + 1) / minerConfirmationWindow)) := by
  unfold ReachesGenesis at hr
  simp only [versionBitsStateInIndex, hr, ↓reduceIte, fullWalkAt, versionBitsStateFull, versionChain]

/-- A correct cache meets `CacheFull` at the mainnet period and threshold. -/
theorem cacheFull_of_correct {dep : Deployment} {index : HeaderIndex} {cache : List (Hash256 × ThresholdState)}
    (hcache : CacheCorrect dep index cache) :
    CacheFull dep ruleChangeActivationThreshold minerConfirmationWindow index cache := by
  intro h s e hc hl
  have hv := hcache h s e hc hl
  have hr : ReachesGenesis index e := by
    unfold versionBitsStateInIndex at hv
    by_cases hlen : (versionWalk index (e.height + 1) e).length = e.height + 1
    · exact hlen
    · simp [hlen] at hv
  rw [versionBitsStateInIndex_eq_fullWalkAt dep hr] at hv
  exact (Option.some.inj hv).symm

/--
Theorem S, with a cache.
Take a well-formed index, an entry `prev` under `hash` whose chain reaches height 0, and a cache that is correct for the index.
Then the bounded walk has a value, and it is `versionBitsStateInIndex`: the full walk from height 0.
The statement holds for every deployment, with no condition on the versions or the times of the entries.
-/
@[theorem_tag property]
theorem versionBitsStateBounded_eq_full_of_cache {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (dep : Deployment) {cache : List (Hash256 × ThresholdState)} (hcache : CacheCorrect dep index cache)
    {hash : Hash256} {prev : IndexEntry} (hl : index.lookup hash = some prev)
    (hreach : (versionWalk index (prev.height + 1) prev).length = prev.height + 1) :
    versionBitsStateBounded dep index cache hash prev = versionBitsStateInIndex dep index prev := by
  have hr : ReachesGenesis index prev := hreach
  rw [versionBitsStateInIndex_eq_fullWalkAt dep hr]
  unfold versionBitsStateBounded
  by_cases hsmall : prev.height + 1 < minerConfirmationWindow
  · have hdiv : (prev.height + 1) / minerConfirmationWindow = 0 := Nat.div_eq_of_lt hsmall
    simp only [hsmall, ↓reduceIte, hdiv, fullWalkAt_zero]
  · simp only [hsmall, ↓reduceIte]
    have hsmall' : ¬ prev.height + 1 < 10080 := hsmall
    obtain ⟨hk, a, h1, h2, h3, h4, h5⟩ := ancestor_of_reaches wf
      (prev.height - (prev.height + 1) % minerConfirmationWindow) (prev.height + 1) hash prev hl hr
      (by omega) (by omega)
    have h3' : a.height = prev.height - (prev.height + 1) % 10080 := h3
    have ha : a.height + 1 = ((prev.height + 1) / minerConfirmationWindow - 1) * minerConfirmationWindow +
        minerConfirmationWindow := by
      simp only [minerConfirmationWindow]
      omega
    have hfuel : (prev.height + 1) / minerConfirmationWindow - 1 < a.height / minerConfirmationWindow + 1 := by
      simp only [minerConfirmationWindow]
      omega
    have hrec := versionBitsStateAt_eq_full wf dep ruleChangeActivationThreshold minerConfirmationWindow
      (by decide) cache (cacheFull_of_correct hcache) ((prev.height + 1) / minerConfirmationWindow - 1)
      (a.height / minerConfirmationWindow + 1) hk a h2 h4 ha hfuel
    simp only [h1, h2, hrec]
    have hone : (prev.height + 1) / minerConfirmationWindow - 1 + 1 = (prev.height + 1) / minerConfirmationWindow := by
      simp only [minerConfirmationWindow]
      omega
    have htake : prev.height - (prev.height + 1) % minerConfirmationWindow + 1 =
        (prev.height + 1) / minerConfirmationWindow * minerConfirmationWindow := by
      simp only [minerConfirmationWindow]
      omega
    simp only [fullWalkAt, h5, hone, htake, List.take_take, Nat.min_self]

/--
Theorem S: on an index that reaches height 0, the bounded walk is the full walk.

Take a well-formed index and an entry `prev` under `hash` whose walk has `prev.height + 1` entries.
That is the condition under which `versionBitsStateInIndex` has a value.
Then `versionBitsStateBounded` with the empty cache has the same value.
The statement holds for every deployment, with no condition on the versions or the times of the entries.
-/
@[theorem_tag property]
theorem versionBitsStateBounded_eq_full {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (dep : Deployment) {hash : Hash256} {prev : IndexEntry} (hl : index.lookup hash = some prev)
    (hreach : (versionWalk index (prev.height + 1) prev).length = prev.height + 1) :
    versionBitsStateBounded dep index [] hash prev = versionBitsStateInIndex dep index prev :=
  versionBitsStateBounded_eq_full_of_cache wf dep (cacheCorrect_nil dep index) hl hreach

/--
Theorem S for an index without an anchor.
Take a well-formed index in which each entry without a predecessor is at height 0.
There the bounded walk with the empty cache is `versionBitsStateInIndex` for every entry.
-/
@[theorem_tag property]
theorem versionBitsStateBounded_eq_full_of_rooted {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (rooted : ∀ hash entry, index.lookup hash = some entry → entry.prev = none → entry.height = 0)
    (dep : Deployment) {hash : Hash256} {prev : IndexEntry} (hl : index.lookup hash = some prev) :
    versionBitsStateBounded dep index [] hash prev = versionBitsStateInIndex dep index prev := by
  refine versionBitsStateBounded_eq_full wf dep hl ?_
  have : ∀ (n : Nat) (hash : Hash256) (entry : IndexEntry), index.lookup hash = some entry → entry.height = n →
      (versionWalk index (n + 1) entry).length = n + 1 := by
    intro n
    induction n with
    | zero =>
      intro hash entry _ _
      simp only [versionWalk]
      split <;> simp
    | succ n ih =>
      intro hash entry hl hh
      cases hp : entry.prev with
      | none => have := rooted hash entry hl hp; omega
      | some p =>
        obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink hash entry p hl hp
        rw [versionWalk]
        simp only [hp, Option.bind_some, hpl, List.length_cons, ih p parent hpl (by omega)]
  exact this prev.height hash prev hl rfl

/-! ## A larger index -/

/-- Each entry of `index` is an entry of `index'` under the same hash. -/
def SubIndex (index index' : HeaderIndex) : Prop :=
  ∀ h e, index.lookup h = some e → index'.lookup h = some e

/-- A walk that has all of its entries in an index is the same walk in a larger index. -/
theorem versionWalk_sub {index index' : HeaderIndex} (hsub : SubIndex index index') :
    ∀ (n : Nat) (e : IndexEntry), (versionWalk index n e).length = n →
      versionWalk index' n e = versionWalk index n e
  | 0, _, _ => rfl
  | n + 1, e, hlen => by
    simp only [versionWalk] at hlen ⊢
    congr 1
    cases hp : e.prev.bind index.lookup with
    | none =>
      rw [hp] at hlen
      have hn : n = 0 := by simpa using hlen.symm
      subst hn
      cases e.prev.bind index'.lookup <;> rfl
    | some parent =>
      rw [hp] at hlen
      have hp' : e.prev.bind index'.lookup = some parent := by
        cases hprev : e.prev with
        | none => rw [hprev] at hp; cases hp
        | some p =>
          rw [hprev] at hp
          simpa using hsub p parent (by simpa using hp)
      rw [hp']
      exact versionWalk_sub hsub n parent (by simpa using hlen)

/-- An ancestor that `ancestorHashAt` finds in an index is the one that it finds in a larger index. -/
theorem ancestorHashAt_sub {index index' : HeaderIndex} (hsub : SubIndex index index') (k : Nat) :
    ∀ (fuel : Nat) (h : Hash256) (e : IndexEntry) (x : Hash256), ancestorHashAt index fuel h e k = some x →
      ancestorHashAt index' fuel h e k = some x
  | 0, _, _, _, hx => by simp [ancestorHashAt] at hx
  | fuel + 1, h, e, x, hx => by
    rw [ancestorHashAt] at hx ⊢
    split
    · simpa [*] using hx
    · rename_i hne
      rw [ite_eq_right hne] at hx
      split
      · rename_i hlt
        simp [hlt] at hx
      · rename_i hge
        rw [ite_eq_right hge] at hx
        cases hp : e.prev with
        | none => simp [hp] at hx
        | some p =>
          simp only [hp] at hx ⊢
          cases hpl : index.lookup p with
          | none => simp [hpl] at hx
          | some parent =>
            simp only [hpl] at hx
            simp only [hsub p parent hpl]
            exact ancestorHashAt_sub hsub k fuel p parent x hx

/-- A value of `versionBitsStateAt` on an index is its value on a larger index, with the same cache. -/
theorem versionBitsStateAt_sub {index index' : HeaderIndex} (hsub : SubIndex index index') (dep : Deployment)
    (threshold period : Nat) (cache : List (Hash256 × ThresholdState)) :
    ∀ (fuel : Nat) (h : Hash256) (b : IndexEntry) (s : ThresholdState),
      versionBitsStateAt dep threshold period index cache fuel h b = some s →
      versionBitsStateAt dep threshold period index' cache fuel h b = some s
  | 0, _, _, _, hs => by simp [versionBitsStateAt] at hs
  | fuel + 1, h, b, s, hs => by
    rw [versionBitsStateAt] at hs ⊢
    cases hc : cache.lookup h with
    | some s' => simpa [hc] using hs
    | none =>
      simp only [hc] at hs ⊢
      have hmedian : ∀ m, versionBitsMedianInIndex index b = some m → versionBitsMedianInIndex index' b = some m := by
        intro m hm
        unfold versionBitsMedianInIndex at hm ⊢
        by_cases hlen : (versionWalk index versionBitsMedianSpan b).length = versionBitsMedianSpan
        · rw [versionWalk_sub hsub _ b hlen]; exact hm
        · simp [hlen] at hm
      have hcount : ∀ c, versionBitsCountInIndex dep period index b = some c →
          versionBitsCountInIndex dep period index' b = some c := by
        intro c hm
        unfold versionBitsCountInIndex at hm ⊢
        by_cases hlen : (versionWalk index period b).length = period
        · rw [versionWalk_sub hsub _ b hlen]; exact hm
        · simp [hlen] at hm
      cases hm : versionBitsMedianInIndex index b with
      | none => simp [hm] at hs
      | some mtp =>
        simp only [hm, hmedian mtp hm] at hs ⊢
        by_cases hstart : mtp < dep.startTime
        · simpa [hstart] using hs
        · simp only [hstart, ↓reduceIte] at hs ⊢
          have finish : ∀ s0 : ThresholdState,
              (match some s0 with
                | none => none
                | some .started =>
                  if dep.timeout ≤ mtp then some .failed
                  else
                    match versionBitsCountInIndex dep period index b with
                    | none => none
                    | some count => some (if threshold ≤ count then .lockedIn else .started)
                | some s => some (thresholdStep dep threshold s ⟨mtp, 0⟩)) = some s →
              (match some s0 with
                | none => none
                | some .started =>
                  if dep.timeout ≤ mtp then some .failed
                  else
                    match versionBitsCountInIndex dep period index' b with
                    | none => none
                    | some count => some (if threshold ≤ count then .lockedIn else .started)
                | some s => some (thresholdStep dep threshold s ⟨mtp, 0⟩)) = some s := by
            intro s0 h0
            cases s0 with
            | started =>
              simp only at h0 ⊢
              by_cases hto : dep.timeout ≤ mtp
              · simpa [hto] using h0
              · simp only [hto, ↓reduceIte] at h0 ⊢
                cases hcn : versionBitsCountInIndex dep period index b with
                | none => simp [hcn] at h0
                | some c => rw [hcn] at h0; rw [hcount c hcn]; exact h0
            | defined => exact h0
            | lockedIn => exact h0
            | active => exact h0
            | failed => exact h0
          by_cases hlt : b.height < period
          · simp only [hlt, ↓reduceIte] at hs ⊢
            exact finish .defined hs
          · simp only [hlt, ↓reduceIte] at hs ⊢
            cases ha : ancestorHashAt index (b.height + 1) h b (b.height - period) with
            | none => simp [ha] at hs
            | some hk =>
              simp only [ha, ancestorHashAt_sub hsub _ _ h b hk ha] at hs ⊢
              cases hlk : index.lookup hk with
              | none => simp [hlk] at hs
              | some b' =>
                simp only [hlk, hsub hk b' hlk] at hs ⊢
                cases hrec : versionBitsStateAt dep threshold period index cache fuel hk b' with
                | none => simp [hrec] at hs
                | some s0 =>
                  simp only [hrec, versionBitsStateAt_sub hsub dep threshold period cache fuel hk b' s0 hrec] at hs ⊢
                  exact finish s0 hs

/-- A value of the bounded walk on an index is its value on a larger index, with the same cache. -/
theorem versionBitsStateBounded_sub {index index' : HeaderIndex} (hsub : SubIndex index index') (dep : Deployment)
    (cache : List (Hash256 × ThresholdState)) (hash : Hash256) (prev : IndexEntry) (s : ThresholdState)
    (hs : versionBitsStateBounded dep index cache hash prev = some s) :
    versionBitsStateBounded dep index' cache hash prev = some s := by
  unfold versionBitsStateBounded at hs ⊢
  by_cases hsmall : prev.height + 1 < minerConfirmationWindow
  · simpa [hsmall] using hs
  · simp only [hsmall, ↓reduceIte] at hs ⊢
    cases ha : ancestorHashAt index (prev.height + 1) hash prev
        (prev.height - (prev.height + 1) % minerConfirmationWindow) with
    | none => simp [ha] at hs
    | some hk =>
      simp only [ha, ancestorHashAt_sub hsub _ _ hash prev hk ha] at hs ⊢
      cases hlk : index.lookup hk with
      | none => simp [hlk] at hs
      | some b =>
        simp only [hlk, hsub hk b hlk] at hs ⊢
        exact versionBitsStateAt_sub hsub dep _ _ cache _ hk b s hs

/--
The extension theorem: a value of the bounded walk above an anchor is the value of the full walk on each complete index that extends it.
The supplied states must be correct on that complete index.

Let each entry of `index` be an entry of `index'` under the same hash.
Let `index'` be well formed, and let the chain of `prev` in `index'` reach height 0.
Let `cache` be correct for `index'`: each cached state is `versionBitsStateInIndex` of its entry in `index'`.
If the bounded walk on `index` with `cache` gives the state `s`, then `versionBitsStateInIndex` of `prev` in `index'` is `s`.

`index` need not be well formed, and it can end at an anchor.
The theorem says nothing when the walk gives `none`, and nothing about a cache that is not correct.
With `index' = index` and the empty cache it is one direction of `versionBitsStateBounded_eq_full`.
-/
@[theorem_tag property]
theorem versionBitsStateBounded_extends {index index' : HeaderIndex} (hsub : SubIndex index index')
    (wf : WellFormed .mainnet index') (dep : Deployment) {cache : List (Hash256 × ThresholdState)}
    (hcache : CacheCorrect dep index' cache) {hash : Hash256} {prev : IndexEntry}
    (hl : index'.lookup hash = some prev)
    (hreach : (versionWalk index' (prev.height + 1) prev).length = prev.height + 1)
    {s : ThresholdState} (hs : versionBitsStateBounded dep index cache hash prev = some s) :
    versionBitsStateInIndex dep index' prev = some s := by
  rw [← versionBitsStateBounded_eq_full_of_cache wf dep hcache hl hreach]
  exact versionBitsStateBounded_sub hsub dep cache hash prev s hs

/-! ## A supplied state is enough -/

/-- The walk from `e` has an entry for each height from `e.height` down to `k`. -/
def ReachesDown (index : HeaderIndex) (e : IndexEntry) (k : Nat) : Prop :=
  (versionWalk index (e.height - k + 1) e).length = e.height - k + 1

/-- A walk of `n` entries from an entry that reaches down to height `k` has `n` entries, for `n ≤ e.height - k + 1`. -/
theorem versionWalk_length_of_reachesDown {index : HeaderIndex} {e : IndexEntry} {k : Nat}
    (hr : ReachesDown index e k) (n : Nat) (hn : n ≤ e.height - k + 1) :
    (versionWalk index n e).length = n := by
  rw [versionWalk_take index n (e.height - k + 1) e hn, List.length_take, hr]
  omega

/-- An entry whose ancestor at height `k` the index finds reaches down to `k`, and the index has that ancestor at height `k`. -/
theorem reachesDown_of_ancestor {index : HeaderIndex} (wf : WellFormed .mainnet index) (k : Nat) :
    ∀ (fuel : Nat) (h : Hash256) (e : IndexEntry) (hk : Hash256), index.lookup h = some e →
      ancestorHashAt index fuel h e k = some hk →
      ReachesDown index e k ∧ ∃ a, index.lookup hk = some a ∧ a.height = k
  | 0, _, _, _, _, hx => by simp [ancestorHashAt] at hx
  | fuel + 1, h, e, hk, hl, hx => by
    rw [ancestorHashAt] at hx
    by_cases heq : e.height = k
    · rw [ite_eq_left heq] at hx
      cases hx
      refine ⟨?_, e, hl, heq⟩
      unfold ReachesDown
      rw [heq, Nat.sub_self]
      simp only [versionWalk]
      split <;> simp
    · rw [ite_eq_right heq] at hx
      by_cases hlt : e.height < k
      · rw [ite_eq_left hlt] at hx
        cases hx
      · rw [ite_eq_right hlt] at hx
        cases hp : e.prev with
        | none => simp [hp] at hx
        | some p =>
          simp only [hp] at hx
          cases hpl : index.lookup p with
          | none => simp [hpl] at hx
          | some parent =>
            simp only [hpl] at hx
            obtain ⟨_, parent', hpl', hheight⟩ := wf.prevLink h e p hl hp
            rw [hpl] at hpl'
            cases hpl'
            obtain ⟨hrp, a, ha, hak⟩ := reachesDown_of_ancestor wf k fuel p parent hk hpl hx
            refine ⟨?_, a, ha, hak⟩
            unfold ReachesDown at hrp ⊢
            have hstep : e.height - k + 1 = (parent.height - k + 1) + 1 := by omega
            rw [hstep, versionWalk]
            simp only [hp, Option.bind_some, hpl, List.length_cons, hrp]

/-- With fuel above the height of the entry, `ancestorHashAt` does not depend on the fuel. -/
theorem ancestorHashAt_fuel {index : HeaderIndex} (wf : WellFormed .mainnet index) (k : Nat) :
    ∀ (f1 f2 : Nat) (h : Hash256) (e : IndexEntry), index.lookup h = some e → e.height < f1 → e.height < f2 →
      ancestorHashAt index f1 h e k = ancestorHashAt index f2 h e k
  | 0, _, _, _, _, h1, _ => by omega
  | _ + 1, 0, _, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, h, e, hl, h1, h2 => by
    rw [ancestorHashAt, ancestorHashAt]
    split
    · rfl
    · split
      · rfl
      · cases hp : e.prev with
        | none => rfl
        | some p =>
          dsimp only
          cases hpl : index.lookup p with
          | none => rfl
          | some parent =>
            dsimp only
            obtain ⟨_, parent', hpl', hheight⟩ := wf.prevLink h e p hl hp
            rw [hpl] at hpl'
            cases hpl'
            exact ancestorHashAt_fuel wf k f1 f2 p parent hpl (by omega) (by omega)

/--
The ancestor of an ancestor is an ancestor.
If `ancestorHashAt` finds the entry `a` at height `j` from `e`, then from `a` it finds what it finds from `e`, at each height `k ≤ j`.
-/
theorem ancestorHashAt_trans {index : HeaderIndex} (wf : WellFormed .mainnet index) (j k : Nat) (hkj : k ≤ j) :
    ∀ (fuel : Nat) (h : Hash256) (e : IndexEntry) (hj : Hash256) (a : IndexEntry), index.lookup h = some e →
      e.height < fuel → ancestorHashAt index fuel h e j = some hj → index.lookup hj = some a →
      ancestorHashAt index (a.height + 1) hj a k = ancestorHashAt index fuel h e k
  | 0, _, _, _, _, _, hf, _, _ => by omega
  | fuel + 1, h, e, hj, a, hl, hf, hx, ha => by
    rw [ancestorHashAt] at hx
    by_cases heq : e.height = j
    · rw [ite_eq_left heq] at hx
      cases hx
      rw [hl] at ha
      cases ha
      exact ancestorHashAt_fuel wf k _ _ h e hl (by omega) hf
    · rw [ite_eq_right heq] at hx
      by_cases hlt : e.height < j
      · rw [ite_eq_left hlt] at hx
        cases hx
      · rw [ite_eq_right hlt] at hx
        cases hp : e.prev with
        | none => simp [hp] at hx
        | some p =>
          simp only [hp] at hx
          cases hpl : index.lookup p with
          | none => simp [hpl] at hx
          | some parent =>
            simp only [hpl] at hx
            obtain ⟨_, parent', hpl', hheight⟩ := wf.prevLink h e p hl hp
            rw [hpl] at hpl'
            cases hpl'
            rw [ancestorHashAt_trans wf j k hkj fuel p parent hj a hpl (by omega) hx ha]
            conv => rhs; rw [ancestorHashAt]
            rw [ite_eq_right (by omega : ¬ e.height = k), ite_eq_right (by omega : ¬ e.height < k)]
            simp only [hp, hpl]

/-- The ancestor at each height from `k` up to the height of an entry that reaches down to `k`. It reaches down to `k` too. -/
theorem ancestor_of_reachesDown {index : HeaderIndex} (wf : WellFormed .mainnet index) (j k : Nat) (hkj : k ≤ j) :
    ∀ (fuel : Nat) (h : Hash256) (e : IndexEntry), index.lookup h = some e → ReachesDown index e k →
      e.height < fuel → j ≤ e.height →
      ∃ hj a, ancestorHashAt index fuel h e j = some hj ∧ index.lookup hj = some a ∧ a.height = j ∧
        ReachesDown index a k
  | 0, _, _, _, _, hf, _ => by omega
  | fuel + 1, h, e, hl, hr, hf, hje => by
    rw [ancestorHashAt]
    by_cases heq : e.height = j
    · exact ⟨h, e, by simp [heq], hl, heq, hr⟩
    · rw [ite_eq_right heq, ite_eq_right (by omega)]
      cases hp : e.prev with
      | none =>
        exfalso
        unfold ReachesDown at hr
        have hstep : e.height - k + 1 = (e.height - k - 1 + 1) + 1 := by omega
        rw [hstep, versionWalk] at hr
        simp [hp] at hr
      | some p =>
        obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink h e p hl hp
        have hrp : ReachesDown index parent k := by
          unfold ReachesDown at hr ⊢
          have hstep : e.height - k + 1 = (parent.height - k + 1) + 1 := by omega
          rw [hstep, versionWalk] at hr
          simpa [hp, hpl] using hr
        obtain ⟨hj, a, h1, h2, h3, h4⟩ := ancestor_of_reachesDown wf j k hkj fuel p parent hpl hrp (by omega) (by omega)
        exact ⟨hj, a, by simp [hpl, h1], h2, h3, h4⟩

/--
`versionBitsStateAt` has a value at a boundary that is `m` periods above a boundary with a supplied state.
The index is well formed, and `ancestorHashAt` finds the supplied boundary from `b`, so the index has every entry between the two.
-/
theorem versionBitsStateAt_isSome_of_cached {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (dep : Deployment) (threshold period : Nat) (hperiod : versionBitsMedianSpan ≤ period)
    (cache : List (Hash256 × ThresholdState)) (k : Nat) (hk : Hash256) (s : ThresholdState)
    (hcached : cache.lookup hk = some s) :
    ∀ (m fuel : Nat) (h : Hash256) (b : IndexEntry), index.lookup h = some b → b.height = k + m * period →
      ancestorHashAt index (b.height + 1) h b k = some hk → m < fuel →
      (versionBitsStateAt dep threshold period index cache fuel h b).isSome = true := by
  have hp : 0 < period := by
    have : 0 < versionBitsMedianSpan := by decide
    omega
  intro m
  induction m with
  | zero =>
    intro fuel h b hl hb hanc hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hbk : b.height = k := by simpa using hb
    rw [ancestorHashAt, ite_eq_left hbk] at hanc
    cases hanc
    rw [versionBitsStateAt, hcached]
    rfl
  | succ n ih =>
    intro fuel h b hl hb hanc hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hge : k + period ≤ b.height := by
      rw [hb, Nat.succ_mul]
      omega
    obtain ⟨hr, _⟩ := reachesDown_of_ancestor wf k _ h b hk hl hanc
    rw [versionBitsStateAt]
    cases hc : cache.lookup h with
    | some s' => rfl
    | none =>
      have hmed : (versionWalk index versionBitsMedianSpan b).length = versionBitsMedianSpan :=
        versionWalk_length_of_reachesDown hr _ (by omega)
      have hcount : (versionWalk index period b).length = period :=
        versionWalk_length_of_reachesDown hr _ (by omega)
      simp only [versionBitsMedianInIndex, hmed, ↓reduceIte, versionBitsCountInIndex, hcount]
      split
      · rfl
      · have hnlt : ¬ b.height < period := by omega
        obtain ⟨hj, a, h1, h2, h3, _⟩ := ancestor_of_reachesDown wf (b.height - period) k (by omega)
          (b.height + 1) h b hl hr (by omega) (by omega)
        have ha : a.height = k + n * period := by
          rw [h3, hb, Nat.succ_mul]
          omega
        have hanc' : ancestorHashAt index (a.height + 1) hj a k = some hk := by
          rw [ancestorHashAt_trans wf (b.height - period) k (by omega) (b.height + 1) h b hj a hl (by omega) h1 h2]
          exact hanc
        have hrec := ih fuel hj a h2 ha hanc' (by omega)
        simp only [hnlt, ↓reduceIte, h1, h2]
        cases hs0 : versionBitsStateAt dep threshold period index cache fuel hj a with
        | none => rw [hs0] at hrec; cases hrec
        | some s0 =>
          cases s0 with
          | started =>
            dsimp only
            split <;> rfl
          | defined => rfl
          | lockedIn => rfl
          | active => rfl
          | failed => rfl

/--
Above an anchor, a supplied state at a boundary that the index reaches is enough for the bounded walk.

Take a well-formed index and an entry `prev` under `hash`.
Let `k` be the height of a period boundary, so that `k + 1` is a multiple of 10,080, and let `ancestorHashAt` find the ancestor of `prev` at height `k`, under the hash `hk`.
Then the index has every entry from `prev` down to height `k`.
If `cache` has a state under `hk`, the bounded walk of `prev` has a value.

The index can end at an anchor at height `k` or below it.
The theorem says that the walk has a value, and not which one: `versionBitsStateBounded_extends` states the value for a correct supplied state.
The walk can also have a value without a supplied state, when it reaches a boundary whose median time is below the start time.
-/
@[theorem_tag property]
theorem versionBitsStateBounded_isSome_of_cached {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (dep : Deployment) {cache : List (Hash256 × ThresholdState)} {hash : Hash256} {prev : IndexEntry}
    (hl : index.lookup hash = some prev) {k : Nat} {hk : Hash256} {s : ThresholdState}
    (hboundary : (k + 1) % minerConfirmationWindow = 0)
    (hanc : ancestorHashAt index (prev.height + 1) hash prev k = some hk)
    (hcached : cache.lookup hk = some s) :
    (versionBitsStateBounded dep index cache hash prev).isSome = true := by
  unfold versionBitsStateBounded
  by_cases hsmall : prev.height + 1 < minerConfirmationWindow
  · simp [hsmall]
  · simp only [hsmall, ↓reduceIte]
    have hsmall' : ¬ prev.height + 1 < 10080 := hsmall
    have hboundary' : (k + 1) % 10080 = 0 := hboundary
    obtain ⟨hr, ak, hak, hakh⟩ := reachesDown_of_ancestor wf k _ hash prev hk hl hanc
    have hkle : k ≤ prev.height := by
      unfold ReachesDown at hr
      by_cases hle : k ≤ prev.height
      · exact hle
      · exfalso
        rw [ancestorHashAt] at hanc
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hanc
        cases hanc
    have hkal : k ≤ prev.height - (prev.height + 1) % minerConfirmationWindow := by
      simp only [minerConfirmationWindow]
      omega
    obtain ⟨hj, a, h1, h2, h3, _⟩ := ancestor_of_reachesDown wf
      (prev.height - (prev.height + 1) % minerConfirmationWindow) k hkal (prev.height + 1) hash prev hl hr
      (by omega) (by omega)
    have h3' : a.height = prev.height - (prev.height + 1) % 10080 := h3
    simp only [h1, h2]
    have hanc' : ancestorHashAt index (a.height + 1) hj a k = some hk := by
      rw [ancestorHashAt_trans wf _ k hkal (prev.height + 1) hash prev hj a hl (by omega) h1 h2]
      exact hanc
    refine versionBitsStateAt_isSome_of_cached wf dep ruleChangeActivationThreshold minerConfirmationWindow
      (by decide) cache k hk s hcached ((a.height - k) / minerConfirmationWindow) _ hj a h2 ?_ hanc' ?_
    · simp only [minerConfirmationWindow]
      omega
    · simp only [minerConfirmationWindow]
      omega

end DogeLib.Block
