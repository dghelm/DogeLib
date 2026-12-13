module

public import DogeLib.Proposals.Framework.Header
public import DogeLib.Block.Proofs.HeaderPath

/-!
# Properties of the header index with a test

The theorems are the targets of design record 0018, section 9.1, for the index path.
Each is *index-level*: it is about one call of `acceptBlockHeaderWith` or of `processNewBlockHeadersWith` on a supplied index.
None is a claim about a chain or about the network.
Every theorem holds for every test, and none assumes a property of the test.

## The cases of one step

`ReachesTest ctx index header prev` holds the guards of the branch where the test runs.

- `acceptBlockHeader_cases`: every call is in one of four cases. The hash is the genesis hash of the network, the index holds the hash, the baseline step returns an error, or `ReachesTest` holds for a predecessor.
- `acceptBlockHeaderWith_of_not_reaches`: without `ReachesTest`, the step is the embedded baseline step.
- `acceptBlockHeaderWith_of_reaches`: with `ReachesTest`, the baseline step adds the entry, and the step is the result of the test at the height of the predecessor plus 1.
- `acceptBlockHeaderWith_eq`: the four cases in one statement.

## Agreement and restriction

- `acceptBlockHeaderWith_baseline` and `processNewBlockHeadersWith_baseline`: with the test that accepts every header, the step and the sequence equal the embedded baseline results.
- `acceptBlockHeaderWith_restricts` and `processNewBlockHeadersWith_restricts`: an acceptance with a test is an acceptance of the baseline, with the same index and the same hash.
- `process_path_checked_with`: `process_path_checked` for the sequence with a test, and the test accepted each header of the path at its height.

## Limits

A header whose hash the index holds gets no test, as it gets no check in the baseline step (`accept_known`).
The genesis hash of the network gets no test.
A rejection by the test returns the input index, so the rejected header has no entry and no failure flag.
The entries of the input index are hypotheses, as for `process_path_checked`.
-/

@[expose] public section

namespace DogeLib.Proposals.Framework

open DogeLib.Block DogeLib.Work

variable {ρ μ : Type} {test : Nat → HeaderTest ρ μ} {ctx : HeaderContext} {index : HeaderIndex}
  {header : BlockHeader}

/-- The embedded result of a baseline step is an acceptance exactly when the baseline result is that acceptance. -/
theorem HeaderStepOutcome.ofBaseline_eq_ok {α : Type} {r : Except HeaderStepError α} {a : α} :
    (HeaderStepOutcome.ofBaseline r : HeaderStepOutcome ρ μ α) = .ok a ↔ r = .ok a := by
  cases r with
  | ok b => simp [HeaderStepOutcome.ofBaseline]
  | error e => cases e <;> simp [HeaderStepOutcome.ofBaseline, HeaderStepOutcome.ofError]

/-- The embedded result of a baseline sequence is a success exactly when the baseline result is that success. -/
theorem HeaderSequenceOutcome.ofBaseline_eq_ok {r : Except HeaderSequenceError (Option Hash256)}
    {last : Option Hash256} : (HeaderSequenceOutcome.ofBaseline r : HeaderSequenceOutcome ρ μ) = .ok last ↔ r = .ok last := by
  cases r with
  | ok b => simp [HeaderSequenceOutcome.ofBaseline]
  | error e => obtain ⟨p, e⟩ := e; cases e <;> simp [HeaderSequenceOutcome.ofBaseline]

/-! ## The cases of one step -/

/--
With `ReachesTest` for the predecessor `prev`, the baseline step adds the entry of the header and returns its hash.
The step with a test is the result of the test at the height `prev.height + 1`.
A rejection or an unsupported result of the test comes with the input index.
An acceptance of the test comes with the index and the hash of the baseline step.
For every test, context, index, header and entry.
-/
theorem acceptBlockHeaderWith_of_reaches {prev : IndexEntry} (h : ReachesTest ctx index header prev) :
    acceptBlockHeader ctx index header = (addToBlockIndex index header.pure, .ok header.pure.getHash) ∧
    acceptBlockHeaderWith test ctx index header =
      match test (prev.height + 1) header with
      | .rejected e => (index, .rejected (.inr e))
      | .unsupported u => (index, .unsupported (.inr u))
      | .ok () => (addToBlockIndex index header.pure, .ok header.pure.getHash) := by
  obtain ⟨hg, hu, hc, hp, hf, hh, hcc, hs⟩ := h
  have hh' : ¬ maxPrevHeight ≤ prev.height := Nat.not_le.mpr hh
  constructor
  · simp only [acceptBlockHeader, hg, hu, hc, hp, hf, hh', hcc, hs, ite_false, Bool.false_eq_true]
  · simp only [acceptBlockHeaderWith, hg, hu, hc, hp, hf, hh', hcc, hs, ite_false, Bool.false_eq_true]
    cases test (prev.height + 1) header with
    | ok u => cases u; rfl
    | rejected e => rfl
    | unsupported u => rfl

/--
Without `ReachesTest` for any predecessor, the test does not run.
The step with a test is then the embedded result of the baseline step, with the index of the baseline step.
For every test, context, index and header.
-/
theorem acceptBlockHeaderWith_of_not_reaches (h : ∀ prev, ¬ ReachesTest ctx index header prev) :
    acceptBlockHeaderWith test ctx index header = embedHeaderStep (acceptBlockHeader ctx index header) := by
  simp only [acceptBlockHeaderWith, acceptBlockHeader, embedHeaderStep]
  by_cases hg : genesisHash? ctx.network = some header.pure.getHash
  · simp only [hg, ite_true]
    cases index.lookup header.pure.getHash with
    | some _ => rfl
    | none =>
      cases index.lookup header.pure.hashPrevBlock with
      | none => rfl
      | some parent => dsimp only; split <;> rfl
  · simp only [hg, ite_false]
    cases hu : index.lookup header.pure.getHash with
    | some entry => dsimp only; split <;> rfl
    | none =>
      cases hc : checkBlockHeader ctx.network header with
      | error e => rfl
      | ok u =>
        cases u
        cases hp : index.lookup header.pure.hashPrevBlock with
        | none => rfl
        | some prev =>
          dsimp only
          by_cases hf : prev.isFailed = true
          · simp only [hf, ite_true]; rfl
          · simp only [hf, ite_false, Bool.false_eq_true]
            by_cases hh : maxPrevHeight ≤ prev.height
            · simp only [hh, ite_true]; rfl
            · simp only [hh, ite_false]
              cases hcc : contextualCheckInIndex ctx index header.pure prev with
              | error e => rfl
              | ok u =>
                cases u
                cases hs : (if prev.scriptsValid then none
                    else failedAncestor? index header.pure.hashPrevBlock prev) with
                | some failed => rfl
                | none =>
                  exact absurd ⟨hg, hu, hc, hp, by simpa using hf, Nat.lt_of_not_le hh, hcc, hs⟩ (h prev)

/--
Every call of the baseline step is in one of four cases, for every context, index and header:

1. The hash of the header is the genesis hash of the network.
2. The index holds the hash of the header.
3. The baseline step returns an error.
4. `ReachesTest` holds for an entry `prev`: steps 1 to 6 pass, and the baseline step adds an entry.

The cases can overlap. Case 4 excludes each of the other three (`acceptBlockHeaderWith_eq`).
-/
theorem acceptBlockHeader_cases (ctx : HeaderContext) (index : HeaderIndex) (header : BlockHeader) :
    genesisHash? ctx.network = some header.pure.getHash ∨
    (∃ entry, index.lookup header.pure.getHash = some entry) ∨
    (∃ e, (acceptBlockHeader ctx index header).2 = .error e) ∨
    ∃ prev, ReachesTest ctx index header prev := by
  by_cases hg : genesisHash? ctx.network = some header.pure.getHash
  · exact .inl hg
  cases hu : index.lookup header.pure.getHash with
  | some entry => exact .inr (.inl ⟨entry, rfl⟩)
  | none =>
    refine .inr (.inr ?_)
    simp only [acceptBlockHeader, hg, ite_false, hu]
    cases hc : checkBlockHeader ctx.network header with
    | error e => exact .inl ⟨_, rfl⟩
    | ok u =>
      cases u
      cases hp : index.lookup header.pure.hashPrevBlock with
      | none => exact .inl ⟨_, rfl⟩
      | some prev =>
        dsimp only
        by_cases hf : prev.isFailed = true
        · simp only [hf, ite_true]; exact .inl ⟨_, rfl⟩
        · simp only [hf, ite_false, Bool.false_eq_true]
          by_cases hh : maxPrevHeight ≤ prev.height
          · simp only [hh, ite_true]; exact .inl ⟨_, rfl⟩
          · simp only [hh, ite_false]
            cases hcc : contextualCheckInIndex ctx index header.pure prev with
            | error e => exact .inl ⟨_, rfl⟩
            | ok u =>
              cases u
              cases hs : (if prev.scriptsValid then none
                  else failedAncestor? index header.pure.hashPrevBlock prev) with
              | some failed => exact .inl ⟨_, rfl⟩
              | none =>
                exact .inr ⟨prev, hg, hu, hc, hp, by simpa using hf, Nat.lt_of_not_le hh, hcc, hs⟩

/--
The target `acceptBlockHeaderWith_eq` of design record 0018, section 9.1: the four cases of the table of section 6.5.
For every test, context, index and header:

1. If the hash of the header is the genesis hash of the network, the step is the embedded baseline step. The test does not run, also when the step adds the genesis entry.
2. If the index holds the hash of the header, the step is the embedded baseline step. The test does not run.
3. If the baseline step returns an error, the step is the embedded baseline step, with the index of the baseline step. That index has the marks of a rejection of step 6.
4. If `ReachesTest` holds for `prev`, the baseline step adds the entry and returns the hash.
   The step with a test is the result of the test at the height `prev.height + 1`: its rejection or unsupported result with the input index, or the index and the hash of the baseline step.

`acceptBlockHeader_cases` shows that every call is in one of the four cases.
-/
theorem acceptBlockHeaderWith_eq (test : Nat → HeaderTest ρ μ) (ctx : HeaderContext) (index : HeaderIndex)
    (header : BlockHeader) :
    (genesisHash? ctx.network = some header.pure.getHash →
      acceptBlockHeaderWith test ctx index header = embedHeaderStep (acceptBlockHeader ctx index header)) ∧
    (∀ entry, index.lookup header.pure.getHash = some entry →
      acceptBlockHeaderWith test ctx index header = embedHeaderStep (acceptBlockHeader ctx index header)) ∧
    (∀ e, (acceptBlockHeader ctx index header).2 = .error e →
      acceptBlockHeaderWith test ctx index header = embedHeaderStep (acceptBlockHeader ctx index header)) ∧
    (∀ prev, ReachesTest ctx index header prev →
      acceptBlockHeader ctx index header = (addToBlockIndex index header.pure, .ok header.pure.getHash) ∧
      acceptBlockHeaderWith test ctx index header =
        match test (prev.height + 1) header with
        | .rejected e => (index, .rejected (.inr e))
        | .unsupported u => (index, .unsupported (.inr u))
        | .ok () => (addToBlockIndex index header.pure, .ok header.pure.getHash)) := by
  refine ⟨fun hg => ?_, fun entry hu => ?_, fun e he => ?_, fun prev h => acceptBlockHeaderWith_of_reaches h⟩
  · exact acceptBlockHeaderWith_of_not_reaches fun prev h => h.1 hg
  · exact acceptBlockHeaderWith_of_not_reaches fun prev h => by
      have := h.2.1
      rw [hu] at this
      cases this
  · exact acceptBlockHeaderWith_of_not_reaches fun prev h => by
      rw [(acceptBlockHeaderWith_of_reaches (test := test) h).1] at he
      cases he

/-! ## Agreement with the baseline -/

/--
The target `acceptBlockHeaderWith_baseline` of design record 0018, section 9.1, for the step.
With the test that accepts every header at every height, the step equals the embedded result of `acceptBlockHeader`, with the same index.
For every context, index and header.
-/
theorem acceptBlockHeaderWith_baseline (ctx : HeaderContext) (index : HeaderIndex) (header : BlockHeader) :
    acceptBlockHeaderWith (fun _ => (HeaderTest.accept : HeaderTest ρ μ)) ctx index header =
      embedHeaderStep (acceptBlockHeader ctx index header) := by
  by_cases h : ∃ prev, ReachesTest ctx index header prev
  · obtain ⟨prev, h⟩ := h
    obtain ⟨hb, hw⟩ := acceptBlockHeaderWith_of_reaches (test := fun _ => (HeaderTest.accept : HeaderTest ρ μ)) h
    rw [hw, hb]
    rfl
  · exact acceptBlockHeaderWith_of_not_reaches fun prev hr => h ⟨prev, hr⟩

/-- `acceptBlockHeaderWith_baseline` for the loop of the sequence, at every position. -/
theorem processStepsWith_baseline (ctx : HeaderContext) (position : Nat) (index : HeaderIndex)
    (last : Option Hash256) (headers : List BlockHeader) :
    processStepsWith (fun _ => (HeaderTest.accept : HeaderTest ρ μ)) ctx position index last headers =
      embedHeaderSequence (processSteps ctx position index last headers) := by
  induction headers generalizing position index last with
  | nil => rfl
  | cons header rest ih =>
    unfold processStepsWith processSteps
    rw [acceptBlockHeaderWith_baseline]
    cases hb : acceptBlockHeader ctx index header with
    | mk index' r =>
      cases r with
      | error e => cases e <;> rfl
      | ok hash => exact ih (position + 1) index' (some hash)

/--
The target `acceptBlockHeaderWith_baseline` of design record 0018, section 9.1, for the sequence.
With the test that accepts every header at every height, the sequence equals the embedded result of `processNewBlockHeaders`, with the same index.
For every context, index and list of headers.
-/
theorem processNewBlockHeadersWith_baseline (ctx : HeaderContext) (index : HeaderIndex)
    (headers : List BlockHeader) :
    processNewBlockHeadersWith (fun _ => (HeaderTest.accept : HeaderTest ρ μ)) ctx index headers =
      embedHeaderSequence (processNewBlockHeaders ctx index headers) := by
  unfold processNewBlockHeadersWith processNewBlockHeaders
  split
  · exact processStepsWith_baseline ctx 0 index none headers
  · rfl

/-! ## Restriction -/

/--
The target `acceptBlockHeaderWith_restricts` of design record 0018, section 9.1.
If the step with a test accepts a header with the hash `hash`, `acceptBlockHeader` accepts it with the same hash, and its index is the index of the step with a test.
For every test, context, index and header.
-/
theorem acceptBlockHeaderWith_restricts {hash : Hash256}
    (ok : (acceptBlockHeaderWith test ctx index header).2 = .ok hash) :
    acceptBlockHeader ctx index header = ((acceptBlockHeaderWith test ctx index header).1, .ok hash) := by
  by_cases h : ∃ prev, ReachesTest ctx index header prev
  · obtain ⟨prev, h⟩ := h
    obtain ⟨hb, hw⟩ := acceptBlockHeaderWith_of_reaches (test := test) h
    rw [hw] at ok ⊢
    cases ht : test (prev.height + 1) header with
    | rejected e => simp [ht] at ok
    | unsupported u => simp [ht] at ok
    | ok u =>
      cases u
      simp only [ht, BlockOutcome.ok.injEq] at ok ⊢
      rw [hb, ok]
  · have hw := acceptBlockHeaderWith_of_not_reaches (test := test) fun prev hr => h ⟨prev, hr⟩
    rw [hw] at ok ⊢
    simp only [embedHeaderStep] at ok ⊢
    rw [← HeaderStepOutcome.ofBaseline_eq_ok.mp ok]

/-- `acceptBlockHeaderWith_restricts` for the loop of the sequence, at every position. -/
theorem processStepsWith_restricts (position : Nat) (index : HeaderIndex) (last : Option Hash256)
    (headers : List BlockHeader) {result : Option Hash256}
    (ok : (processStepsWith test ctx position index last headers).2 = .ok result) :
    processSteps ctx position index last headers =
      ((processStepsWith test ctx position index last headers).1, .ok result) := by
  induction headers generalizing position index last with
  | nil =>
    simp only [processStepsWith, BlockOutcome.ok.injEq] at ok
    simp [processSteps, processStepsWith, ok]
  | cons header rest ih =>
    unfold processStepsWith at ok ⊢
    unfold processSteps
    cases hw : acceptBlockHeaderWith test ctx index header with
    | mk index' o =>
      rw [hw] at ok
      cases o with
      | rejected e => simp at ok
      | unsupported u => simp at ok
      | ok hash =>
        have hb := acceptBlockHeaderWith_restricts (test := test) (ctx := ctx) (index := index)
          (header := header) (hash := hash) (by rw [hw])
        rw [hw] at hb
        rw [hb]
        exact ih (position + 1) index' (some hash) ok

/--
The target `processNewBlockHeadersWith_restricts` of design record 0018, section 9.1.
If the sequence with a test succeeds on a list, `processNewBlockHeaders` succeeds on it, with the same index and the same last hash.
For every test, context, index and list of headers.
-/
theorem processNewBlockHeadersWith_restricts {headers : List BlockHeader} {last : Option Hash256}
    (ok : (processNewBlockHeadersWith test ctx index headers).2 = .ok last) :
    processNewBlockHeaders ctx index headers =
      ((processNewBlockHeadersWith test ctx index headers).1, .ok last) := by
  unfold processNewBlockHeadersWith at ok ⊢
  unfold processNewBlockHeaders
  split
  · rename_i wf
    rw [ite_eq_left wf] at ok
    exact processStepsWith_restricts 0 index none headers ok
  · rename_i wf
    rw [ite_eq_right wf] at ok
    simp at ok

/-! ## A path of headers -/

/--
In the linear setting, let the loop with a test succeed.
Then the test accepted the header at each position `i`, at the height `tip.height + i + 1`.
-/
theorem processStepsWith_tests {tipHash : Hash256} {tip : IndexEntry} {headers : List BlockHeader}
    (s : LinearSetting ctx index tipHash tip headers) (position : Nat) (last : Option Hash256)
    {result : Option Hash256} (ok : (processStepsWith test ctx position index last headers).2 = .ok result) :
    ∀ i (lt : i < headers.length), test (tip.height + i + 1) headers[i] = .ok () := by
  induction headers generalizing index tipHash tip position last with
  | nil => intro i lt; simp at lt
  | cons header rest ih =>
    have reaches : ReachesTest ctx index header tip := by
      rcases acceptBlockHeader_cases ctx index header with hg | ⟨entry, hu⟩ | ⟨e, he⟩ | ⟨prev, hr⟩
      · exact absurd hg (s.notGenesis header (List.mem_cons_self ..))
      · rw [s.unknownHead] at hu; cases hu
      · exfalso
        unfold processStepsWith at ok
        cases hw : acceptBlockHeaderWith test ctx index header with
        | mk index' o =>
          rw [hw] at ok
          cases o with
          | rejected e => simp at ok
          | unsupported u => simp at ok
          | ok hash =>
            have hb := acceptBlockHeaderWith_restricts (test := test) (ctx := ctx) (index := index)
              (header := header) (hash := hash) (by rw [hw])
            rw [hb] at he
            cases he
      · have hp := hr.2.2.2.1
        rw [s.foundPrev] at hp
        cases hp
        exact hr
    obtain ⟨-, hw⟩ := acceptBlockHeaderWith_of_reaches (test := test) reaches
    unfold processStepsWith at ok
    rw [hw] at ok
    cases ht : test (tip.height + 1) header with
    | rejected e => simp [ht] at ok
    | unsupported u => simp [ht] at ok
    | ok u =>
      cases u
      simp only [ht] at ok
      intro i lt
      cases i with
      | zero => simpa using ht
      | succ i =>
        have := ih s.next (position + 1) (some header.pure.getHash) ok i (by simpa using lt)
        simp only [linkedEntry] at this
        have e : tip.height + (i + 1) + 1 = tip.height + 1 + i + 1 := by omega
        rw [e]
        simpa using this

/--
The target `process_path_checked_with` of design record 0018, section 9.1.

Take the setting `LinearSetting` of `process_path_checked`: `headers` link in order from the entry `tip` of a well-formed index.
The index lacks each of their hashes, the hashes differ, and none is the genesis hash.
`tip` has no failure flag, and no member of the failed list is `tip` or an ancestor of it.
Let `processNewBlockHeadersWith` succeed on the list, with a test.

Then for each position `i`, the conclusion of `process_path_checked` holds, with the result index of the sequence with a test:

- The header passed `checkBlockHeader` and `contextualCheckBlockHeader`, with the view and the last checkpoint of `process_path_checked`.
- The result index holds an entry under the header's hash, with that header, the height `tip.height + i + 1`, the predecessor `hashPrevBlock` and no failure flag.

Also the test accepted the header `headers[i]` at the height `tip.height + i + 1`.

The limits of `process_path_checked` stay.
The theorem is about the header values of the call, with the AuxPoW that the caller passed. The index holds the 80 bytes alone.
`LinearSetting.unknown` excludes a header whose hash the index held before the call, and such a header gets no test.
The entries of the input index are hypotheses: the theorem does not show that the height of `tip` is right.
-/
theorem process_path_checked_with {tipHash : Hash256} {tip : IndexEntry} {headers : List BlockHeader}
    (s : LinearSetting ctx index tipHash tip headers) (last : Option Hash256)
    (ok : (processNewBlockHeadersWith test ctx index headers).2 = .ok last) :
    ∀ i (lt : i < headers.length),
      checkBlockHeader ctx.network headers[i] = .ok () ∧
      contextualCheckBlockHeader ctx.network headers[i].pure
          (linearView tip.height (headers.take i) ++ ancestorView ctx.network index tip) ctx.adjustedTime
          (lastCheckpointInIndex ctx.network ctx.checkpointsEnabled (addHeaders index (headers.take i))) =
        .ok () ∧
      (∃ entry, (processNewBlockHeadersWith test ctx index headers).1.lookup headers[i].pure.getHash = some entry ∧
        entry.header = headers[i].pure ∧ entry.height = tip.height + i + 1 ∧
        entry.prev = some headers[i].pure.hashPrevBlock ∧ entry.isFailed = false) ∧
      test (tip.height + i + 1) headers[i] = .ok () := by
  intro i lt
  have base := processNewBlockHeadersWith_restricts ok
  obtain ⟨c1, c2, c3⟩ := process_path_checked s last (by rw [base]) i lt
  rw [base] at c3
  refine ⟨c1, c2, c3, ?_⟩
  have wf : checkWellFormed ctx.network index = true := (checkWellFormed_iff ctx.network index).mpr s.wf
  unfold processNewBlockHeadersWith at ok
  rw [ite_eq_left wf] at ok
  exact processStepsWith_tests s 0 none ok i lt

end DogeLib.Proposals.Framework
