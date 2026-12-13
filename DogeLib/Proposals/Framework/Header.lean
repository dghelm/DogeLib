module

public import DogeLib.Block.HeaderSequence
public import DogeLib.Proposals.Framework.Block

/-!
# `Proposals.Framework.Header`

The header index of a proposed revision: `acceptBlockHeader` and `processNewBlockHeaders` with a test of the full header as a parameter.
Design record 0018, sections 6.2 and 6.5, sets the contract.

The test is the test of extension E6 of `DogeLib.Proposals.Framework.Block`, a `HeaderTest` at a height.
So one rule-level definition of a revision gives the test of both paths.
This module copies the two baseline definitions and adds the test.
It follows option M2 of design record 0007: no baseline file changes.

| Framework | Baseline |
| --- | --- |
| `acceptBlockHeaderWith` | `DogeLib.Block.acceptBlockHeader` |
| `processStepsWith` | `DogeLib.Block.processSteps` |
| `processNewBlockHeadersWith` | `DogeLib.Block.processNewBlockHeaders` |

`DogeLib.Proposals.Framework.Proofs.Header` proves that each definition, with the test that accepts every header, equals the embedded result of its baseline definition.
So a change to the baseline step that this copy does not follow fails the build.

## Where the test runs

The steps are those of design record 0008, section 3.1.
The test runs in one case only: the hash is not the genesis hash of the network, the index lacks it, and steps 2 to 6 pass.
The baseline step then adds an entry (step 7).
`acceptBlockHeaderWith` first runs the test at the height of the predecessor plus 1.
If the test accepts, the step adds the entry.
If the test rejects or gives an unsupported result, the step returns that result and the input index.

| Case | The test |
| --- | --- |
| The genesis hash of the network | Does not run. The baseline step can add the genesis entry, and this step adds it in the same way. |
| A hash that the index holds | Does not run. |
| A failure of step 2, 3, 4, 5 or 6, or the adapter error `heightOutOfRange` | Does not run. The result and the index are those of the baseline step, with the marks of step 6. |
| Steps 2 to 6 pass | Runs, before step 7. |

Three properties follow, because the hash of a block covers the 80 bytes alone (design record 0018, section 6.5):

- A known hash gets no test. The index holds the 80 bytes of each entry, and not its AuxPoW. An acceptance of a known hash does not say that the AuxPoW of this call passed a test.
- A rejection by the test leaves no entry and no failure flag. The same 80 bytes with another AuxPoW get every check again.
- A header below a failed ancestor gets the rejection of step 6 and its marks, before the test.

With `checkBlockHeader` at step 2, the test comes after `AuxPow.check` (design record 0018, section 6.3, place A).

## Results

The baseline step returns `Except HeaderStepError`, and `HeaderStepError` has two kinds: a rejection of Core and an adapter error.
The step with a test returns a `BlockOutcome`, the form of the block level.
Its rejections are `HeaderRejection ⊕ ρ`, and its unsupported reasons are `HeaderAdapterError ⊕ μ`.
A baseline value is under `Sum.inl`, and a result of the test is under `Sum.inr`.
*The embedded result* of a baseline step is `HeaderStepOutcome.ofBaseline` of its result, and `embedHeaderStep` pairs it with the index of the step.

The sequence returns the same sums with the position of the header, in an `AtPosition`.
*The embedded result* of a baseline sequence is `HeaderSequenceOutcome.ofBaseline` of its result, and `embedHeaderSequence` pairs it with the index.

## Labels

A theorem about these definitions is *index-level*: it is about one call of the step or of the sequence on a supplied index.
It is not a claim about a chain or about the network.
-/

@[expose] public section

namespace DogeLib.Proposals.Framework

open DogeLib.Block DogeLib.Work

/-- The outcome of one step of header acceptance with a test. A baseline rejection or adapter error is under `Sum.inl`, and a result of the test is under `Sum.inr`. -/
abbrev HeaderStepOutcome (ρ μ α : Type) : Type := BlockOutcome (HeaderRejection ⊕ ρ) (HeaderAdapterError ⊕ μ) α

/-- A baseline step error as an outcome: `rejected` for a rejection of Core, and `unsupported` for an adapter error. -/
def HeaderStepOutcome.ofError {ρ μ α : Type} : HeaderStepError → HeaderStepOutcome ρ μ α
  | .rejection r => .rejected (.inl r)
  | .adapter e => .unsupported (.inl e)

/-- The embedded result of a baseline step: its value, or `ofError` of its error. -/
def HeaderStepOutcome.ofBaseline {ρ μ α : Type} : Except HeaderStepError α → HeaderStepOutcome ρ μ α
  | .ok a => .ok a
  | .error e => .ofError e

/-- The embedded result of a baseline step, with its index. -/
def embedHeaderStep {ρ μ α : Type} (r : HeaderIndex × Except HeaderStepError α) : HeaderIndex × HeaderStepOutcome ρ μ α :=
  (r.1, .ofBaseline r.2)

/--
`acceptBlockHeader` with the test `test` of the full header (design record 0018, section 6.5).
`test height` is the test of a header at the height `height`.

The step is `acceptBlockHeader`, branch by branch, with one more step.
Where the baseline step passes steps 1 to 6 for a hash that is not the genesis hash, the test runs at the height of the predecessor plus 1.
If it accepts, `addToBlockIndex` adds the entry, as step 7 does.
If it rejects or gives an unsupported result, the step returns that result under `Sum.inr`, with the input index.
In every other case the test does not run, and the result is the embedded result of the baseline step with its index.
The genesis hash of the network gets no test, also when the step adds its entry.
-/
def acceptBlockHeaderWith {ρ μ : Type} (test : Nat → HeaderTest ρ μ) (ctx : HeaderContext) (index : HeaderIndex)
    (header : BlockHeader) : HeaderIndex × HeaderStepOutcome ρ μ Hash256 :=
  let hash := header.pure.getHash
  if genesisHash? ctx.network = some hash then
    match index.lookup hash with
    | some _ => (index, .ok hash)
    | none =>
      match index.lookup header.pure.hashPrevBlock with
      | some parent =>
        if maxPrevHeight ≤ parent.height then (index, .ofError (.adapter .heightOutOfRange))
        else (addToBlockIndex index header.pure, .ok hash)
      | none => (addToBlockIndex index header.pure, .ok hash)
  else
    match index.lookup hash with
    | some entry =>
      if entry.isFailed then (index, .ofError (.rejection .duplicate)) else (index, .ok hash)
    | none =>
      match checkBlockHeader ctx.network header with
      | .error error => (index, .ofError (.rejection (.highHash error)))
      | .ok () =>
        match index.lookup header.pure.hashPrevBlock with
        | none => (index, .ofError (.rejection .prevBlockNotFound))
        | some prev =>
          if prev.isFailed then (index, .ofError (.rejection .prevBlockInvalid))
          else if maxPrevHeight ≤ prev.height then (index, .ofError (.adapter .heightOutOfRange))
          else
            match contextualCheckInIndex ctx index header.pure prev with
            | .error error => (index, .ofError (.ofContextual error))
            | .ok () =>
              match (if prev.scriptsValid then none
                  else failedAncestor? index header.pure.hashPrevBlock prev) with
              | some failed =>
                (markFailedChild index
                    (failedChildPath index (prev.height + 1) header.pure.hashPrevBlock prev failed),
                  .ofError (.rejection (.failedAncestor failed)))
              | none =>
                match test (prev.height + 1) header with
                | .rejected e => (index, .rejected (.inr e))
                | .unsupported u => (index, .unsupported (.inr u))
                | .ok () => (addToBlockIndex index header.pure, .ok hash)

/-- An error of a sequence with the position of its header in the list. Positions start at 0. -/
structure AtPosition (α : Type) where
  /-- The position of the header in the list, or 0 for `notWellFormed`. -/
  position : Nat
  /-- The error of the step at that position. -/
  error : α
  deriving DecidableEq, Repr

/-- The outcome of a sequence with a test: the hash of the last header, or the rejection or unsupported reason of one step with its position. -/
abbrev HeaderSequenceOutcome (ρ μ : Type) : Type :=
  BlockOutcome (AtPosition (HeaderRejection ⊕ ρ)) (AtPosition (HeaderAdapterError ⊕ μ)) (Option Hash256)

/-- The embedded result of a baseline sequence: its value, or its error at its position, as a rejection of Core or as an adapter error. -/
def HeaderSequenceOutcome.ofBaseline {ρ μ : Type} :
    Except HeaderSequenceError (Option Hash256) → HeaderSequenceOutcome ρ μ
  | .ok last => .ok last
  | .error ⟨position, .rejection r⟩ => .rejected ⟨position, .inl r⟩
  | .error ⟨position, .adapter e⟩ => .unsupported ⟨position, .inl e⟩

/-- The embedded result of a baseline sequence, with its index. -/
def embedHeaderSequence {ρ μ : Type} (r : HeaderSequenceResult) : HeaderIndex × HeaderSequenceOutcome ρ μ :=
  (r.1, .ofBaseline r.2)

/--
The loop of `processSteps` with `acceptBlockHeaderWith` in place of `acceptBlockHeader`.
`position` is the position of the first header of `headers` in the whole list, and `last` is the result so far.
The loop stops at the first rejection or unsupported result, and returns the index of that step with the result at its position.
-/
def processStepsWith {ρ μ : Type} (test : Nat → HeaderTest ρ μ) (ctx : HeaderContext) :
    Nat → HeaderIndex → Option Hash256 → List BlockHeader → HeaderIndex × HeaderSequenceOutcome ρ μ
  | _, index, last, [] => (index, .ok last)
  | position, index, _, header :: rest =>
    match acceptBlockHeaderWith test ctx index header with
    | (index', .rejected e) => (index', .rejected ⟨position, e⟩)
    | (index', .unsupported u) => (index', .unsupported ⟨position, u⟩)
    | (index', .ok hash) => processStepsWith test ctx (position + 1) index' (some hash) rest

/--
`processNewBlockHeaders` with the test `test` of the full header.
The function first tests `checkWellFormed`, and returns the adapter error `notWellFormed` at position 0 when the index fails it, also for an empty list.
It then calls `acceptBlockHeaderWith` on each header in order, with one context for the whole call, and stops at the first rejection or unsupported result.
The result holds the index after the last step that ran.
A rejection by the test returns the index before its header, with the entries that earlier headers added.
On success, the result holds the hash of the last header, or `none` for an empty list.
-/
def processNewBlockHeadersWith {ρ μ : Type} (test : Nat → HeaderTest ρ μ) (ctx : HeaderContext) (index : HeaderIndex)
    (headers : List BlockHeader) : HeaderIndex × HeaderSequenceOutcome ρ μ :=
  if checkWellFormed ctx.network index then processStepsWith test ctx 0 index none headers
  else (index, .unsupported ⟨0, .inl .notWellFormed⟩)

/--
Steps 1 to 6 of `acceptBlockHeader` pass for a header that is not the genesis block, with the predecessor entry `prev`.
These are the guards of the branch where the baseline step adds an entry as step 7, and where `acceptBlockHeaderWith` runs its test:

- The hash of the header is not the genesis hash of the network, and the index lacks it.
- `checkBlockHeader` accepts the header (step 2).
- The index has `prev` under `hashPrevBlock`, and `prev` has no failure flag (steps 3 and 4).
- The height of `prev` is below `maxPrevHeight`.
- The contextual check in the index accepts (step 5).
- `prev` has `scriptsValid`, or no member of the failed list is an ancestor of `prev` (step 6).

The genesis case of the step can add an entry too, and it is not in this predicate.
-/
def ReachesTest (ctx : HeaderContext) (index : HeaderIndex) (header : BlockHeader) (prev : IndexEntry) : Prop :=
  genesisHash? ctx.network ≠ some header.pure.getHash ∧
  index.lookup header.pure.getHash = none ∧
  checkBlockHeader ctx.network header = .ok () ∧
  index.lookup header.pure.hashPrevBlock = some prev ∧
  prev.isFailed = false ∧
  prev.height < maxPrevHeight ∧
  contextualCheckInIndex ctx index header.pure prev = .ok () ∧
  (if prev.scriptsValid then none else failedAncestor? index header.pure.hashPrevBlock prev) = none

end DogeLib.Proposals.Framework
