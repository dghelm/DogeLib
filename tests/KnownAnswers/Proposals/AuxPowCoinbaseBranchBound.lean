import DogeLib.Proposals
import KnownAnswers.Common

/-!
## Proposals: the proposed revision `AuxPowCoinbaseBranchBound`

`AuxPowCoinbaseBranchBound` is the revision of design record 0018.
These cases run `coinbaseBranchLength`, the rule-level test `branchTest`, the test `headerTest` of the block path and the test `indexTest` of the index path through the compiled code.
They are the first row of the table of design record 0018, section 10.1.
No expected value comes from DogeLib.

### Made headers

Each header is made by hand. It has a pure header of zero fields and one of these payloads:

- No AuxPoW.
- An AuxPoW whose coinbase branch has 0, 1, 30, 31 or 32 hashes, with an empty chain branch.
- An AuxPoW with 30 hashes in each branch.
- An AuxPoW whose coinbase branch has 30 hashes and whose chain branch has 31 hashes.

The expected values come from the sentence of the rule, by hand: from an activation height, a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes.

- With `active` true, the test rejects the headers with 31 and 32 hashes, and the rejection holds the length. It accepts every other header.
- With `active` false, the test accepts every header.
- The rule reads the coinbase branch alone. So the header with 31 hashes in its chain branch passes the test for both values of `active`. `AuxPow.check` rejects such a chain branch, and the test does not run that check.

The headers are not valid Dogecoin headers. No case runs a header check, a proof of work or a hash.
The index test reads `active` from an activation at a height. The cases use the activation height 100 on mainnet, and the heights 99, 100 and 101.
-/

namespace KnownAnswers.Proposals.AuxPowCoinbaseBranchBound

open DogeLib DogeLib.Block DogeLib.Transaction DogeLib.Serialization DogeLib.Work
open DogeLib.Proposals.Framework DogeLib.Proposals.AuxPowCoinbaseBranchBound

/-- Check a condition and report its label on failure. Returns the number of failures. -/
def require (label : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"FAIL AuxPowCoinbaseBranchBound: {label}"
  return 1

/-- A list as a counted list. The lists of this module are short, and a list of 2^64 or more elements stops the program. -/
def counted {α : Type} (l : List α) : CountedList α :=
  if h : l.length < 2 ^ 64 then ⟨l, h⟩
  else
    have : Inhabited (CountedList α) := ⟨⟨[], by simp⟩⟩
    panic! "counted: the list has 2^64 or more elements"

/-- A pure header whose fields are all zero. -/
def zeroPure : PureBlockHeader := ⟨0, Hash256.zero, Hash256.zero, 0, 0, 0⟩

/-- A transaction without inputs and outputs, as the transaction of a made payload. No case reads it. -/
def emptyTx : Transaction := { version := 1, inputs := counted [], outputs := counted [], lockTime := 0 }

/-- A payload whose coinbase branch has `coinbase` zero hashes and whose chain branch has `chain` zero hashes. -/
def payload (coinbase chain : Nat) : AuxPow :=
  { tx := WitnessTransaction.ofBase emptyTx
    hashBlock := Hash256.zero
    merkleBranch := counted (List.replicate coinbase Hash256.zero)
    index := 0
    chainMerkleBranch := counted (List.replicate chain Hash256.zero)
    chainIndex := 0
    parentBlock := zeroPure }

/-- A header with the payload of `payload coinbase chain`. -/
def headerWith (coinbase chain : Nat) : BlockHeader := ⟨zeroPure, some (payload coinbase chain)⟩

/-- A header without an AuxPoW. -/
def headerWithout : BlockHeader := ⟨zeroPure, none⟩

/--
The made headers: a label, the header, the expected length of the coinbase branch, and whether the rule rejects the header when it is active.
Each expected value is derived by hand from the sentence of the rule.
-/
def cases : List (String × BlockHeader × Option Nat × Bool) := [
  ("no AuxPoW", headerWithout, none, false),
  ("0 hashes", headerWith 0 0, some 0, false),
  ("1 hash", headerWith 1 0, some 1, false),
  ("30 hashes", headerWith 30 0, some 30, false),
  ("31 hashes", headerWith 31 0, some 31, true),
  ("32 hashes", headerWith 32 0, some 32, true),
  ("30 hashes in each branch", headerWith 30 30, some 30, false),
  ("30 hashes, chain branch of 31", headerWith 30 31, some 30, false)
]

/-- Whether a rule-level result is the expected one: the rejection with the length, or an acceptance. -/
def ruleResultIs (r : Except RevisionError Unit) (length : Option Nat) (rejects : Bool) : Bool :=
  match r, rejects, length with
  | .ok (), false, _ => true
  | .error (.coinbaseBranchTooLong n), true, some m => n == m
  | _, _, _ => false

/-- Whether a result of the block path is the expected one. The rejection is under `Sum.inr`. -/
def blockResultIs (r : BlockOutcome ConnectRejection ConnectReason Unit) (length : Option Nat) (rejects : Bool) :
    Bool :=
  match r, rejects, length with
  | .ok (), false, _ => true
  | .rejected (.inr (.coinbaseBranchTooLong n)), true, some m => n == m
  | _, _, _ => false

/-- Whether a result of the index path is the expected one. -/
def indexResultIs (r : BlockOutcome RevisionError Empty Unit) (length : Option Nat) (rejects : Bool) : Bool :=
  match r, rejects, length with
  | .ok (), false, _ => true
  | .rejected (.coinbaseBranchTooLong n), true, some m => n == m
  | _, _, _ => false

/-- An activation with the height 100 on mainnet and no height on another network. -/
def activation : Proposals.Framework.Activation :=
  ⟨fun network => match network with | .mainnet => some 100 | _ => none⟩

/-- Run the known answers of the revision. Returns the number of failures. -/
def check : IO Nat := do
  let mut failures := 0
  failures := failures + (← require "the bound is 30" (maxCoinbaseBranchLength == 30))
  for (label, header, length, rejects) in cases do
    failures := failures + (← require s!"{label}: length" (coinbaseBranchLength header == length))
    -- The rule-level test, for both values of `active`.
    failures := failures + (← require s!"{label}: active" (ruleResultIs (branchTest true header) length rejects))
    failures := failures + (← require s!"{label}: inactive" (ruleResultIs (branchTest false header) length false))
    -- The test of the block path. It does not read the height.
    for height in [0, 371337, 5000000] do
      failures := failures + (← require s!"{label}: block path, active, height {height}"
        (blockResultIs (headerTest true height header) length rejects))
      failures := failures + (← require s!"{label}: block path, inactive, height {height}"
        (blockResultIs (headerTest false height header) length false))
    -- The test of the index path: inactive below the activation height 100 of mainnet, and active from it.
    failures := failures + (← require s!"{label}: index path, height 99"
      (indexResultIs (indexTest activation .mainnet 99 header) length false))
    failures := failures + (← require s!"{label}: index path, height 100"
      (indexResultIs (indexTest activation .mainnet 100 header) length rejects))
    failures := failures + (← require s!"{label}: index path, height 101"
      (indexResultIs (indexTest activation .mainnet 101 header) length rejects))
    -- The activation has no height on testnet, so the test accepts at every height.
    failures := failures + (← require s!"{label}: index path, testnet"
      (indexResultIs (indexTest activation .testnet 101 header) length false))
  IO.println s!"Proposals AuxPowCoinbaseBranchBound: {cases.length} made headers, {failures} failures"
  return failures

end KnownAnswers.Proposals.AuxPowCoinbaseBranchBound
