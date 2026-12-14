import DogeLib.Proposals
import KnownAnswers.Common
import KnownAnswers.HeaderSequence
import KnownAnswers.Proposals.AuxPowCoinbaseBranchBound

/-!
## Proposals: `AuxPowCoinbaseBranchBound` on the full-header fixtures

These cases are the second row of the table of design record 0018, section 10.1.
They run through the compiled code on every header of the three committed full-header fixtures of mainnet:

| Fixture | Heights |
| --- | --- |
| `tests/block/mainnet-auxpow-activation-full-headers` | 371,320 to 371,340 |
| `tests/block/mainnet-bip66-full-headers` | 1,032,483 to 1,034,390 |
| `tests/block/mainnet-bip65-full-headers` | 3,464,739 to 3,464,760 |

### The expected values

`scripts/auxpow_branch_counts.py` reads the bytes of each fixture without DogeLib code.
It writes the length of the coinbase branch and of the chain branch of each header to a count file under `tests/proposals/auxpow-coinbase-branch-bound/`.
A header without an AuxPoW has no lengths there.
The gate *Branch count of the full-header fixtures* checks that each committed count file is the output of the script.

Each case has two parts:

- **The lengths.** The length that DogeLib reads for the coinbase branch, `coinbaseBranchLength`, equals the length of the count file. So does the length of the chain branch.
- **The rule.** The expected verdict comes from the sentence of the rule and the length of the count file: with the revision active, the header is rejected exactly when that length is more than 30, with that length. The check takes the length from the count file, not from `coinbaseBranchLength`. With the revision inactive, every header is accepted.

The rule runs through `branchTest`, through the test of the block path at the height of the header, and through the test of the index path.
The index test uses the activation height 100 on mainnet, which is below every height of the fixtures, and it has no height on testnet.

No header of the fixtures has a coinbase branch of more than 30 hashes, so each expected verdict is an acceptance.
The made headers of `KnownAnswers.Proposals.AuxPowCoinbaseBranchBound` cover the rejection.
No case runs a header check, a proof of work or `AuxPow.check`.
-/

namespace KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundFixtures

open DogeLib DogeLib.Block DogeLib.Work
open DogeLib.Proposals.Framework DogeLib.Proposals.AuxPowCoinbaseBranchBound
open KnownAnswers.Proposals.AuxPowCoinbaseBranchBound (require ruleResultIs blockResultIs indexResultIs activation)

/-- The fixtures: the directory name, the first height and the number of headers. -/
def fixtures : List (String × Nat × Nat) := [
  ("mainnet-auxpow-activation-full-headers", 371320, 21),
  ("mainnet-bip66-full-headers", 1032483, 1908),
  ("mainnet-bip65-full-headers", 3464739, 22)
]

/-- A length of a count file: a natural number, or `none` for null. -/
def lengthOf (j : Lean.Json) : Except String (Option Nat) :=
  match j with
  | .null => pure none
  | _ => do
    let n ← j.getNat?
    pure (some n)

/-- The rows `lengths` of a count file: for each header its height, and the lengths of its coinbase branch and of its chain branch. -/
def countRows (j : Lean.Json) : Except String (Array (Nat × Option Nat × Option Nat)) := do
  let rows ← (← j.getObjVal? "lengths").getArr?
  rows.mapM fun row => do
    let cells ← row.getArr?
    unless cells.size == 3 do throw "a row of lengths does not have three cells"
    pure (← cells[0]!.getNat?, ← lengthOf cells[1]!, ← lengthOf cells[2]!)

/-- Run the cases of one fixture. Returns the number of headers and the number of failures. -/
def checkFixture (name : String) (first count : Nat) : IO (Nat × Nat) := do
  let headersPath : System.FilePath := s!"tests/block/{name}/headers.txt"
  let countsPath : System.FilePath := s!"tests/proposals/auxpow-coinbase-branch-bound/{name}.json"
  let headers ← match KnownAnswers.HeaderSequence.parseFullRange (← IO.FS.readFile headersPath) first count with
    | .ok headers => pure headers
    | .error e => return (0, ← require s!"{name}: the fixture does not parse: {e}" false)
  let rows ← match countRows (← KnownAnswers.Block.jsonFile countsPath) with
    | .ok rows => pure rows
    | .error e => return (0, ← require s!"{name}: the count file does not parse: {e}" false)
  let mut failures ← require s!"{name}: one row of the count file for each header" (rows.size == headers.size)
  for ((height, header), (rowHeight, coinbase, chain)) in headers.zip rows do
    let label := s!"{name}, height {height}"
    failures := failures + (← require s!"{label}: the height of the row" (height == rowHeight))
    -- The lengths that DogeLib reads, against the count file.
    failures := failures + (← require s!"{label}: the length of the coinbase branch"
      (coinbaseBranchLength header == coinbase))
    failures := failures + (← require s!"{label}: the length of the chain branch"
      (header.auxpow.map (·.chainMerkleBranch.val.length) == chain))
    -- The rule, from the length of the count file and the number 30.
    let rejects := match coinbase with
      | some n => decide (n > 30)
      | none => false
    failures := failures + (← require s!"{label}: active" (ruleResultIs (branchTest true header) coinbase rejects))
    failures := failures + (← require s!"{label}: inactive" (ruleResultIs (branchTest false header) coinbase false))
    failures := failures + (← require s!"{label}: block path, active"
      (blockResultIs (headerTest true height header) coinbase rejects))
    failures := failures + (← require s!"{label}: block path, inactive"
      (blockResultIs (headerTest false height header) coinbase false))
    failures := failures + (← require s!"{label}: index path, mainnet"
      (indexResultIs (indexTest activation .mainnet height header) coinbase rejects))
    failures := failures + (← require s!"{label}: index path, testnet"
      (indexResultIs (indexTest activation .testnet height header) coinbase false))
  return (headers.size, failures)

/-- Run the known answers of the revision on the three fixtures. Returns the number of failures. -/
def check : IO Nat := do
  let mut failures := 0
  let mut total := 0
  for (name, first, count) in fixtures do
    let (headers, failed) ← checkFixture name first count
    total := total + headers
    failures := failures + failed
  failures := failures + (← require "the three fixtures have 1,951 headers" (total == 1951))
  IO.println s!"Proposals AuxPowCoinbaseBranchBound, full-header fixtures: {total} headers, {failures} failures"
  return failures

end KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundFixtures
