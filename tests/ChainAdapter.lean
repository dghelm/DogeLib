import DogeLib.Block
import DogeLib.Block.Exports.Validate
import DogeLib.Block.Exports.Proofs.ChainAdapterAnchor
import DogeLib.Script.CoreVerifier

/-!
# `validateChain` and the adapter of `block.validate` on the same input

Two Lean definitions derive the context of a block in a chain.
`validateChain` (in `DogeLib.Block.ValidateChain`) derives it from a block index.
The adapter of `block.validate` (in `DogeLib.Block.Exports.Validate`) derives it from the chain view of a run.
This program runs both on the same input and compares what they derive.
`docs/chain-adapter.md` gives the commands, the cases and the limits of the evidence.

## The blocks

`compareBlocks` reads mainnet blocks from a `blocks.bin` file, from height 0.
For each block it runs `validateChainStep` on a `ChainState` and `validateStep` on a `ValidateRun`.
Both get the same bytes, the read mode `allowWitness`, both check flags, `coreVerifier` and one adjusted time.
Checkpoints are disabled.
The adapter gets a hook, which writes the context that its `validateBlock` call receives.

After each block the program compares the verdict, the height, the tip and the states of CSV and SegWit.
It also compares the fields of the context, the ordered coin changes and the coin set.
Two fields of the context differ by design, so the program counts them and does not fail on them:

- The view. `chainContext` gives `ancestorView`, which has at most 241 entries. The adapter gives every entry of the run. The program requires that the adapter's view is `ancestorChain` of the index, and that `ancestorView` is a prefix of it.
- The median time past. `chainContext` gives that of the predecessor. The adapter gives that of the aligned boundary, or 0 below the first period. `contextualCheckBlockBody` reads the field only with an active CSV state.

## The made views

`viewCases` holds chains that the program makes from a list of periods.
Each period has one time for all of its blocks, and a count of blocks that signal CSV.
The median time past at each boundary is then the time of its period.
No made chain passes a header check: the cases test the derivation of the version-bits states alone.

For each case the adapter side is `runStates` on a run with the made view.
The index side is `versionBitsStateBounded` on a made index, with the context of `chainContext`.
Where the full walk `versionBitsStateInIndex` has a value and no state is supplied, the two walks must give the same two states.
Each case states both results.
A person derived them from `thresholdStep`, from the walk of `csvWindowState`, from the assumed state of `csvWalkOrAssume` and from the errors of `viewStates`.
The comment of each case gives the derivation.

## A supplied start

`compareAnchor` runs both definitions from a supplied start, on the control case of a group of the negative corpus.
The index is `anchorIndex` (in `DogeLib.Block.Exports.Proofs.ChainAdapterAnchor`) of committed headers, and the request is that of the group with its `chain` cut to these headers.
The program computes each hypothesis of `anchorRel_start` and of `adapterRun_validateChain_of_anchor`, and compares the tip and the coin set of the two paths.
-/

namespace ChainAdapter
open Lean (Json)
open DogeLib DogeLib.Block DogeLib.Block.Exports DogeLib.Exports DogeLib.Transaction DogeLib.Work

/-- The adjusted time of every run: 2033-05-18, after each block time of the input. -/
def fixedTime : Int64 := 2000000000

/-- The text of an adapter failure. -/
def failureText : Failure → String
  | .request message => s!"request error: {message}"
  | .spec error => s!"adapter error: {error.compress}"

/-- The tagged record of one coin change, as `changesDigest` hashes it. -/
def changeRecord : CoinChange → List UInt8
  | .spent o c => coinRecord 0 o c
  | .created o c => coinRecord 1 o c

/-- The fields of a context and the changes of a block, as one JSON object. Both sides of the comparison write this object. -/
def contextJson (ctx : ValidateContext) (changes : Option (List CoinChange)) : Json :=
  Json.mkObj [
    ("view_length", natJson ctx.view.length),
    ("height", natJson ctx.height),
    ("adjusted_time", .str (toString ctx.adjustedTime.toInt)),
    ("checkpoint", (ctx.lastCheckpointHeight.map natJson).getD .null),
    ("csv_active", .bool ctx.csvActive),
    ("segwit_active", .bool ctx.segwitActive),
    ("prev_mtp", .str (toString ctx.prevMedianTimePast)),
    ("ancestor", (ctx.bip34Ancestor.map fun h => Json.str (hexOf h.val)).getD .null),
    ("changes", match changes with
      | some list => .arr (list.map fun c => Json.str (hexOf (changeRecord c))).toArray
      | none => .null)]

/-- The hook of the adapter side: the context that `validateStep` built, and the changes of `validateBlock` on it. -/
def observe : BlockHook := fun options ctx coins b =>
  contextJson ctx <|
    match validateBlock Script.coreVerifier options.checkPow options.checkMerkle ctx coins b with
    | .ok result => some result.changes
    | .error _ => none

/-- The records of a `blocks.bin` file up to the height `last`: the height and the bytes of each block. -/
def readBlocks (path : String) (last : Nat) : IO (Array (Nat × List UInt8)) := do
  let handle ← IO.FS.Handle.mk path .read
  let mut blocks := #[]
  repeat
    let head ← readUpTo handle 8
    if head.isEmpty then break
    if head.size != 8 then throw (IO.userError s!"{path}: truncated record")
    let height := fileU32 head 0
    let length := fileU32 head 4
    if length > maxFileBlockSize then throw (IO.userError s!"{path}: record too long")
    let raw ← readUpTo handle length
    if raw.size != length then throw (IO.userError s!"{path}: truncated block")
    if height > last then break
    blocks := blocks.push (height, raw.toList)
  return blocks

/-- Prints a failed check, and returns 1 for a failure and 0 otherwise. -/
def require (context name : String) (ok : Bool) : IO Nat := do
  unless ok do IO.println s!"FAIL {context}: {name}"
  return if ok then 0 else 1

/-- The options of the adapter side: both checks, and the fixed time. -/
def options : ValidateOptions :=
  { mode := .allowWitness, checkPow := true, checkMerkle := true, time := fixedTime }

/-- The first state of the adapter side: the state of a request with an empty chain and no coins. -/
def emptyRun : ValidateRun :=
  { view := [], ancestor := none, coins := .empty, tip := none, records := #[], outOfDomain := none }

/-- The value of a field of a JSON object, or `null`. -/
def field (object : Json) (name : String) : Json := (object.getObjVal? name).toOption.getD .null

/--
Both paths on the blocks of `path` from height 0 to `last`.
The result is the number of failed checks.
A block that either path does not accept ends the run with a failure.
-/
def compareBlocks (path : String) (last : Nat) : IO Nat := do
  let blocks ← readBlocks path last
  let mut st := ChainState.empty
  let mut run := emptyRun
  let mut failures := 0
  let mut accepted := 0
  let mut sameMedian := 0
  let mut sameViewLength := 0
  for (fileHeight, bytes) in blocks do
    let place := s!"height {fileHeight}"
    let b ← match Block.decodeComplete .allowWitness bytes with
      | .ok b => pure b
      | .error _ => throw (IO.userError s!"{place}: the block does not decode")
    let hash := b.header.pure.getHash
    -- The index side.
    let prev := st.index.lookup b.header.pure.hashPrevBlock
    let context := chainContext fixedTime false st.index st.versionBits b.header.pure
    let step := validateChainStep Script.coreVerifier true true fixedTime false st b
    -- The adapter side.
    let states := runStates run
    let stepA := validateStep options run bytes (some fileHeight) (some observe)
    match context, step, states, stepA with
    | .ok ctx, .ok st', .ok ((heightA, csvA, segA, _), _), .ok run' =>
      let record := run'.records.back?.getD .null
      let observed := field record "revised"
      let block := validateBlock Script.coreVerifier true true ctx st.coins b
      let changes := match block with
        | .ok result => some result.changes
        | .error _ => none
      let expected := contextJson ctx changes
      let mut checks : List (String × Bool) := [
        ("the adapter accepts the block", field record "valid" == .bool true && run'.records.size == run.records.size + 1),
        ("the height of the context", ctx.height == heightA && heightA == fileHeight),
        ("the height of the index entry", (st'.index.lookup hash).map (·.height) == some heightA),
        ("the height of the record", field record "height" == natJson heightA),
        ("the tip", st'.tip == run'.tip && st'.tip == some hash),
        ("the adapter's view is the whole chain of the index",
          ((prev.map (ancestorChain st.index)).getD []) == run.view),
        ("the view of chainContext is a prefix of the adapter's view", ctx.view.isPrefixOf run.view),
        ("the changes digest of the record",
          some (field record "changes_digest_hex") == changes.map fun c => Json.str (hexOf (changesDigest c).toList)),
        ("the coin set of the step is the coin set of validateBlock",
          (match block with
            | .ok result => result.coins.entries.toList == st'.coins.entries.toList
            | .error _ => false)),
        ("the coin set", st'.coins.entries.toList == run'.coins.entries.toList)]
      checks := checks ++ (match prev with
        | none => [("the states without a predecessor",
            csvA == .defined && segA == .defined && !ctx.csvActive && !ctx.segwitActive)]
        | some p => [
            ("the state of CSV", versionBitsStateBounded csvDeployment st.index st.versionBits.csv
              b.header.pure.hashPrevBlock p == some csvA),
            ("the state of SegWit", versionBitsStateBounded segwitDeployment st.index st.versionBits.segwit
              b.header.pure.hashPrevBlock p == some segA)])
      for name in ["height", "adjusted_time", "checkpoint", "csv_active", "segwit_active", "ancestor", "changes"] do
        checks := checks ++ [(s!"the context field {name}", field observed name == field expected name)]
      for (name, ok) in checks do
        failures := failures + (← require place name ok)
      if field observed "prev_mtp" == field expected "prev_mtp" then sameMedian := sameMedian + 1
      if field observed "view_length" == field expected "view_length" then sameViewLength := sameViewLength + 1
      accepted := accepted + 1
      st := st'
      run := run'
    | _, _, _, _ =>
      let chainText := match context, step with
        | .error e, _ => s!"chainContext: {reprStr e}"
        | _, .error e => s!"validateChainStep: {reprStr e}"
        | _, .ok _ => "accepted"
      let adapterText := match states, stepA with
        | .error f, _ => s!"runStates: {failureText f}"
        | _, .error f => s!"validateStep: {failureText f}"
        | _, .ok _ => "no error"
      IO.println s!"FAIL {place}: a path did not accept. Index side: {chainText}. Adapter side: {adapterText}."
      return failures + 1
  let (digest, count) := setDigest run.coins
  IO.println s!"blocks: {accepted} accepted by both paths, from height 0 to {accepted - 1}"
  IO.println s!"tip: {(st.tip.map fun h => hexOf h.displayBytes).getD "none"}"
  IO.println s!"coin set: {count} coins, digest {hexOf digest.toList}"
  IO.println s!"index entries: {st.index.entries.length}, view entries: {run.view.length}"
  IO.println s!"by design: the median time past is equal on {sameMedian} of {accepted} blocks"
  IO.println s!"by design: the view length is equal on {sameViewLength} of {accepted} blocks"
  IO.println s!"blocks: {failures} failed checks"
  return failures

/-- One path alone on the blocks of `path`, for a measurement of time and memory. The result is 1 when a block fails. -/
def timeBlocks (chain : Bool) (path : String) (last : Nat) : IO Nat := do
  let blocks ← readBlocks path last
  let start ← IO.monoMsNow
  if chain then
    let mut st := ChainState.empty
    for (height, bytes) in blocks do
      let b ← match Block.decodeComplete .allowWitness bytes with
        | .ok b => pure b
        | .error _ => throw (IO.userError s!"height {height}: the block does not decode")
      match validateChainStep Script.coreVerifier true true fixedTime false st b with
      | .ok st' => st := st'
      | .error e =>
        IO.println s!"FAIL height {height}: {reprStr e}"
        return 1
    IO.println s!"validateChainStep: {blocks.size} blocks, tip {(st.tip.map fun h => hexOf h.displayBytes).getD "none"}"
  else
    let mut run := emptyRun
    for (height, bytes) in blocks do
      match validateStep options run bytes (some height) with
      | .ok run' => run := run'
      | .error f =>
        IO.println s!"FAIL height {height}: {failureText f}"
        return 1
    unless run.view.length == blocks.size do
      IO.println "FAIL: the adapter rejected a block"
      return 1
    IO.println s!"validateStep: {blocks.size} blocks, tip {(run.tip.map fun h => hexOf h.displayBytes).getD "none"}"
  IO.println s!"milliseconds: {(← IO.monoMsNow) - start}"
  return 0

/-! ## The made views -/

/-- The length of a period, `nMinerConfirmationWindow`. -/
def period : Nat := minerConfirmationWindow

/-- The start time of CSV, as a block time. -/
def start : UInt32 := 1462060800

/-- The timeout of CSV, as a block time. -/
def timeout : UInt32 := 1493596800

/-- One period of a made chain: the time of each of its blocks, and the count of its blocks that signal CSV. The first blocks of the period signal. -/
structure Period where
  /-- The time of each block, which is also the median time past at the boundary. -/
  time : UInt32
  /-- The number of blocks whose version signals CSV. -/
  signals : Nat := 0

/-- The time and the version of each block of a made chain, from height 0. After the periods come `extra` blocks, which have the time of the last period and do not signal. -/
def madeEntries (periods : List Period) (extra : Nat) : Array (UInt32 × UInt32) :=
  let full := periods.foldl (fun acc p =>
    acc ++ (Array.range period).map fun i => (p.time, if i < p.signals then 0x20000001 else 1)) #[]
  full ++ Array.replicate extra (((periods.getLast?.map (·.time)).getD 0), 1)

/-- The made hash of the block at a height: the height as a little-endian number of 32 bytes. -/
def key (height : Nat) : Hash256 :=
  ⟨(List.range 32).map fun i => UInt8.ofNat (height >>> (8 * i)), by simp⟩

/-- The compact target of every made entry. No check of a made view reads it. -/
def madeBits : UInt32 := 0x1e0ffff0

/-- The run of the adapter with the made chain as its view, from the height `lowest` up, and a supplied cache. -/
def madeRun (entries : Array (UInt32 × UInt32)) (lowest : Nat := 0)
    (cache : Option (Nat × ThresholdState) := none) : ValidateRun :=
  let heights := (List.range (entries.size - lowest)).map fun i => entries.size - 1 - i
  { emptyRun with
    view := heights.map fun h => ⟨h, (entries.getD h (0, 0)).1, madeBits⟩
    versions := heights.map fun h => some (entries.getD h (0, 0)).2
    csvCache := cache }

/-- The index with one entry for each block of the made chain from the height `lowest` up. The entry at `lowest` has no predecessor. -/
def madeIndex (entries : Array (UInt32 × UInt32)) (lowest : Nat := 0) : HeaderIndex :=
  let heights := (List.range (entries.size - lowest)).map fun i => entries.size - 1 - i
  ⟨heights.map fun h =>
    let (time, version) := entries.getD h (0, 0)
    (key h, ⟨⟨version, key (h - 1), Hash256.zero, time, madeBits, 0⟩, h,
      if h == lowest then none else some (key (h - 1)), false, false, false, 0⟩), []⟩

/-- The result of the adapter side: the two states, or the error. -/
def adapterText (run : ValidateRun) : String :=
  match runStates run with
  | .ok ((_, csv, seg, _), _) => s!"csv={csv.name} segwit={seg.name}"
  | .error (.request message) => s!"request error: {message}"
  | .error (.spec error) => s!"error: {(field error "reason").compress}"

/--
The result of the index side for the block after the last made block: the two states of `versionBitsStateBounded`, or the error of `chainContext`.
`cache` holds the supplied states of a view above an anchor.
The flags of the context must be those of the two states.
Where the full walk `versionBitsStateInIndex` has a value and no state is supplied, the two states must be those of the full walk (`versionBitsStateBounded_eq_full`).
-/
def indexText (entries : Array (UInt32 × UInt32)) (lowest : Nat := 0) (cache : VersionBitsCache := .empty) : String :=
  let index := madeIndex entries lowest
  let top := entries.size - 1
  match chainContext fixedTime false index cache ⟨1, key top, Hash256.zero, 0, madeBits, 0⟩ with
  | .error e => s!"error: {reprStr e}"
  | .ok ctx =>
    match index.lookup (key top) with
    | none => "error: no entry"
    | some prev =>
      match versionBitsStateBounded csvDeployment index cache.csv (key top) prev,
          versionBitsStateBounded segwitDeployment index cache.segwit (key top) prev with
      | some csv, some seg =>
        let full := (versionBitsStateInIndex csvDeployment index prev, versionBitsStateInIndex segwitDeployment index prev)
        if !(ctx.csvActive == (csv == .active) && ctx.segwitActive == (seg == .active)) then
          "error: the flags of the context are not those of the states"
        else if cache.csv.isEmpty && cache.segwit.isEmpty && full.1.isSome && full != (some csv, some seg) then
          "error: the bounded walk does not give the states of the full walk"
        else if lowest == 0 && !full.1.isSome then
          "error: the full walk has no state on an index from height 0"
        else s!"csv={csv.name} segwit={seg.name}"
      | _, _ => "error: no state"

/-- A made case: its name, the result of each side, and the two results that the comment of the case derives. -/
structure ViewCase where
  /-- The name of the case. -/
  name : String
  /-- The result of the adapter side. -/
  adapter : Unit → String
  /-- The result of the index side. -/
  index : Unit → String
  /-- The derived result of the adapter side. -/
  adapterExpected : String
  /-- The derived result of the index side. -/
  indexExpected : String

/-- A case on a whole made chain, with no cache. -/
def wholeCase (name : String) (periods : List Period) (extra : Nat) (adapterExpected indexExpected : String) :
    ViewCase :=
  let entries := madeEntries periods extra
  ⟨name, fun _ => adapterText (madeRun entries), fun _ => indexText entries, adapterExpected, indexExpected⟩

/-- The three periods of the cache cases: below the start, then two in the case-3 gap, with no signal. -/
def gapPeriods : List Period := [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨start + 1, 0⟩]

/-- The run after one more accepted block, as `validateStep` extends it: a new entry in the view and the versions, and the same cache. -/
def pushBlock (run : ValidateRun) (time version : UInt32) : ValidateRun :=
  let height := ((run.view.head?.map (·.nHeight + 1)).getD 0)
  { run with view := ⟨height, time, madeBits⟩ :: run.view, versions := some version :: run.versions }

/--
The made cases.
In each comment, `S` is the start time of CSV, 1462060800, and `T` is its timeout, 1493596800.
The start time of SegWit is 1479168000, between them, and its timeout is 0.
So SegWit is `DEFINED` at a boundary below its start time, and `FAILED` at one from that time.
A boundary below a start time resets the state of that deployment to `DEFINED`.
-/
def viewCases : List ViewCase := [
  -- Both boundaries are below S. Both sides give DEFINED, the adapter by the shortcut.
  wholeCase "below the start" [⟨start - 1, 0⟩, ⟨start - 1, 0⟩] 5
    "csv=defined segwit=defined" "csv=defined segwit=defined",
  -- Boundary 1 is at S and boundary 2 after it, in the gap. DEFINED, then STARTED at boundary 1, and STARTED at 2.
  -- The adapter walks back from boundary 2 to boundary 0, the base, and forward over boundaries 1 and 2.
  wholeCase "the gap with no signal" gapPeriods 5
    "csv=started segwit=defined" "csv=started segwit=defined",
  -- As above, and 9,575 blocks of period 2 signal: one below the threshold of 9,576. STARTED stays.
  wholeCase "the gap, one signal below the threshold" [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨start + 1, 9575⟩] 5
    "csv=started segwit=defined" "csv=started segwit=defined",
  -- As above with 9,576 signals: STARTED at boundary 1, LOCKED_IN at boundary 2.
  wholeCase "the gap, lock-in at the threshold" [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨start + 1, 9576⟩] 5
    "csv=locked_in segwit=defined" "csv=locked_in segwit=defined",
  -- One more period after the lock-in: ACTIVE. `runStates` gives the state, and `validateStep` then refuses the block.
  wholeCase "the gap, active after lock-in" [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨start + 1, 9576⟩, ⟨start + 2, 0⟩] 5
    "csv=active segwit=defined" "csv=active segwit=defined",
  -- A reset. STARTED at boundary 0, LOCKED_IN at boundary 1, then boundary 2 is below S: DEFINED. STARTED at boundary 3.
  -- The adapter walks back from boundary 3 to boundary 2, the base, and never reads periods 0 and 1.
  wholeCase "a reset after lock-in" [⟨start, 0⟩, ⟨start + 1, 10080⟩, ⟨start - 1, 0⟩, ⟨start, 0⟩] 5
    "csv=started segwit=defined" "csv=started segwit=defined",
  -- A timeout with no signal. STARTED at boundary 1, FAILED at boundary 2, which is at T.
  -- The adapter walks back from boundary 2 to boundary 0, the base, as Core does.
  -- T is after the start time of SegWit, so SegWit is FAILED.
  wholeCase "a timeout with no signal" [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨timeout, 0⟩] 5
    "csv=failed segwit=failed" "csv=failed segwit=failed",
  -- A timeout after a lock-in. LOCKED_IN at boundary 2, so ACTIVE at boundary 3, which is at T.
  -- The adapter walks back from boundary 3 to boundary 0, the base, and gives ACTIVE as Core does (issue 288).
  wholeCase "a timeout after lock-in" [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨start + 1, 9576⟩, ⟨timeout, 0⟩] 5
    "csv=active segwit=failed" "csv=active segwit=failed",
  -- The first boundary, at height 10,079, is at S. The full walk gives STARTED.
  -- `csvBackwardWalk` finds no boundary below it and stops at Core's null boundary, whose state is DEFINED. STARTED.
  wholeCase "the first period at the start" [⟨start, 0⟩] 5
    "csv=started segwit=defined" "csv=started segwit=defined",
  -- The first boundary is at T. From the null boundary, DEFINED goes to FAILED.
  wholeCase "the first period at the timeout" [⟨timeout, 0⟩] 5
    "csv=failed segwit=failed" "csv=failed segwit=failed",
  -- A view from height 20,154, five below boundary 1. The median time past at the boundary needs 11 entries.
  -- The index has an anchor at 20,154, so its walk does not reach height 0.
  (let entries := madeEntries [⟨start - 1, 0⟩, ⟨start, 0⟩] 5
   ⟨"a view without the median input of its boundary", fun _ => adapterText (madeRun entries 20154),
    fun _ => indexText entries 20154, "error: \"short_boundary_window\"", "error: DogeLib.Block.ChainContextError.versionBitsBelowAnchor"⟩),
  -- A view from height 20,149, ten below boundary 1. Boundaries 1 and 2 are in the gap, and have their median inputs.
  -- The base is boundary 0, which the view lacks.
  (let entries := madeEntries gapPeriods 5
   ⟨"a view that does not reach the base", fun _ => adapterText (madeRun entries 20149),
    fun _ => indexText entries 20149,
    "request error: chain does not reach a version-bits boundary below the CSV start",
    "error: DogeLib.Block.ChainContextError.versionBitsBelowAnchor"⟩),
  -- The same view with boundary 2 at T. The walk of the adapter needs boundary 0, below the view.
  -- The history is short, so the adapter assumes FAILED: no boundary of the history is LOCKED_IN or ACTIVE.
  -- On the index side boundary 1 is at S, so the walk needs boundary 0, which the index lacks. No state is supplied.
  (let entries := madeEntries [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨timeout, 0⟩] 5
   ⟨"a view above an anchor, after the timeout", fun _ => adapterText (madeRun entries 20149),
    fun _ => indexText entries 20149, "csv=failed segwit=failed", "error: DogeLib.Block.ChainContextError.versionBitsBelowAnchor"⟩),
  -- The same index with STARTED supplied for CSV at boundary 1, the state that the full chain gives there.
  -- The walk reads it at boundary 1 and does not go below. Boundary 2 is at T: FAILED from STARTED.
  -- SegWit has no supplied state. Boundary 1 is below its start time, so DEFINED, and boundary 2 is past its timeout of 0: FAILED.
  (let entries := madeEntries [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨timeout, 0⟩] 5
   ⟨"a view above an anchor, with a supplied state", fun _ => adapterText (madeRun entries 20149),
    fun _ => indexText entries 20149 ⟨[(key 20159, .started)], []⟩,
    "csv=failed segwit=failed", "csv=failed segwit=failed"⟩),
  -- The same index with LOCKED_IN supplied at boundary 1. No definition checks a supplied state.
  -- LOCKED_IN goes to ACTIVE at boundary 2, also at T, and the context has `csvActive` true.
  (let entries := madeEntries [⟨start - 1, 0⟩, ⟨start, 0⟩, ⟨timeout, 0⟩] 5
   ⟨"a view above an anchor, with a supplied state that is not the chain's", fun _ => adapterText (madeRun entries 20149),
    fun _ => indexText entries 20149 ⟨[(key 20159, .lockedIn)], []⟩,
    "csv=failed segwit=failed", "csv=active segwit=failed"⟩),
  -- The cache. The first call walks boundary 2 at height 30,239 and stores STARTED under that height.
  (let entries := madeEntries gapPeriods 0
   ⟨"the cache after the first walk",
    fun _ => match runStates (madeRun entries) with
      | .ok (_, run) => (match run.csvCache with
        | some (height, state) => s!"cache={height}:{state.name}"
        | none => "cache=none")
      | .error f => failureText f,
    fun _ => indexText entries, "cache=30239:started", "csv=started segwit=defined"⟩),
  -- A hit. One more block keeps the aligned boundary at 30,239, and the second call reads the cache.
  (let entries := madeEntries gapPeriods 0
   ⟨"a cache hit after one more block",
    fun _ => match runStates (madeRun entries) with
      | .ok (_, run) => adapterText (pushBlock run (start + 1) 1)
      | .error f => failureText f,
    fun _ => indexText (madeEntries gapPeriods 1), "csv=started segwit=defined", "csv=started segwit=defined"⟩),
  -- A hit returns the cached state without a walk. A run never holds this cache: LOCKED_IN is not the state at 30,239.
  (let entries := madeEntries gapPeriods 5
   ⟨"a hit on a made cache", fun _ => adapterText (madeRun entries 0 (some (30239, .lockedIn))),
    fun _ => indexText entries, "csv=locked_in segwit=defined", "csv=started segwit=defined"⟩),
  -- A transition. The cache holds the state at 30,239, and the aligned boundary is 40,319, so the adapter walks again.
  -- Period 3 has 9,576 signals: LOCKED_IN.
  (let entries := madeEntries (gapPeriods ++ [⟨start + 2, 9576⟩]) 5
   ⟨"a cache from the boundary before", fun _ => adapterText (madeRun entries 0 (some (30239, .started))),
    fun _ => indexText entries, "csv=locked_in segwit=defined", "csv=locked_in segwit=defined"⟩)]

/-- Whether a result is an error of its side, and not a pair of states. -/
def refuses (result : String) : Bool := result.startsWith "error" || result.startsWith "request error"

/-- How the two results of a case relate. -/
def relation (adapter index : String) : String :=
  if adapter.startsWith "cache=" then "the cache entry"
  else match refuses adapter, refuses index with
    | true, true => "both refuse"
    | true, false => "only the index side gives states"
    | false, true => "only the adapter gives states"
    | false, false => if adapter == index then "agree" else "differ"

/--
Every made case, on at most four threads.
The result is the number of cases whose results are not the derived ones.
A case in which the two sides differ as derived is not a failure.
-/
def compareViews : IO Nat := do
  let mut failures := 0
  let mut agree := 0
  let mut remaining := viewCases
  while !remaining.isEmpty do
    let batch := remaining.take 4
    remaining := remaining.drop 4
    let tasks := batch.map fun c => (c, Task.spawn fun _ => (c.adapter (), c.index ()))
    for (c, task) in tasks do
      let (adapter, index) := task.get
      let ok := adapter == c.adapterExpected && index == c.indexExpected
      if relation adapter index == "agree" then agree := agree + 1
      IO.println s!"{if ok then "ok  " else "FAIL"} {c.name}: {relation adapter index}"
      IO.println s!"       adapter: {adapter}"
      IO.println s!"       index:   {index}"
      unless ok do
        IO.println s!"       derived: adapter: {c.adapterExpected}"
        IO.println s!"       derived: index:   {c.indexExpected}"
        failures := failures + 1
  IO.println s!"views: {viewCases.length} cases, {agree} with equal states, {failures} failed"
  return failures

/-! ## A supplied start -/

/-- The committed header runs below the rule-change blocks (`tests/block/mainnet-blocks/version-bits-headers`). -/
def headersPath : String := "tests/block/mainnet-blocks/version-bits-headers/headers.bin"

/-- The manifest of the header runs. -/
def headersManifestPath : String := "tests/block/mainnet-blocks/version-bits-headers/manifest.json"

/-- The committed rule-change blocks (`tests/block/mainnet-blocks/rule-changes`). -/
def ruleBlocksPath : String := "tests/block/mainnet-blocks/rule-changes/blocks.bin"

/-- A natural number of a JSON value, or an error with the name `what`. -/
def jsonNat (what : String) (j : Json) : IO Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw (IO.userError s!"{what} is not a natural number")

/--
The committed pure headers from the first height of a run to `top`, with that first height.
The run is the one of the manifest that holds `top`, or that ends below a rule-change block at or below `top`.
The headers above the run come from the rule-change blocks.
-/
def committedHeaders (top : Nat) : IO (Nat × List PureBlockHeader) := do
  let manifest ← match Json.parse (← IO.FS.readFile headersManifestPath) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{headersManifestPath}: {e}")
  let .arr runs := field manifest "runs" | throw (IO.userError "the manifest has no runs")
  let bytes ← IO.FS.readBinFile headersPath
  let mut offset := 0
  for run in runs do
    let first ← jsonNat "first" (field run "first")
    let count ← jsonNat "count" (field run "count")
    let join ← jsonNat "links_to" (field run "links_to")
    if first ≤ top && top ≤ join + 3 then
      let mut headers : Array PureBlockHeader := #[]
      for i in [0:min count (top + 1 - first)] do
        let raw := (bytes.extract (offset + i * 80) (offset + i * 80 + 80)).toList
        match (Serialization.Codec.decode raw : Option (PureBlockHeader × List UInt8)) with
        | some (header, []) => headers := headers.push header
        | _ => throw (IO.userError s!"{headersPath}: the header at {first + i} does not decode")
      if join ≤ top then
        let blocks ← readBlocks ruleBlocksPath top
        for height in [join:top + 1] do
          let some (_, raw) := blocks.find? (·.1 == height)
            | throw (IO.userError s!"{ruleBlocksPath}: no block at height {height}")
          match Block.decodeComplete .allowWitness raw with
          | .ok b => headers := headers.push b.header.pure
          | .error _ => throw (IO.userError s!"{ruleBlocksPath}: the block at {height} does not decode")
      return (first, headers.toList)
    offset := offset + count * 80
  throw (IO.userError s!"no committed header run holds height {top}")

/--
Whether a version signals no deployment at all: its top three bits are not `001`.
`LinkedFresh` and `QuietVersions` are about every `Deployment`, not only CSV and SegWit.
A version with the top bits `001` has bit 29 set, so it signals a deployment with that bit.
So the test of the top bits is the condition for every deployment, and not a stronger one.
-/
def signalsNone (nVersion : UInt32) : Bool := nVersion &&& versionBitsTopMask != versionBitsTopBits

/-- Whether the headers link from the hash `t` in order, with hashes that are not in `keys` and all differ, and with no signalling version: `LinkedFresh` as a test. -/
def linkedFresh : Hash256 → List Hash256 → List PureBlockHeader → Bool
  | _, _, [] => true
  | t, keys, header :: rest =>
    header.hashPrevBlock == t && !keys.contains header.getHash && signalsNone header.nVersion &&
      linkedFresh header.getHash (header.getHash :: keys) rest

/-- Whether a state is `DEFINED`, `STARTED` or `FAILED`. -/
def notLocked (s : ThresholdState) : Bool := s != .lockedIn && s != .active

/-- The first run and the options of a request, and the run after one step on the bytes of a block. -/
def startAndStep (request : Args) (bytes : List UInt8) :
    Except Failure (ValidateOptions × ValidateRun × ValidateRun) := do
  let (opts, start) ← validateStart request
  let next ← validateStep opts start bytes
  return (opts, start, next)

/--
The adapter and `validateChainStep` on the control case of one group of the negative corpus, from a supplied start.

The index is `anchorIndex` of the committed headers from the first height of their run to the predecessor of the block.
The request is the request of the group with its `chain` cut to these heights.
The program computes each hypothesis of `anchorRel_start` and of `adapterRun_validateChain_of_anchor` on that start.
With `below` false they must all hold, and both paths must accept the block with one tip and one coin set.
With `below` true the group is a negative control above height 1,034,383.
The index then lacks the BIP34 ancestor, the adapter accepts the block, and `validateChainStep` must return `bip34AncestorBelowAnchor` with a supplied `FAILED` state for each deployment.
In both forms the adapter must give one response on the cut request and on the request of the group.
The result is the number of failed checks.
-/
def compareAnchor (below : Bool) (path : String) : IO Nat := do
  let group ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{path}: {e}")
  let place := match field group "group" with
    | .str name => name
    | _ => path
  let .obj request := field group "request" | throw (IO.userError s!"{path}: no request")
  let .arr cases := field group "cases" | throw (IO.userError s!"{path}: no cases")
  let some control := cases.find? (fun c => field c "case" == .str "control")
    | throw (IO.userError s!"{path}: no control case")
  let bytes ← match field control "blocks_hex" with
    | .arr #[.str hex] => match bytesOfHexChars hex.toList with
      | some bytes => pure bytes
      | none => throw (IO.userError s!"{path}: the block of the control is not hexadecimal")
    | _ => throw (IO.userError s!"{path}: the control does not have one block")
  let b ← match Block.decodeComplete .allowWitness bytes with
    | .ok b => pure b
    | .error _ => throw (IO.userError s!"{path}: the block of the control does not decode")
  let .arr chain := field (.obj request) "chain" | throw (IO.userError s!"{path}: no chain")
  let top ← jsonNat "the height of the predecessor" (field (chain[0]?.getD .null) "height")
  let (base, headers) ← committedHeaders top
  let anchor :: above := headers | throw (IO.userError s!"{path}: no committed header")
  -- The request with its chain cut to the heights of the committed headers.
  let mut kept : Array Json := #[]
  for entry in chain do
    if base ≤ (← jsonNat "a chain height" (field entry "height")) then kept := kept.push entry
  let cut : Args := request.insert "chain" (.arr kept)
  let (opts, start, next) ← match startAndStep cut bytes with
    | .ok r => pure r
    | .error f => throw (IO.userError s!"{place}: the adapter on the cut request: {failureText f}")
  let (_, _, nextFull) ← match startAndStep request bytes with
    | .ok r => pure r
    | .error f => throw (IO.userError s!"{place}: the adapter on the request: {failureText f}")
  -- The index side.
  let index := anchorIndex anchor base (blockProof anchor.nBits) above
  let t := lastHash anchor.getHash above
  let some e := index.lookup t | throw (IO.userError s!"{place}: the index has no entry of the tip")
  let aligned := ancestorHashAt index (e.height + 1) t e (e.height - (e.height + 1) % minerConfirmationWindow)
  let cache : VersionBitsCache := if below then
      match aligned with
      | some h => ⟨[(h, .failed)], [(h, .failed)]⟩
      | none => .empty
    else .empty
  let st : ChainState := ⟨index, start.coins, some t, cache⟩
  let ancestor := ancestorHashAt index (e.height + 1) t e bip34Height
  let hash := b.header.pure.getHash
  let step := validateChainStep Script.coreVerifier true opts.checkMerkle opts.time false st b
  let accepted := next.view.length == start.view.length + 1
  let mut checks : List (String × Bool) := [
    ("check_pow is true", opts.checkPow),
    ("the headers link, with hashes that all differ and no signal",
      0 < base && base + above.length < 2147483647 && signalsNone anchor.nVersion &&
        linkedFresh anchor.getHash [anchor.getHash] above),
    ("the entry of the tip is at the height of the predecessor", e.height == top),
    ("the index is well formed", checkWellFormed .mainnet index),
    ("the index has no failure flag",
      index.failedBlocks.isEmpty && index.entries.all fun pair => !pair.2.failedValid && !pair.2.failedChild),
    ("the view of the cut request is the whole chain of the tip's entry", ancestorChain index e == start.view),
    ("the run has no tip", start.tip == none),
    ("each supplied state is not locked in", cache.csv.all (notLocked ·.2) && cache.segwit.all (notLocked ·.2)),
    ("the walk of CSV has a value", (versionBitsStateBounded csvDeployment index cache.csv t e).isSome),
    ("the walk of SegWit has a value", (versionBitsStateBounded segwitDeployment index cache.segwit t e).isSome),
    ("the first block names the tip", b.header.pure.hashPrevBlock == t),
    ("the index has no entry under the hash of the block", (index.lookup hash).isNone),
    ("the adapter accepts the block", accepted && next.tip == some hash),
    ("the adapter gives one response on the cut request and on the request of the group",
      (validateResult next).compress == (validateResult nextFull).compress)]
  if below then
    checks := checks ++ [
      ("the predecessor is above height 1,034,383", decide (bip34Height < e.height)),
      ("the run has a BIP34 ancestor, and the index lacks its entry", start.ancestor.isSome && ancestor.isNone),
      ("validateChainStep returns bip34AncestorBelowAnchor",
        (match step with
          | .error (.context .bip34AncestorBelowAnchor) => true
          | _ => false)),
      ("without a supplied state, validateChainStep returns versionBitsBelowAnchor",
        (match validateChainStep Script.coreVerifier true opts.checkMerkle opts.time false
            ⟨index, start.coins, some t, .empty⟩ b with
          | .error (.context .versionBitsBelowAnchor) => true
          | _ => false))]
  else
    checks := checks ++ [
      ("the BIP34 ancestor of the run is that of the index",
        start.ancestor == ancestor && (decide (e.height < bip34Height) || ancestor.isSome)),
      ("validateChainStep accepts the block, with the tip and the coin set of the adapter",
        (match step with
          | .ok st' => st'.tip == next.tip && st'.coins.entries.toList == next.coins.entries.toList
          | .error _ => false))]
  let mut failures := 0
  for (name, ok) in checks do
    failures := failures + (← require place name ok)
  let stepText := match step with
    | .ok _ => "accepted"
    | .error err => reprStr err
  IO.println s!"{if failures == 0 then "ok  " else "FAIL"} {place}: block {top + 1}, index {base} to {top}, {index.entries.length} entries, view {start.view.length} of {chain.size} entries"
  IO.println s!"       ancestor: {(ancestor.map fun h => hexOf h.displayBytes).getD "none"}, validateChainStep: {stepText}"
  return failures

/-- `compareAnchor` on each group, with its number of failed checks. -/
def compareAnchors (below : Bool) (paths : List String) : IO Nat := do
  let mut failures := 0
  for path in paths do
    failures := failures + (← compareAnchor below path)
  IO.println s!"anchor: {paths.length} groups, {failures} failed checks"
  return failures

end ChainAdapter

/-- The comparison of the two paths. The arguments are in `docs/chain-adapter.md`. -/
def main (argv : List String) : IO UInt32 := do
  let failures ← match argv with
    | ["blocks", path, last] => ChainAdapter.compareBlocks path last.toNat!
    | ["views"] => ChainAdapter.compareViews
    | ["all", path, last] => do
      let blocks ← ChainAdapter.compareBlocks path last.toNat!
      pure (blocks + (← ChainAdapter.compareViews))
    | "anchor" :: paths => ChainAdapter.compareAnchors false paths
    | "anchor-below" :: paths => ChainAdapter.compareAnchors true paths
    | ["time", "chain", path, last] => ChainAdapter.timeBlocks true path last.toNat!
    | ["time", "adapter", path, last] => ChainAdapter.timeBlocks false path last.toNat!
    | _ => do
      IO.eprintln "usage: chain-adapter-compare (blocks|all) BLOCKS_BIN LAST | views | (anchor|anchor-below) GROUP_JSON... | time (chain|adapter) BLOCKS_BIN LAST"
      pure 1
  return if failures == 0 then 0 else 1
