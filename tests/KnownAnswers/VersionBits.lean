import DogeLib.Block

/-!
## The bounded version-bits walk

`versionBitsStateAt` is the recursion of `GetStateFor` in `src/versionbits.cpp`, lines 36 to 103, at Core `e0a1c15` (SOURCES.md, D102).
The cases run it on made indexes with a period of 12 blocks and a threshold of 9.
The made deployment has bit 0, the start time 1000 and the timeout 2000.
All blocks of a period have one time, which is then the median time past at its boundary.
The first blocks of a period signal: their version is `0x20000001`.

A person derived each expected state from Core's switch (lines 63 to 101), and the comment of each case gives the derivation.
No expected value comes from `versionBitsStateAt`, `thresholdStep` or `versionBitsStateFull`.
The cases above an anchor use an index whose lowest entry has no predecessor.
-/

namespace KnownAnswers.VersionBits

open DogeLib
open DogeLib.Block

/-- The made deployment: bit 0, start time 1000, timeout 2000. -/
def dep : Deployment := ⟨0, 1000, 2000⟩

/-- The period of the made chains. It is at least the eleven blocks of a median time past. -/
def period : Nat := 12

/-- The threshold of the made chains. -/
def threshold : Nat := 9

/-- The made hash of the block at a height: the height as a little-endian number of 32 bytes. -/
def key (height : Nat) : Hash256 :=
  ⟨(List.range 32).map fun i => UInt8.ofNat (height >>> (8 * i)), by simp⟩

/-- The index of a made chain from the height `lowest` up. Each period is its time and its number of blocks that signal. The entry at `lowest` has no predecessor. -/
def madeIndex (periods : List (UInt32 × Nat)) (lowest : Nat := 0) : HeaderIndex :=
  let entries : Array (UInt32 × UInt32) := periods.foldl (fun acc p =>
    acc ++ (Array.range period).map fun i => (p.1, if i < p.2 then 0x20000001 else 1)) #[]
  let heights := (List.range (entries.size - lowest)).map fun i => entries.size - 1 - i
  ⟨heights.map fun h =>
    let (time, version) := entries.getD h (0, 0)
    (key h, ⟨⟨version, key (h - 1), Hash256.zero, time, 0x1e0ffff0, 0⟩, h,
      if h == lowest then none else some (key (h - 1)), false, false, false, 0⟩), []⟩

/-- The state at the last boundary of a made chain, for the block after it. -/
def stateOf (periods : List (UInt32 × Nat)) (lowest : Nat := 0) (cache : List (Hash256 × ThresholdState) := []) :
    Option ThresholdState :=
  let index := madeIndex periods lowest
  let top := periods.length * period - 1
  (index.lookup (key top)).bind fun b =>
    versionBitsStateAt dep threshold period index cache (periods.length + 1) (key top) b

/-- The cases: a name, the state that the walk gives, and the derived state. -/
def cases : List (String × Option ThresholdState × Option ThresholdState) := [
  -- The median 999 is below the start time: DEFINED (lines 44 to 47). The 12 signals are not read.
  ("a boundary below the start", stateOf [(999, 12)], some .defined),
  -- The first boundary is DEFINED. At the second, 1000 is at the start time and below the timeout: STARTED (lines 64 to 69).
  ("the start time", stateOf [(999, 0), (1000, 0)], some .started),
  -- DEFINED, STARTED. At the third, 8 signals are below the threshold of 9: STARTED (lines 72 to 89).
  ("eight signals", stateOf [(999, 0), (1000, 0), (1001, 8)], some .started),
  -- DEFINED, STARTED. At the third, 9 signals reach the threshold: LOCKED_IN.
  ("nine signals", stateOf [(999, 0), (1000, 0), (1001, 9)], some .lockedIn),
  -- DEFINED, STARTED, LOCKED_IN. LOCKED_IN goes to ACTIVE (lines 91 to 95).
  ("one period after the lock-in", stateOf [(999, 0), (1000, 0), (1001, 9), (1002, 0)], some .active),
  -- DEFINED, STARTED, LOCKED_IN. The last median is at the timeout, and LOCKED_IN still goes to ACTIVE.
  ("a timeout after a lock-in", stateOf [(999, 0), (1000, 0), (1001, 9), (2000, 0)], some .active),
  -- DEFINED, STARTED. At the third, the median is at the timeout: FAILED (lines 73 to 76). The 12 signals are not counted.
  ("a timeout from STARTED", stateOf [(999, 0), (1000, 0), (2000, 12)], some .failed),
  -- The fourth boundary is below the start time, so the backward walk stops there with DEFINED. The fifth: STARTED.
  ("a boundary below the start after a lock-in",
    stateOf [(999, 0), (1000, 0), (1001, 9), (999, 0), (1000, 0)], some .started),
  -- The first boundary is at the start time. Before it is the null boundary, DEFINED (lines 39 to 43): STARTED.
  ("the first boundary at the start", stateOf [(1000, 0)], some .started),
  -- The chain of "one period after the lock-in" from height 30. The walk needs the median at height 35,
  -- which reads heights 25 to 35. The index lacks 25 to 29: no value.
  ("above an anchor, without the median of a boundary",
    stateOf [(999, 0), (1000, 0), (1001, 9), (1002, 0)] 30, none),
  -- The same index with LOCKED_IN supplied at the boundary at height 35. The walk reads it first (line 38): ACTIVE.
  ("above an anchor, with a supplied state",
    stateOf [(999, 0), (1000, 0), (1001, 9), (1002, 0)] 30 [(key 35, .lockedIn)], some .active),
  -- The chain of "a boundary below the start after a lock-in" from height 36. The boundary at height 47 has the
  -- median 999 over heights 37 to 47, so the walk stops there with DEFINED. The last boundary: STARTED.
  ("above an anchor, with the base in the index",
    stateOf [(999, 0), (1000, 0), (1001, 9), (999, 0), (1000, 0)] 36, some .started),
  -- The chain of "nine signals" from height 13. The boundary at height 23 has the median 1000, so the walk
  -- needs the boundary at height 11, which the index lacks: no value.
  ("above an anchor, without the boundary before", stateOf [(999, 0), (1000, 0), (1001, 9)] 13, none),
  -- The same index with STARTED supplied at height 23. The last period, heights 24 to 35, has 9 signals: LOCKED_IN.
  ("above an anchor, with a supplied state and a count",
    stateOf [(999, 0), (1000, 0), (1001, 9)] 13 [(key 23, .started)], some .lockedIn)]

/-- Runs the cases and reports each that does not give its derived state. -/
def check : IO Nat := do
  let mut failures := 0
  for (name, got, expected) in cases do
    unless got == expected do
      IO.eprintln s!"FAIL version bits: {name}: got {reprStr got}, expected {reprStr expected}"
      failures := failures + 1
  IO.println s!"version bits: {cases.length} cases of the bounded walk, {failures} failures"
  return failures

/-- The named checks of this topic. -/
def checks : List (String × IO Nat) := [("the bounded version-bits walk", check)]

end KnownAnswers.VersionBits
