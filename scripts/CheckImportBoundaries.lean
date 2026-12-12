import Lean

/-!
Check the import boundaries of the root package and of the two optional packages.

The baseline libraries, `DogeLib`, `Proofs`, `Exports` and `ExportProofs`, must not import the dependencies of an optional package or a proposed revision under `DogeLib.Proposals`.
The proposal libraries, `Proposals`, `ProposalProofs` and `ProposalExports`, must not import the dependencies of an optional package.
The optional packages are `Refinement/` and `CurveProofs/` (design record 0016, section 5), and their dependencies are the prefixes of `optionalPrefixes`.

`ProposalExports` is under `DogeLib.Proposals`, so a baseline library that imports it fails the first rule.
Design record 0007, section 4, sets the boundary for proposals, and design record 0011, decision 10, adds `ProposalExports`.
The specification, `DogeLib`, and the export libraries, `Exports` and `ProposalExports`, must not import a module of a proof library.
ARCHITECTURE.md states that the specification builds and links without the proofs.

No baseline or proposal library may import the test-only library `ProposalExamples`, which holds the two examples of the framework.

A module of a proof library has `Proofs` as a component of its name.

The proof libraries of the specification and of the proposals, `Proofs` and `ProposalProofs`, must not import a module of an export library.
A module of an export library has `Exports` as a component of its name.
The library `ExportProofs` holds the theorems about export code, under `DogeLib.Exports.Proofs` and each `Exports.Proofs` tree, and it may import both.
So a project that imports `DogeLib.Proofs` loads no oracle code.

With module names as arguments, the check loads those modules as roots instead of the default ones.
A module under `DogeLib.Proposals` is a proposal root, and any other module is a baseline root.
The check applies the rule of its kind to each of those modules.
It applies the proof rule to each module that is no proof module, and the export rule to each proof module that is no export module.
`scripts/test_import_boundaries.sh` uses that form to plant a forbidden import.

With `--package CurveProofs` or `--package Refinement`, the check applies the rules of that optional package instead.
Run that form through the package, so that its modules are on the search path:

    lake -d CurveProofs env lean --run scripts/CheckImportBoundaries.lean --package CurveProofs
    lake -d Refinement env lean --run scripts/CheckImportBoundaries.lean --package Refinement

No module of `CurveProofs` may import `Aeneas`, `AeneasMeta`, `Refinement`, `DogeLib.Proposals` or `ProposalExamples`.
No module of `Refinement` may import `CurveProofs`.
Module names after the package load those modules as roots instead of the root module of the package.
`scripts/test_curve_proofs_boundaries.sh` uses that form to plant a forbidden import in the package.
-/

open Lean

/-- The module prefixes that the two optional packages own. No library of the root package may import one. -/
def optionalPrefixes : List Name := [`Aeneas, `AeneasMeta, `Mathlib, `Refinement, `CurveProofs]

/-- The prefixes that a module of an optional package must not import, or `none` for another name. -/
def packageForbidden : String → Option (List Name)
  | "CurveProofs" => some [`Aeneas, `AeneasMeta, `Refinement, `DogeLib.Proposals, `ProposalExamples]
  | "Refinement" => some [`CurveProofs]
  | _ => none

/-- The roots of the baseline libraries. -/
def baselineRoots : List Name := [`DogeLib, `DogeLib.Proofs, `DogeLib.Exports, `DogeLib.Exports.Proofs]

/-- The roots of the proposal libraries. -/
def proposalRoots : List Name := [`DogeLib.Proposals, `DogeLib.Proposals.Proofs, `DogeLib.Proposals.Exports]

/-- The module prefix of the test-only library with the examples of the framework. -/
def testPrefixes : List Name := [`ProposalExamples]

/-- The roots of the specification and of the export libraries, which must not import a proof module. -/
def proofFreeRoots : List Name := [`DogeLib, `DogeLib.Exports, `DogeLib.Serialization.Exports,
  `DogeLib.Transaction.Exports, `DogeLib.Work.Exports, `DogeLib.Block.Exports, `DogeLib.Cryptography.Exports,
  `DogeLib.Script.Exports, `DogeLib.Proposals.Exports]

/-- Whether a module belongs to a proof library: a component of its name is `Proofs`. -/
def isProofModule (m : Name) : Bool := m.components.contains `Proofs

/-- Whether a module belongs to an export library, or to the proofs about one: a component of its name is `Exports`. -/
def isExportModule (m : Name) : Bool := m.components.contains `Exports

/-- The roots of the proof libraries that must not import a module of an export library. -/
def exportFreeRoots : List Name := [`DogeLib.Proofs, `DogeLib.Proposals.Proofs]

/-- The modules that `roots` import, directly or transitively, and the roots themselves. -/
partial def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let index : Std.HashMap Name Nat := env.header.moduleNames.foldl (init := {}) fun m n => m.insert n m.size
  let rec go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | m :: rest =>
      if seen.contains m then go rest seen
      else
        let imports := match index[m]? with
          | some i => (env.header.moduleData[i]!.imports.map (·.module)).toList
          | none => []
        go (imports ++ rest) (seen.insert m)
  return go roots {}

/-- The modules of `closure env roots` with a name under one of `forbidden`. -/
def forbiddenImports (env : Environment) (roots forbidden : List Name) : Array Name :=
  ((closure env roots).toArray.filter fun m => forbidden.any (·.isPrefixOf m)).qsort Name.lt

/-- The rules of an optional package: load its root module, or the given modules, and reject the forbidden prefixes. -/
unsafe def checkPackage (package : String) (modules : List String) : IO UInt32 := do
  let some forbidden := packageForbidden package
    | IO.eprintln s!"unknown package {package}: expected CurveProofs or Refinement"
      return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let roots := if modules.isEmpty then [package.toName] else modules.map String.toName
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (loadExts := true) (level := .private)
  let bad := forbiddenImports env roots forbidden
  for m in bad do
    IO.eprintln s!"forbidden import in the package {package}: {m}"
  unless bad.isEmpty do
    return 1
  IO.println s!"import boundaries: {roots} of the package {package} import no module of {forbidden}"
  return 0

/-- Load the libraries and reject the forbidden prefixes in their transitive imports. -/
unsafe def main (args : List String) : IO UInt32 := do
  if let "--package" :: rest := args then
    match rest with
    | package :: modules => return ← checkPackage package modules
    | [] =>
      IO.eprintln "usage: --package CurveProofs|Refinement [Module ...]"
      return 2
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let json ← match Json.parse manifest with
    | .ok json => pure json
    | .error e => throw (IO.userError e)
  let packages ← match json.getObjValAs? (Array Json) "packages" with
    | .ok packages => pure packages
    | .error e => throw (IO.userError e)
  unless packages.isEmpty do
    IO.eprintln "root package dependencies are not empty"
    return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let custom := !args.isEmpty
  let given := args.map String.toName
  let (roots, proposals) := if custom then given.partition fun m => !(Name.isPrefixOf `DogeLib.Proposals m)
    else (baselineRoots, proposalRoots)
  let loaded := if custom then given else roots ++ proposals ++ proofFreeRoots
  let env ← importModules (loaded.toArray.map fun m => { module := m }) {} (loadExts := true) (level := .private)
  let baselineBad := forbiddenImports env roots (optionalPrefixes ++ [`DogeLib.Proposals] ++ testPrefixes)
  for m in baselineBad do
    IO.eprintln s!"forbidden import in a baseline library: {m}"
  let proposalRefinement := forbiddenImports env proposals optionalPrefixes
  for m in proposalRefinement do
    IO.eprintln s!"forbidden dependency of an optional package in a proposal library: {m}"
  let proposalTest := forbiddenImports env proposals testPrefixes
  for m in proposalTest do
    IO.eprintln s!"forbidden test import in a proposal library: {m}"
  let proposalBad := proposalRefinement ++ proposalTest
  let proofRoots := if custom then given.filter (!isProofModule ·) else proofFreeRoots
  let proofBad := ((closure env proofRoots).toArray.filter isProofModule).qsort Name.lt
  for m in proofBad do
    IO.eprintln s!"forbidden proof import in the specification or an export library: {m}"
  let exportRoots := if custom then given.filter (fun m => isProofModule m && !isExportModule m)
    else exportFreeRoots
  let exportBad := ((closure env exportRoots).toArray.filter isExportModule).qsort Name.lt
  for m in exportBad do
    IO.eprintln s!"forbidden export import in a proof library: {m}"
  unless baselineBad.isEmpty && proposalBad.isEmpty && proofBad.isEmpty && exportBad.isEmpty do
    return 1
  if custom then
    IO.println s!"import boundaries: {roots} import no dependency of an optional package, no module of DogeLib.Proposals or ProposalExamples and no proof module; {proposals} import no dependency of an optional package, no module of ProposalExamples and no proof module; a proof module outside an export tree imports no export module"
  else
    IO.println "import boundaries: the root package has no dependencies; DogeLib, Proofs, Exports and ExportProofs import neither dependencies of an optional package, DogeLib.Proposals nor ProposalExamples; Proposals, ProposalProofs and ProposalExports import neither dependencies of an optional package nor ProposalExamples; DogeLib, Exports and ProposalExports import no proof module; Proofs and ProposalProofs import no export module"
  return 0
