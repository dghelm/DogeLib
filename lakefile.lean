import Lake
open Lake DSL System

/-!
Lake build for `DogeLib`.

The root package uses Lean core and has no Lake dependencies.
The optional package under Refinement owns Aeneas and Mathlib.
ARCHITECTURE.md describes the libraries and what each may import.
The layout adapts EthLib's `lakefile.lean` at commit `6a93711`.
The current pin `bb6dfe5` adds targets and release metadata that DogeLib does not adopt.
-/

package «DogeLib» where

/-- The executable specification. It never imports a proof. -/
@[default_target]
lean_lib «DogeLib» where
  -- Lean v4.35.0, Source Files and Modules, section 5.4.
  -- Ordinary importers load public definitions without private proof bodies.
  requiresModuleSystem := true
  precompileModules := true

/-- Theorems about the specification, in a separate library rooted at
`DogeLib/Proofs.lean`, so that the specification never depends on it.
`precompileModules` is off: theorems produce no code.

Each layer's proof tree is also a root, so that its modules belong to
this library rather than to `DogeLib`. -/
@[default_target]
lean_lib «Proofs» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Proofs, `DogeLib.Base.Proofs, `DogeLib.Cryptography.Proofs,
    `DogeLib.Block.Proofs, `DogeLib.Script.Proofs, `DogeLib.Serialization.Proofs, `DogeLib.Transaction.Proofs, `DogeLib.Work.Proofs]
  precompileModules := false

/-- The oracle and its operations, in a separate library rooted at
`DogeLib/Exports.lean`, so that a project that imports the specification
gets no IO code. Each layer's export tree is also a root, so that its
modules belong to this library rather than to `DogeLib`.

`precompileModules` is off. With it on, Lake v4.35.0 reports a build cycle,
because the library's shared object contains the executable's root module.
No module evaluates oracle code during elaboration, and the executable
compiles the code itself. -/
@[default_target]
lean_lib «Exports» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Exports, `DogeLib.Serialization.Exports, `DogeLib.Transaction.Exports,
    `DogeLib.Work.Exports, `DogeLib.Block.Exports, `DogeLib.Cryptography.Exports, `DogeLib.Script.Exports]
  precompileModules := false

/-- Theorems that relate code of the `Exports` library to the specification,
rooted at `DogeLib/Exports/Proofs.lean` and at each proof tree under a
layer's `Exports` directory. It may import `DogeLib`, `Proofs` and `Exports`.
`Proofs` and `Exports` do not import it, and
`scripts/CheckImportBoundaries.lean` checks that `Proofs` imports no module
of `Exports`. `precompileModules` is off, as for `Proofs`. -/
@[default_target]
lean_lib «ExportProofs» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Exports.Proofs, `DogeLib.Block.Exports.Proofs]
  precompileModules := false

/-- Proposed revisions of the baseline, and the framework that states them
(design record 0007). Rooted at `DogeLib/Proposals.lean`. It may import
`DogeLib`. No baseline library imports it, and
`scripts/CheckImportBoundaries.lean` checks that boundary. The examples of
the framework are in the test-only `ProposalExamples` library.
`precompileModules` is off, as for `Proofs`. -/
@[default_target]
lean_lib «Proposals» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Proposals]
  precompileModules := false

/-- Theorems about the proposed revisions, rooted at
`DogeLib/Proposals/Proofs.lean` and at each proof tree under
`DogeLib/Proposals`. It may import `Proposals`, `DogeLib` and `Proofs`. -/
@[default_target]
lean_lib «ProposalProofs» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Proposals.Proofs, `DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs,
    `DogeLib.Proposals.Framework.Proofs, `DogeLib.Proposals.No64ByteTransactions.Proofs, `DogeLib.Proposals.RelativeLockTime.Proofs]
  precompileModules := false

/-- The operations of the proposal executable, rooted at
`DogeLib/Proposals/Exports.lean` (design record 0011, decision 10).
It may import `Proposals`, `Exports` and `DogeLib`. No baseline library
imports it. `precompileModules` is off, as for `Exports`. -/
@[default_target]
lean_lib «ProposalExports» where
  requiresModuleSystem := true
  roots := #[`DogeLib.Proposals.Exports]
  precompileModules := false

/-- The oracle: answers requests in the record format of `docs/oracle.md`,
one JSON object per line on standard input and output. -/
lean_exe «dogelib-oracle» where
  root := `DogeLib.Exports.Main

/-- The proposal executable: every operation of `dogelib-oracle`, plus
`block.validate` and `block.contextual_check_body` with the argument `revision`
(design record 0011, section 10.2, and design record 0012, section 10.2).
Its entry point is `scripts/ProposalOracle.lean`, and every other definition
is in the `ProposalExports` library. -/
@[default_target]
lean_exe «dogelib-proposal-oracle» where
  srcDir := "scripts"
  root := `ProposalOracle

/-- Checks the compiled declarations of every library: their axioms, and any
construct the kernel cannot unfold or the compiler runs differently. Run it
after `lake build` with `lake exe check-decls`. -/
lean_exe «check-decls» where
  srcDir := "scripts"
  root := `CheckDecls
  supportInterpreter := true
  -- The checker loads private proof bodies to inspect their dependencies.
  allowNonModules := true

/-- Declarations the check must catch, and one module it must pass. Not a
default target: `scripts/test_check_decls.sh` builds and checks it. -/
lean_lib «CheckDeclsTest» where
  srcDir := "scripts"
  roots := #[`CheckDeclsTest, `CheckDeclsForeign, `CheckDeclsForeignSorry]
  -- The classic root checks findings behind ordinary module boundaries.
  allowNonModules := true

/-- Topic modules for the compiled known answers. -/
lean_lib «KnownAnswersTests» where
  srcDir := "tests"
  globs := #[.submodules `KnownAnswers]
  allowNonModules := true

/-- Known answers from independent sources, run through the compiled specification.
`lake test` runs the driver in `tests/KnownAnswers.lean`. -/
@[test_driver]
lean_exe «known-answers» where
  srcDir := "tests"
  root := `KnownAnswers
  allowNonModules := true

/-- Test-only comparison of `validateChain` with the adapter of `block.validate`
on the same blocks and on made chain views (`docs/chain-adapter.md`).
Outside the default targets. -/
lean_exe «chain-adapter-compare» where
  srcDir := "tests"
  root := `ChainAdapter
  allowNonModules := true

/-- Generated transaction workloads for reader timing, outside the default targets. -/
lean_exe «bench-transaction-reader» where
  srcDir := "scripts"
  root := `BenchTransactionReader
  allowNonModules := true

/-- The two examples of the proposal framework, `ExampleFaultyLocktime` and
`ExampleVersionVerify`, with their theorems and the revisions of the test
executable. Test-only: no production library imports it, and
`scripts/CheckImportBoundaries.lean` checks that boundary. It may import
every production library. `precompileModules` is off, as for `Proposals`. -/
@[default_target]
lean_lib «ProposalExamples» where
  srcDir := "tests"
  requiresModuleSystem := true
  roots := #[`ProposalExamples, `ProposalExamples.Proofs, `ProposalExamples.ExampleFaultyLocktime.Proofs,
    `ProposalExamples.ExampleVersionVerify.Proofs, `ProposalExamples.Exports]
  precompileModules := false

/-- The test build of the proposal executable: the operations of
`dogelib-proposal-oracle`, whose argument `revision` also names the two
examples of `ProposalExamples`. The tests of the proposal executable and
of the impact tools run it. -/
@[default_target]
lean_exe «proposal-test-oracle» where
  srcDir := "tests"
  root := `ProposalTestOracle

/-- Test-only replay of named proposals on oracle-shaped legacy spend requests. -/
@[default_target]
lean_exe «proposal-replay» where
  srcDir := "tests"
  root := `ProposalReplay
