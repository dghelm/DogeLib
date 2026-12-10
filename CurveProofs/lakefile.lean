import Lake
open Lake DSL

/-!
The optional package of verifier arithmetic proofs (design record 0016).

It requires DogeLib and Mathlib, and not Aeneas.
The Mathlib revision is the one of `Refinement/lake-manifest.json`, and CI requires that the two manifests agree.
No library of the root package imports this package.
-/

require DogeLib from ".."
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

package «dogelib-curve-proofs» where

/-- Proofs about the arithmetic of `Ecdsa.verify`, with Mathlib. Theorems produce no code. -/
@[default_target]
lean_lib «CurveProofs» where
  requiresModuleSystem := true
  precompileModules := false
