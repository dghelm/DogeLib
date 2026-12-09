import Lake
open Lake DSL

/-! The optional Rust refinement package owns Aeneas and Mathlib dependencies. -/

require DogeLib from ".."
require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @ "0a8562fa5bf989a4ecfd7d89af51f6b70509142b" / "backends/lean"

package «dogelib-refinement» where

/-- The extracted Rust model and its complete-result refinement proof. -/
@[default_target]
lean_lib «Refinement» where
  requiresModuleSystem := true
  precompileModules := false
