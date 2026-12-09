module

/-!
# `CheckDeclsTest.Good`

Declarations the declaration check must pass.

Adapted from EthLib, `scripts/CheckDeclsTest/Good.lean` at commit `bb6dfe5`, dedicated to the public domain under CC0 1.0.
-/

@[expose] public section

namespace CheckDeclsTest.Good

/-- A plain definition. -/
def double (n : Nat) : Nat := n + n

/-- A theorem the kernel checks. -/
theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  omega

/-- Structural recursion: it unfolds in the kernel. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

/-- A known answer the kernel decides. -/
theorem sumTo_three : sumTo 3 = 6 := by decide

/-- A fold over an array.
Lean core compiles `Array.foldl` with `@[implemented_by]`, but its definition unfolds, so it is not a finding. -/
def total (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

/-- A panic with a plain fallback.
Its message is built from `String` operations the kernel cannot unfold, but the message is not part of the value. -/
def checked (n : Nat) : Nat :=
  if n < 10 then n else panic! s!"too large: {n}"

/-- A recursive type with a derived `Repr`.
Its generated formatting functions must not produce declaration-check findings.
-/
inductive Nested where
  | leaf (n : Nat)
  | inside (index : Nat) (inner : Nested)
  deriving Repr

/-- A type with a parameter, an index and two constructors.
Lean v4.36.0 generates `Tagged.ctorIdx` and compiles it through the unsafe `Tagged.ctorIdx._impl`, which is not a finding. -/
inductive Tagged (α : Type) : Nat → Type where
  | zero : Tagged α 0
  | succ (n : Nat) (a : α) (rest : Tagged α n) : Tagged α (n + 1)

/-- Uses the generated constructor index of `Tagged`. -/
def Tagged.isZero {α : Type} {n : Nat} (t : Tagged α n) : Bool := t.ctorIdx == 0

set_option genCtorIdx false in
/-- An indexed type without a generated constructor index, for a hand-written copy of the generated pair. -/
inductive Copy (α : Type) : Nat → Type where
  | zero : Copy α 0
  | succ (n : Nat) (a : α) (rest : Copy α n) : Copy α (n + 1)

/-- The `_impl` that Lean v4.36.0 would generate for `Copy`, written by hand. -/
unsafe def Copy.ctorIdx._impl : {α : Type} → {n : Nat} → Copy α n → Nat :=
  fun {α} {n} x => @getObjTagNat (Copy α n) x

/-- The `ctorIdx` that Lean v4.36.0 would generate for `Copy`, written by hand.
It equals the generated pair, so it is exempt. Each pair of `Bad.lean` from `Spec` on changes one part of it. -/
@[implemented_by Copy.ctorIdx._impl] def Copy.ctorIdx : {α : Type} → {n : Nat} → Copy α n → Nat :=
  fun {α} {n} x => @Copy.casesOn α (fun _ _ => Nat) n x (nat_lit 0) (fun _ _ _ => nat_lit 1)

end CheckDeclsTest.Good
