module

public import CheckDeclsForeign

/-!
# `CheckDeclsTest.Bad`

One declaration for each finding the declaration check must report.

Adapted from EthLib, `scripts/CheckDeclsTest/Bad.lean` at commit `bb6dfe5`, dedicated to the public domain under CC0 1.0.
`usesCycle` and `usesLeft` are adapted from EthLib commit `1f13f422`, also under CC0 1.0.
-/

@[expose] public section

namespace CheckDeclsTest.Bad

/-- The kernel sees a `partial` definition as an opaque constant. -/
partial def spin (n : Nat) : Nat := spin (n + 1)

/-- An opaque constant. -/
opaque hidden : Nat

/-- An axiom declaration. -/
axiom assumed : 1 = 2

/-- A theorem that depends on an axiom declared in scope. -/
theorem usesAssumed : 1 = 2 := assumed

/-- An unfinished proof. -/
theorem unfinished : 2 = 3 := sorry

/-- A known answer the compiled code decides, not the kernel. -/
theorem native : 10 + 10 = 20 := by native_decide

/-- A theorem that uses `native`: reported through `native`, not again here. -/
theorem usesNative : 10 + 10 = 20 := native

/-- The code the compiler runs in place of `slow`. -/
def fastImpl (n : Nat) : Nat := n

/-- Compiled as `fastImpl`. -/
@[implemented_by fastImpl] def slow (n : Nat) : Nat := n

/-- Compiled as a C function. -/
@[extern "dogelib_check_decls_test"] def external (n : Nat) : Nat := n

/-- A function the compiler replaces. -/
def double (n : Nat) : Nat := n + n

/-- Its replacement. -/
def doubleFast (n : Nat) : Nat := 2 * n

/-- Makes the compiler run `doubleFast` wherever `double` appears. -/
@[csimp] theorem double_eq_doubleFast : @double = @doubleFast := by
  funext n
  simp only [double, doubleFast]
  omega

/-- `while` compiles to `Loop.forIn`, which Lean core defines with `partial`. -/
def countdown (n : Nat) : Nat := Id.run do
  let mut i := n
  while i > 0 do
    i := i - 1
  return i

/-- An unsafe definition. -/
unsafe def reinterpret (n : Nat) : Nat := unsafeCast n

/-- An inductive type that carries a dependency's axiom.
The type and its constructor each inherit the axiom from the other, so it is reported at the type. -/
inductive Carrier where
  | mk : CheckDeclsForeign.T → Carrier

/-- A theorem that uses a dependency's inductive type, whose constructor carries an axiom.
Its proof names no axiom, so only the walk through the type and its constructor finds it. -/
theorem usesCycle : Nonempty (CheckDeclsForeign.Cycle → CheckDeclsForeign.Cycle) := ⟨id⟩

/-- A theorem that uses one type of a dependency's mutual declaration.
The other type's constructor carries an axiom, and the kernel checked both types as one. -/
theorem usesLeft : Nonempty CheckDeclsForeign.Left := ⟨.a⟩

/-- A panic whose fallback is a dependency's opaque constant.
The kernel sees the fallback, `CheckDeclsForeign.hiddenNat`, so this cannot unfold. -/
def fallback : Nat := @panic Nat ⟨CheckDeclsForeign.hiddenNat⟩ "message"

/-- A panic whose fallback is built by a message function, from a dependency's opaque constant.
Only the outer message is a message; the fallback is a value, so it is followed. -/
def fallbackMessage : String :=
  @panic String ⟨mkPanicMessage "module" CheckDeclsForeign.hiddenNat 0 "text"⟩ "outer"

/-- An axiom named like a generated native axiom, with no declaration it belongs to. -/
axiom Phantom._native : False

/-- An unsafe definition named like a compiler auxiliary, with no `partial` parent. -/
unsafe def Ghost._unsafe_rec (n : Nat) : Nat := unsafeCast n

/-! Pairs named like the constructor index that Lean v4.36.0 generates, which are not that pair.
Each one must give both findings, or the `implemented_by` finding. -/

/-- A type that is not inductive. -/
def NotInductive : Type := Nat

/-- Reads the runtime tag of a value of a type that is not inductive. -/
unsafe def NotInductive.ctorIdx._impl (x : NotInductive) : Nat := getObjTagNat x

/-- Named like a generated constructor index, for a type that is not inductive. -/
@[implemented_by NotInductive.ctorIdx._impl] def NotInductive.ctorIdx (_ : NotInductive) : Nat := 0

set_option genCtorIdx false in
/-- An inductive type without a generated constructor index. -/
inductive Swapped where
  | a
  | b

/-- Reads the runtime tag, as the generated constant does. -/
unsafe def Swapped.ctorIdx._impl (x : Swapped) : Nat := getObjTagNat x

/-- A hand-written index that gives each constructor the index of the other. -/
@[implemented_by Swapped.ctorIdx._impl] def Swapped.ctorIdx (x : Swapped) : Nat :=
  Swapped.casesOn (motive := fun _ => Nat) x (nat_lit 1) (nat_lit 0)

set_option genCtorIdx false in
/-- An inductive type without a generated constructor index. -/
inductive Constant where
  | a
  | b

/-- Returns 0 for every value, where the generated constant reads the runtime tag. -/
unsafe def Constant.ctorIdx._impl (_ : Constant) : Nat := 0

/-- The index in the generated form, compiled as a constant that does not read the tag. -/
@[implemented_by Constant.ctorIdx._impl] def Constant.ctorIdx (x : Constant) : Nat :=
  Constant.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1)

set_option genCtorIdx false in
/-- An inductive type without a generated constructor index. -/
inductive Retarget where
  | a
  | b

/-- The generated form of `_impl`, which the attribute below does not name. -/
unsafe def Retarget.ctorIdx._impl (x : Retarget) : Nat := getObjTagNat x

/-- Another unsafe function with the same body, in the place of `_impl`. -/
unsafe def Retarget.fast (x : Retarget) : Nat := getObjTagNat x

/-- The index in the generated form, compiled as another constant than `Retarget.ctorIdx._impl`. -/
@[implemented_by Retarget.fast] def Retarget.ctorIdx (x : Retarget) : Nat :=
  Retarget.casesOn (motive := fun _ => Nat) x (nat_lit 0) (nat_lit 1)

set_option genCtorIdx false in
/-- A structure with one field, which the compiler represents as that field. -/
structure Single where
  n : Nat

/-- The generated form of `_impl`, which Lean never generates for a type with one constructor.
It reads the tag of the field, not the index 0. -/
unsafe def Single.ctorIdx._impl (x : Single) : Nat := getObjTagNat x

/-- The index in the generated form, compiled through `_impl`. -/
@[implemented_by Single.ctorIdx._impl] def Single.ctorIdx (x : Single) : Nat :=
  Single.casesOn (motive := fun _ => Nat) x (fun _ => nat_lit 0)

end CheckDeclsTest.Bad
