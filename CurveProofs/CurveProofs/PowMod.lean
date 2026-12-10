module

public import Mathlib.Data.ZMod.Basic

/-!
# Proofs: modular exponentiation that the kernel can evaluate

`powModAux fuel m b e` is `b ^ e % m`, for `e < 2 ^ fuel`.
It computes by square and multiply, with a recursion on `fuel`.
Every step is an operation on `Nat`, which the kernel evaluates with its arbitrary-precision arithmetic.
So `decide` can evaluate it for an exponent of several hundred bits.

`natCast_pow_eq_one_iff` and `natCast_pow_div_ne_one` turn such a computation into a fact about `ZMod m`.
The facts are `(b : ZMod m) ^ e = 1` and its negation, which a Lucas primality certificate needs (`lucas_primality`).
## Source

This file adapts `EthLib/Cryptography/Proofs/PowMod.lean` from EthLib, commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, under CC0 1.0.
The adaptation changes the namespace and rewrites the documentation.
The definition, the statements and the proofs are unchanged.
-/

@[expose] public section

namespace DogeLib.Cryptography.PowMod

/--
Modular square and multiply: `powModAux fuel m b e` is `b ^ e % m` when `e < 2 ^ fuel`.
The recursion is structural on `fuel`, which keeps the kernel's reduction shallow.
-/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, m, _, _ => 1 % m
  | fuel+1, m, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then powModAux fuel m (b * b % m) (e / 2) * b % m
    else powModAux fuel m (b * b % m) (e / 2)

/-- For `e < 2 ^ fuel`, `powModAux fuel m b e` is `b ^ e % m`. -/
theorem powModAux_eq (fuel m b e : Nat) (he : e < 2 ^ fuel) :
    powModAux fuel m b e = b ^ e % m := by
  induction fuel generalizing b e with
  | zero =>
    have h1 : e < 1 := by simpa using he
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | succ fuel ih =>
    by_cases h0 : e = 0
    · subst h0; simp [powModAux]
    · have h2 : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he; omega
      have hrec := ih (b * b % m) (e / 2) h2
      by_cases h1 : e % 2 = 1
      · rw [powModAux, ite_eq_right h0, ite_eq_left h1, hrec, ← Nat.pow_mod, ← Nat.pow_two,
            ← Nat.pow_mul, Nat.mod_mul_mod, ← Nat.pow_succ,
            show (2 * (e / 2)).succ = e by omega]
      · rw [powModAux, ite_eq_right h0, ite_eq_right h1, hrec, ← Nat.pow_mod, ← Nat.pow_two,
            ← Nat.pow_mul, show 2 * (e / 2) = e by omega]

/-- `(b : ZMod m) ^ e = 1` is decided by one `powModAux` computation. -/
theorem natCast_pow_eq_one_iff (m fuel b e : Nat) (he : e < 2 ^ fuel) :
    ((b : ZMod m) ^ e = 1) ↔ powModAux fuel m b e = 1 % m := by
  rw [powModAux_eq fuel m b e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m),
      ZMod.natCast_eq_natCast_iff]
  exact Iff.rfl

/--
The `≠ 1` half of a Lucas certificate.
One `powModAux` computation refutes `(b : ZMod m) ^ ((m - 1) / q) = 1`.
-/
theorem natCast_pow_div_ne_one (m fuel b q : Nat) (hm : m - 1 < 2 ^ fuel)
    (hne : powModAux fuel m b ((m - 1) / q) ≠ 1 % m) :
    ((b : ZMod m) ^ ((m - 1) / q)) ≠ 1 := fun h =>
  hne ((natCast_pow_eq_one_iff m fuel b _
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)).mp h)

end DogeLib.Cryptography.PowMod
