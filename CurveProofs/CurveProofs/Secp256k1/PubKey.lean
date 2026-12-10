module

public import DogeLib.Cryptography.Secp256k1.PubKey
public import CurveProofs.Secp256k1.Order

/-!
# Proofs: `decompress` finds every point of the curve

`decompress x odd` takes a square root of `x^3 + 7` with `Fp.sqrt`, and it chooses the root with the parity `odd`.
`Fp.sqrt` succeeds exactly on the squares (`Fp.sqrt_eq_none_iff`), because `p = 3 mod 4`.

- `decompress_eq_none_iff`: `decompress` fails exactly when `x^3 + 7` has no square root in `ZMod p`.
- `decompress_of_isOnCurve`: for every affine point `(x, y)` of the curve, `decompress x` with the parity of `y` gives that point.

So the compressed form of a point of the curve always decompresses to that point (design record 0016, stage 5).
`decompress_valid` of the baseline library gives the other direction: a result of `decompress` is on the curve.

The theorems are about the Lean definitions.
They do not say that `decompress` equals Core's `secp256k1_ge_set_xo_var`.

This file is new in DogeLib. It has no source in EthLib, whose decoder is another definition.
-/

@[expose] public section

namespace DogeLib.Cryptography.Secp256k1

open Point

/-- The value of `x^3 + b` in `ZMod p` is the cube of the value of `x`, plus 7. -/
theorem toZMod_cube_add_b (x : Fp) :
    Fp.toZMod (x * x * x + b) = Fp.toZMod x * Fp.toZMod x * Fp.toZMod x + 7 := by
  rw [map_add, map_mul, map_mul]
  rfl

/--
`decompress x odd` is `none` exactly when `x^3 + 7` has no square root in `ZMod p`.
The theorem holds for every `x` of `Fp` and both parities.
-/
theorem decompress_eq_none_iff (x : Fp) (odd : Bool) :
    decompress x odd = none ↔
      ∀ y : ZMod Fp.modulus, y * y ≠ Fp.toZMod x * Fp.toZMod x * Fp.toZMod x + 7 := by
  rw [← toZMod_cube_add_b, ← Fp.sqrt_eq_none_iff]
  unfold decompress
  cases Fp.sqrt (x * x * x + b) <;> simp

/--
Completeness of `decompress`: for every affine point `(x, y)` of the curve, `decompress x` with the parity of `y` gives `(x, y)`.
So no point of the curve is lost by its compressed form.
-/
theorem decompress_of_isOnCurve {x y : Fp} (h : (affine x y).isOnCurve = true) :
    decompress x (y.val % 2 == 1) = some (affine x y) := by
  have hy : Fp.toZMod y * Fp.toZMod y = Fp.toZMod (x * x * x + b) := by
    rw [toZMod_cube_add_b]
    exact (isOnCurve_affine x y).mp h
  obtain ⟨c, hc⟩ := Fp.sqrt_isSome hy
  have hcc := Fp.sqrt_mul_self hc
  unfold decompress
  rw [hc]
  simp only [Option.some.injEq, Point.affine.injEq, true_and]
  rcases Fp.eq_or_eq_neg_of_mul_self (c := Fp.toZMod y) (d := Fp.toZMod c) (hcc.trans hy.symm) with e | e
  · have : c = y := Fp.toZMod.injective e
    subst this
    simp
  · have hcy : c = -y := Fp.toZMod.injective (by rw [e, Fp.toZMod_neg])
    subst hcy
    by_cases h0 : y = 0
    · subst h0
      simp
    · have hp := val_neg_mod_two (y := Fp.toZMod y)
        (fun h => h0 (Fp.toZMod.injective (h.trans (map_zero _).symm)))
      have hv : (-y : Fp).val % 2 ≠ y.val % 2 := hp
      have hd : (((-y : Fp).val % 2 == 1) != (y.val % 2 == 1)) = true := by
        have h1 := Nat.mod_two_eq_zero_or_one (-y : Fp).val
        have h2 := Nat.mod_two_eq_zero_or_one y.val
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
      rw [ite_eq_left hd, neg_neg]

end DogeLib.Cryptography.Secp256k1
