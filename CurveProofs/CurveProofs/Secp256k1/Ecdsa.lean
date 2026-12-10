module

public import DogeLib.Cryptography.Secp256k1.Ecdsa
public import CurveProofs.Secp256k1.Order
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Proofs: ECDSA verification over secp256k1

- `verify` accepts exactly when the verification equation of SEC 1 v2 §4.1.4 holds in the group of the curve (`verify_iff`).
- A signature of the formula of SEC 1 v2 §4.1.3 verifies (`verify_sign`).
- A valid signature has `r` and `s` in `[1, n - 1]`.
- An invalid public key verifies nothing.
- `(r, s)` and `(r, n - s)` are valid together (`verify_neg_s`).
- Exactly one of `s` and `n - s` passes the low-s rule.

So the low-s rule keeps exactly one of the two signatures that every valid signature comes with.

`verify_sign` states the signature formula with scalar arithmetic and `Point.mul`.
DogeLib has no signing operation, and the theorem needs none.
It says nothing about how a signer chooses the nonce `k`.

No theorem here is about Core's `secp256k1_ecmult`, about the compiled code or about unforgeability.

## Source

This file adapts `EthLib/Cryptography/Proofs/Secp256k1/Ecdsa.lean` from EthLib, commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, under CC0 1.0.
The adaptation changes the namespace and the imports.
The digest type is `DogeLib.Hash256` instead of `Vector UInt8 32`, as in the specification of `verify`.
The statements have no other change, and the proofs are unchanged.
The module comment names no Ethereum rule.

The section *The verification equation* is new in DogeLib.
It has `SatisfiesEquation`, `toZMod_eq_natCast`, `toZMod_ofNat`, `toPoint_verify` and `verify_iff` (design record 0016, section 6.4).
-/

@[expose] public section

namespace DogeLib.Cryptography.Secp256k1

namespace Ecdsa

open Point

/-- The point the verifier rebuilds, in the group: `u1 G + u2 Q`. -/
theorem toPoint_rebuilt (u1 u2 : Fn) {q : Point} (hq : q.isOnCurve = true) :
    toPoint (mul u1 generator + mul u2 q) = Fn.toZMod u1 • toPoint generator + Fn.toZMod u2 • toPoint q := by
  rw [toPoint_add (isOnCurve_mul _ isOnCurve_generator) (isOnCurve_mul _ hq), toPoint_mul' _ isOnCurve_generator,
    toPoint_mul' _ hq]

/-- A valid signature has `r` and `s` in `[1, n - 1]`. -/
theorem verify_range {q : Point} {hash : Hash256} {r s : Nat} (h : verify q hash r s = true) :
    (0 < r ∧ r < Fn.modulus) ∧ (0 < s ∧ s < Fn.modulus) := by
  unfold verify at h
  split at h
  · split at h
    · exact ⟨by assumption, by assumption⟩
    · cases h
  · cases h

/-- The point at infinity is no public key, and verifies nothing. -/
theorem verify_infinity (hash : Hash256) (r s : Nat) : verify .infinity hash r s = false := by
  unfold verify
  split
  · split
    · simp
    · rfl
  · rfl

/-- A point off the curve is no public key, and verifies nothing. -/
theorem verify_of_not_isOnCurve {q : Point} (hq : q.isOnCurve = false) (hash : Hash256) (r s : Nat) :
    verify q hash r s = false := by
  unfold verify
  split
  · split
    · simp [hq]
    · rfl
  · rfl

/-- A product `k^(-1) a` that is not zero has a nonzero `k`, since the inverse of zero is zero. -/
theorem ne_zero_of_inv_mul_ne_zero {k a : Fn} (h : k.inv * a ≠ 0) : k ≠ 0 := by
  rintro rfl
  apply h
  apply Fn.toZMod.injective
  rw [map_mul, Fn.toZMod_inv, map_zero, inv_zero, zero_mul]

/-- Completeness: a signature made by the signing operation of SEC 1 v2 §4.1.3 verifies.

The signer has a nonzero private key `d` and the nonce `k`.

`R = k G` has coordinate `x`, `r = x mod n`, and `s = k^(-1) (e + r d)`.

Neither `r` nor `s` is zero. -/
theorem verify_sign (d k : Fn) (hash : Hash256) (hd : d ≠ 0) {x y : Fp}
    (hR : mul k generator = .affine x y) (hr : x.val % Fn.modulus ≠ 0)
    (hs : k.inv * (Fin.ofNat _ (hashToInt hash) + Fin.ofNat _ (x.val % Fn.modulus) * d) ≠ 0) :
    verify (mul d generator) hash (x.val % Fn.modulus)
      (k.inv * (Fin.ofNat _ (hashToInt hash) + Fin.ofNat _ (x.val % Fn.modulus) * d)).val = true := by
  set sig := k.inv * (Fin.ofNat _ (hashToInt hash) + Fin.ofNat _ (x.val % Fn.modulus) * d) with hsig
  have hk : k ≠ 0 := ne_zero_of_inv_mul_ne_zero hs
  have hrr : 0 < x.val % Fn.modulus ∧ x.val % Fn.modulus < Fn.modulus :=
    ⟨Nat.pos_of_ne_zero hr, Nat.mod_lt _ (by decide)⟩
  have hss : 0 < sig.val ∧ sig.val < Fn.modulus := ⟨Nat.pos_of_ne_zero (fun h => hs (Fin.ext h)), sig.isLt⟩
  have hG := isOnCurve_generator
  -- The key `d G` is valid: `d != 0` and `G` has order `n`.
  have hQ : mul d generator ≠ .infinity ∧ (mul d generator).isOnCurve = true := by
    refine ⟨fun h => ?_, isOnCurve_mul d hG⟩
    have h0 := congrArg toPoint h
    rw [toPoint_mul' d hG, toPoint_infinity, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hd (Fn.toZMod.injective (h0.trans (map_zero _).symm))
    · exact toPoint_generator_ne_zero h0
  rw [verify, dite_eq_left hrr, dite_eq_left hss, ite_eq_left hQ]
  dsimp only
  rw [mulAdd_eq _ _ hG hQ.2]
  -- The verifier rebuilds `R`: `u1 G + u2 (d G) = s^(-1) (e + r d) G = k G`.
  have hrebuilt : toPoint (mul (Fin.ofNat _ (hashToInt hash) * Fn.inv ⟨sig.val, hss.2⟩) generator
      + mul ((⟨x.val % Fn.modulus, hrr.2⟩ : Fn) * Fn.inv ⟨sig.val, hss.2⟩) (mul d generator)) = toPoint (.affine x y) := by
    rw [toPoint_rebuilt _ _ hQ.2, toPoint_mul' d hG, ← hR, toPoint_mul' k hG, smul_smul, ← add_smul]
    refine congrArg (· • toPoint generator) ?_
    have hk' : Fn.toZMod k ≠ 0 := fun h => hk (Fn.toZMod.injective (h.trans (map_zero _).symm))
    have hs' : Fn.toZMod sig ≠ 0 := fun h => hs (Fn.toZMod.injective (h.trans (map_zero _).symm))
    have hr' : ((⟨x.val % Fn.modulus, hrr.2⟩ : Fn) : Fn) = Fin.ofNat _ (x.val % Fn.modulus) :=
      Fin.ext (Nat.mod_eq_of_lt hrr.2).symm
    have hsig' : Fn.toZMod sig = (Fn.toZMod k)⁻¹ * (Fn.toZMod (Fin.ofNat _ (hashToInt hash))
        + Fn.toZMod (Fin.ofNat _ (x.val % Fn.modulus)) * Fn.toZMod d) := by
      rw [hsig, map_mul, Fn.toZMod_inv, map_add, map_mul]
    rw [Fin.eta sig hss.2, hr', map_mul, map_mul, Fn.toZMod_inv]
    rw [hsig'] at hs' ⊢
    have he : Fn.toZMod (Fin.ofNat _ (hashToInt hash)) + Fn.toZMod (Fin.ofNat _ (x.val % Fn.modulus)) * Fn.toZMod d ≠ 0 :=
      fun h => hs' (by rw [h, mul_zero])
    field_simp
  split
  · rename_i heq
    rw [heq, toPoint_infinity] at hrebuilt
    exact absurd ((toPoint_eq_zero (isOnCurve_mul k hG)).mp (hR ▸ hrebuilt.symm)) (by rw [hR]; simp)
  · rename_i x' y' heq
    rw [heq] at hrebuilt
    have := (toPoint_inj (heq ▸ isOnCurve_add (isOnCurve_mul _ hG) (isOnCurve_mul _ hQ.2))
      (hR ▸ isOnCurve_mul k hG)).mp hrebuilt
    cases this
    simp

/-- `(r, s)` and `(r, n - s)` are valid together: `n - s` rebuilds `-R`, which has the same `x`. -/
theorem verify_neg_s (q : Point) (hash : Hash256) (r : Nat) {s : Nat} (hs : 0 < s ∧ s < Fn.modulus) :
    verify q hash r (Fn.modulus - s) = verify q hash r s := by
  have hs' : 0 < Fn.modulus - s ∧ Fn.modulus - s < Fn.modulus := by omega
  by_cases hr : 0 < r ∧ r < Fn.modulus
  · by_cases hq : q ≠ .infinity ∧ q.isOnCurve = true
    · rw [verify, verify, dite_eq_left hr, dite_eq_left hr, dite_eq_left hs, dite_eq_left hs', ite_eq_left hq,
        ite_eq_left hq]
      dsimp only
      rw [mulAdd_eq _ _ isOnCurve_generator hq.2, mulAdd_eq _ _ isOnCurve_generator hq.2]
      -- `n - s` is `-s` mod `n`, so `u1`, `u2` and the rebuilt point change sign.
      have hneg : (⟨Fn.modulus - s, hs'.2⟩ : Fn) = -⟨s, hs.2⟩ := Fin.ext (by simp only [Fin.neg_def]; exact (Nat.mod_eq_of_lt hs'.2).symm)
      rw [hneg]
      have hG := isOnCurve_generator
      generalize hR : mul (Fin.ofNat _ (hashToInt hash) * Fn.inv ⟨s, hs.2⟩) generator
        + mul ((⟨r, hr.2⟩ : Fn) * Fn.inv ⟨s, hs.2⟩) q = R
      have hRc : R.isOnCurve = true := hR ▸ isOnCurve_add (isOnCurve_mul _ hG) (isOnCurve_mul _ hq.2)
      have hR' : mul (Fin.ofNat _ (hashToInt hash) * Fn.inv (-⟨s, hs.2⟩)) generator
          + mul ((⟨r, hr.2⟩ : Fn) * Fn.inv (-⟨s, hs.2⟩)) q = -R := by
        apply (toPoint_inj (isOnCurve_add (isOnCurve_mul _ hG) (isOnCurve_mul _ hq.2)) (isOnCurve_neg hRc)).mp
        rw [toPoint_neg hRc, ← hR, toPoint_rebuilt _ _ hq.2, toPoint_rebuilt _ _ hq.2]
        simp only [map_mul, Fn.toZMod_inv, Fn.toZMod_neg, inv_neg, mul_neg, neg_smul, neg_add]
      rw [hR']
      cases R <;> rfl
    · have hq' : q = .infinity ∨ q.isOnCurve = false := by
        by_cases h : q = .infinity
        · exact Or.inl h
        · exact Or.inr (by simpa [h] using hq)
      rcases hq' with rfl | hq'
      · rw [verify_infinity, verify_infinity]
      · rw [verify_of_not_isOnCurve hq', verify_of_not_isOnCurve hq']
  · simp only [verify, dite_eq_right hr]

/-- Exactly one of `s` and `n - s` passes the low-s rule, since `n` is odd.

It holds for every `s`: `n - s` is `0` when `s >= n`, and `0` is low while `s` is not. -/
theorem isLowS_neg (s : Nat) : isLowS (Fn.modulus - s) = !isLowS s := by
  have hodd : Fn.modulus % 2 = 1 := by decide
  simp only [isLowS]
  by_cases h : s ≤ Fn.modulus / 2
  · simp [h]
    omega
  · simp [h]
    omega

/-! ## The verification equation -/

/--
The verification equation of SEC 1 v2 §4.1.4 for the key `q`, the digest `hash` and the scalars `r` and `s`, in the group of the curve.

- `r` and `s` are in `[1, n - 1]`.
- `q` is on the curve and is not the point at infinity.
- Some affine point `(x, y)` of the curve is `(e / s) G + (r / s) Q` in the group, and `x mod n = r`.

`e` is the digest as a number, and `e`, `r` and `s` act as elements of the field `ZMod n`.
The statement has no `Fn.inv`, no `Point.mulAdd` and no Jacobian form.
A sum at infinity is no affine point, so the statement is then false.
-/
def SatisfiesEquation (q : Point) (hash : Hash256) (r s : Nat) : Prop :=
  (0 < r ∧ r < Fn.modulus) ∧ (0 < s ∧ s < Fn.modulus) ∧ q ≠ .infinity ∧ q.isOnCurve = true ∧
    ∃ x y : Fp, (affine x y).isOnCurve = true ∧
      toPoint (affine x y) =
        ((hashToInt hash : ZMod Fn.modulus) * (s : ZMod Fn.modulus)⁻¹) • toPoint generator +
          ((r : ZMod Fn.modulus) * (s : ZMod Fn.modulus)⁻¹) • toPoint q ∧
      x.val % Fn.modulus = r

/-- An element of `Fn` is the cast of its value to `ZMod n`. -/
theorem toZMod_eq_natCast (a : Fn) : Fn.toZMod a = (a.val : ZMod Fn.modulus) :=
  (ZMod.natCast_zmod_val (Fn.toZMod a)).symm

/-- A number reduced mod `n` is its cast to `ZMod n`. -/
theorem toZMod_ofNat (k : Nat) : Fn.toZMod (Fin.ofNat _ k) = (k : ZMod Fn.modulus) := by
  rw [toZMod_eq_natCast, Fin.val_ofNat, ZMod.natCast_mod]

/--
The point that `verify` rebuilds, in the group.
For `0 < r < n`, `0 < s < n` and a key `q` on the curve, the element of `mulAdd (e * s⁻¹) G (r * s⁻¹) q` is `(e / s) G + (r / s) Q`.
The left side has `Fn.inv` and the Jacobian chain of `Point.mulAdd`, and the right side has the field `ZMod n` and the group of the curve.
-/
theorem toPoint_verify (hash : Hash256) {r s : Nat} (hr : r < Fn.modulus) (hs : s < Fn.modulus)
    {q : Point} (hq : q.isOnCurve = true) :
    toPoint (mulAdd (Fin.ofNat _ (hashToInt hash) * Fn.inv ⟨s, hs⟩) generator
        ((⟨r, hr⟩ : Fn) * Fn.inv ⟨s, hs⟩) q) =
      ((hashToInt hash : ZMod Fn.modulus) * (s : ZMod Fn.modulus)⁻¹) • toPoint generator +
        ((r : ZMod Fn.modulus) * (s : ZMod Fn.modulus)⁻¹) • toPoint q := by
  rw [mulAdd_eq _ _ isOnCurve_generator hq, toPoint_rebuilt _ _ hq]
  simp only [map_mul, Fn.toZMod_inv, toZMod_ofNat, toZMod_eq_natCast (⟨s, hs⟩ : Fn),
    toZMod_eq_natCast (⟨r, hr⟩ : Fn)]

/--
`verify` accepts exactly when the verification equation holds in the group of the curve (design record 0016, section 6.4).

The theorem holds for every point `q`, every digest and all natural numbers `r` and `s`.
Outside the ranges of `r` and `s`, for the key at infinity and for a key off the curve, both sides are false.
When `(e / s) G + (r / s) Q` is the point at infinity, both sides are false.

The proof uses the inverse of `Fn.inv`, the group law of the Jacobian chain of `Point.mulAdd`, and the order `n` of the group.
The theorem says nothing about Core's `secp256k1_ecmult` or about the compiled code.
-/
@[theorem_tag property]
theorem verify_iff (q : Point) (hash : Hash256) (r s : Nat) :
    verify q hash r s = true ↔ SatisfiesEquation q hash r s := by
  unfold verify SatisfiesEquation
  by_cases hr : 0 < r ∧ r < Fn.modulus
  · by_cases hs : 0 < s ∧ s < Fn.modulus
    · by_cases hq : q ≠ .infinity ∧ q.isOnCurve = true
      · simp only [hr, hs, hq, dite_true, ite_true, true_and, and_self, ne_eq, not_false_eq_true]
        have hp := toPoint_verify hash hr.2 hs.2 hq.2
        have hc := isOnCurve_mulAdd (Fin.ofNat _ (hashToInt hash) * Fn.inv ⟨s, hs.2⟩)
          ((⟨r, hr.2⟩ : Fn) * Fn.inv ⟨s, hs.2⟩) isOnCurve_generator hq.2
        generalize mulAdd (Fin.ofNat _ (hashToInt hash) * Fn.inv ⟨s, hs.2⟩) generator
          ((⟨r, hr.2⟩ : Fn) * Fn.inv ⟨s, hs.2⟩) q = R at hp hc
        cases R with
        | infinity =>
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨x, y, hxy, he, _⟩
          rw [← hp, toPoint_infinity] at he
          exact absurd ((toPoint_eq_zero hxy).mp he) (by simp)
        | affine x y =>
          simp only [beq_iff_eq]
          constructor
          · intro h
            exact ⟨x, y, hc, hp, h⟩
          · rintro ⟨x', y', hxy, he, h⟩
            rw [← hp] at he
            cases (toPoint_inj hxy hc).mp he
            exact h
      · constructor
        · intro h
          simp [hr, hs, hq] at h
        · rintro ⟨_, _, h1, h2, _⟩
          exact absurd ⟨h1, h2⟩ hq
    · constructor
      · intro h
        simp [hr, hs] at h
      · rintro ⟨_, h, _⟩
        exact absurd h hs
  · constructor
    · intro h
      simp [hr] at h
    · rintro ⟨h, _⟩
      exact absurd h hr

end Ecdsa

end DogeLib.Cryptography.Secp256k1
