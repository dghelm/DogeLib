module

public import DogeLib.Script.CoreVerifier
public import CurveProofs.Secp256k1.Ecdsa
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# Proofs: `coreVerifier` and the verification equation

`coreVerify` checks the key, parses it, parses the signature, normalizes S and calls `Ecdsa.verify`.
`Ecdsa.verify_iff` states `Ecdsa.verify` by the verification equation in the group of the curve.
So `coreVerify` accepts exactly when its parsers accept and the equation holds for the parsed key, the parsed R and the normalized S.

The theorems are statements about the Lean definitions (design record 0016, section 6.4).
They do not say that `coreVerifier` equals Core's `CPubKey::Verify`, and they model no code of libsecp256k1.
They keep each condition of `coreVerify`: the key encoding, the key parser, the nonempty signature, the lax DER parser and the S normalization.

This file is new in DogeLib. It has no source in EthLib.
-/

@[expose] public section

namespace DogeLib.Script

open DogeLib.Cryptography.Secp256k1

/--
`coreVerify` accepts exactly when these conditions hold:

- `isValidPubKey key` holds, and the signature is not empty.
- `parsePubKey key` gives a point `q`, and `parseDerLax sig` gives the scalars `r` and `s`.
- The verification equation `Ecdsa.SatisfiesEquation` holds for `q`, the digest, `r` and `normalizeS s`.

The theorem holds for all byte lists `sig` and `key` and every digest.
The equation is in the group of the curve, with `ZMod n` as the scalars.
The theorem is about the Lean definitions, not about Core's compiled verifier.
-/
@[theorem_tag property]
theorem coreVerify_iff (sig key : List UInt8) (digest : Hash256) :
    coreVerify sig key digest = true ↔
      isValidPubKey key = true ∧ sig ≠ [] ∧
        ∃ q r s, parsePubKey key = some q ∧ parseDerLax sig = some (r, s) ∧
          Ecdsa.SatisfiesEquation q digest r (normalizeS s) := by
  unfold coreVerify
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hv
      split at h
      · cases h
      · rename_i q hq
        split at h
        · cases h
        · rename_i hne
          split at h
          · cases h
          · rename_i r s hd
            exact ⟨by simpa using hv, by simpa using hne, q, r, s, hq, hd,
              (Ecdsa.verify_iff q digest r (normalizeS s)).mp h⟩
  · rintro ⟨hv, hne, q, r, s, hq, hd, he⟩
    simp [hv, hq, hd, hne, (Ecdsa.verify_iff q digest r (normalizeS s)).mpr he]

/-- `coreVerifier` returns `some true` exactly under the conditions of `coreVerify_iff`. It never returns `none`. -/
theorem coreVerifier_eq_some_true_iff (sig key : List UInt8) (digest : Hash256) :
    coreVerifier sig key digest = some true ↔
      isValidPubKey key = true ∧ sig ≠ [] ∧
        ∃ q r s, parsePubKey key = some q ∧ parseDerLax sig = some (r, s) ∧
          Ecdsa.SatisfiesEquation q digest r (normalizeS s) := by
  rw [← coreVerify_iff]
  simp [coreVerifier]

end DogeLib.Script
