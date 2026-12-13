# Soundness: Cryptography

This file states what the cryptographic proofs of DogeLib establish, under which hypotheses, and what remains unproved.
See [SOUNDNESS.md](../../SOUNDNESS.md) for the trust model and Gaps A to D, and [docs/coverage/cryptography.md](../coverage/cryptography.md) for per-operation evidence.

- **Scope**: SHA-1, SHA-256, HMAC-SHA-256, PBKDF2-HMAC-SHA-256, RFC 7914 scrypt, Dogecoin's scrypt digest, double SHA-256, RIPEMD-160, Hash160, and secp256k1 ECDSA verification.
- **Specification modules**: `DogeLib.Cryptography.Hash.*`, `DogeLib.Cryptography.Secp256k1.*`, and `DogeLib.Script.CoreVerifier`.
- **Proof modules**: `DogeLib.Cryptography.Proofs.*` and `DogeLib.Script.Proofs.CoreVerifier`.
- **Key boundaries**: No theorem states collision resistance, preimage resistance, unforgeability, or constant-time behavior (A3, A4).
  Group-law arithmetic in `secp256k1` and source correspondence to pinned Core remain A1 claims.

## SHA-1

`Sha1.hash_eq_spec` equates `Sha1.hash` with `Sha1.Spec.hash` for every whole-byte message with `message.size < 2 ^ 61`.
`Sha1.hash_size` gives twenty output bytes for every message.
The definition is total beyond that bound, where its encoded bit length wraps modulo 2^64.
The theorem makes no FIPS compatibility claim on those longer messages.
`hash_eq_spec` depends on `propext`, `Classical.choice` and `Quot.sound`, by `#print axioms` with Lean `v4.36.0`.
`hash_size` depends on `propext` and `Quot.sound`.

The model uses 32-bit bit vectors and five named working variables.
Its round function, constants, schedule recurrence, block recursion and digest restate FIPS 180-4 §6.1.2 separately from the executable SHA-1 definitions.
The executable code reuses SHA-256's padding, big-endian reader, Ch and Maj.
The model reuses SHA-256's independent padding and input-word model, because FIPS 180-4 §5.1.1 and §5.2.1 prescribe both for SHA-1.
`f_toBitVec` relates the reused Ch and Maj to independent bit-vector expressions.
A reader must still compare this model with FIPS and pinned Core's `CSHA1` (A1).

The Core source review covers the portable `Transform` body and its `Round`, `f1`, `f2`, `f3` and `left` helpers.
The ARMv8 and experimental AVX2 bodies are outside that source review.

`lake test` checks 65 short and 64 long NIST messages and 100 Monte Carlo checkpoints through compiled `Sha1.hash`.
The Monte Carlo procedure makes 100,000 hash calls, following SHAVS §6.4.
The same test checks Core's ten SHA-1 cases, including two million-byte messages.
[Fixture provenance](../../tests/cryptography/sha1/cavp/README.md) records the NIST files and checksums.
Core cases come from `sha1_testvectors` and `LongTestString` at the pinned revision.
These finite tests do not prove compiled-code equivalence to Core (B1).

SHA-1 has [broken collision resistance](https://csrc.nist.gov/News/2017/Research-Results-on-SHA-1-Collisions).
The functional equality theorem establishes no collision-resistance, preimage-resistance or other security property.
No cryptographic assumption enters the theorem.

## SHA-256

`hash_eq_spec` says that `hash` equals `Spec.hash` on every message shorter than 2^61 bytes.
`Spec.hash` restates FIPS 180-4 over 32-bit bit vectors, with separate padding, schedule, round and block definitions.
The model shares the round constants `K` with the executable code.
The theorem depends on `propext`, `Classical.choice` and `Quot.sound`, by `#print axioms` with Lean `v4.36.0`.

The theorem does not show that `Spec.hash` matches FIPS 180-4.
A reader checks that by comparing the model with the standard (A1).
`lake test` runs the 129 byte-oriented NIST CAVP vectors through the compiled `hash` (B1).
The vectors come from NIST, not from the code under test, and `tests/cryptography/sha256/cavp/README.md` records their provenance.
They test the compiled code only on those inputs.

The SHA-256 module has two forms of the hash, and the proof proves each equal to the model.
The vector form adapts EthLib at commit `6a93711`, and SHA-1 reuses its padding and its word reads.
The form that the kernel evaluates adapts EthLib at commit `d59f0e3a`, and `hash` runs it.
`hash_abc` and `hash_twoBlocks` check two FIPS 180-2 examples on `hash` by kernel evaluation.

## HMAC-SHA-256

`Hmac.hmac_eq_spec` equates the executable with a separate list model for every byte-array key and message.
The model adapts verified-garbage's `Spec/Hmac.lean` at the pin, under BSD-3-Clause, and retains its bit-vector byte representation.
Its hash is a parameter, instantiated with DogeLib's executable SHA-256 through byte conversions.
`fromBytes_toBytes` and `toBytes_fromBytes` prove both conversion round trips.
The executable and structural lemmas adapt EthLib's HMAC files at the pin.
The existing DogeLib SHA-256 API requires no algorithm changes to those files.

`Hmac.hmac_eq_fips` replaces the executable hash with the FIPS 180-4 model.
Its hypotheses require `key.size < 2^61` and `64 + message.size < 2^61`.
The inner hash input has `64 + message.size` bytes, and the outer input has 96 bytes.
A key longer than 64 bytes is hashed before zero padding.
The bound on the key admits that hash input.
Both theorems state algorithm equalities, with no cryptographic assumption or security conclusion.

`hmac_eq_spec` and the conversion round trips depend on `propext` and `Quot.sound`.
`hmac_eq_fips` also depends on `Classical.choice`, by `#print axioms` on Lean `v4.36.0`.

A reader must compare the list model with RFC 2104 §2 and FIPS 198-1 §4 (A1).
The Lean compiler, C compiler and runtime remain trusted (B1), including Lean core's byte-array operations (B2).
`lake test` compares the compiled executable with all seven RFC 4231 HMAC-SHA-256 cases.
Case 5 fixes only the first 16 bytes, and cases 6 and 7 exercise 131-byte keys.
No theorem or test here establishes agreement with compiled Core or constant-time behaviour (A3).

## PBKDF2-HMAC-SHA-256

`Pbkdf2.pbkdf2_eq_spec` equates the executable with the separate list model for every password, salt, natural iteration count and output length.
The equality includes `none` above `(2^32 - 1) * 32` output bytes.
Zero iterations uses `U₁`, and zero output bytes returns an empty result.
Those cases extend RFC 8018 §5.2, which requires positive iterations and output length.
For a positive block size, here 32, and an admitted output length, `nb_lt` bounds the number of blocks below 2^32.
Thus the four-byte block indices do not wrap during derivation.

The model adapts verified-garbage's `Spec/Pbkdf2.lean` at the pin, under BSD-3-Clause, with its list and bit-vector representation unchanged.
The generic block lemmas adapt `Proof/Pbkdf2/Whole/Common.lean` at the same pin.
`Spec.iterate_congr` adapts `Proof/Pbkdf2/Memory.lean` at that pin.
The HMAC instance uses executable SHA-256, as `Hmac.hmac_eq_spec` does.

`pbkdf2_eq_fips` replaces that hash with the FIPS 180-4 model under `password.size < 2^61` and `64 + salt.size + 4 < 2^61`.
Those bounds admit the long-key hash and the first inner hash with salt and four counter bytes.
Every later HMAC message has 32 bytes, and each outer hash input has 96 bytes.
The corollary covers all natural counts and lengths, including rejection and both zero extensions.
It assumes no cryptographic property and proves no security claim.

`pbkdf2_eq_spec`, `pbkdf2_eq_fips` and `block_eq_fips` depend on `propext`, `Classical.choice` and `Quot.sound`.
`iterate_eq_spec`, `blocks_eq_spec`, `Spec.iterate_congr` and `nb_lt` depend on `propext` and `Quot.sound`, by `#print axioms` on Lean `v4.36.0`.
A reader must compare the list model with RFC 8018 §5.2 (A1).
The Lean compiler, C compiler, runtime and Lean core byte-array operations remain trusted (B1, B2).
The executable uses whole-message HMAC and makes no constant-time or resource-bound claim (A3).
No runtime substitution or trust-policy exception is added.

`lake test` compares both complete 64-byte RFC 7914 §11 outputs through compiled code, including the 80,000-iteration case.
It also checks prefixes of the first vector and the zero-count, empty-output and oversized-output branches.
The RFC errata search, read on 2026-11-06, has no correction to those vectors.
No theorem or test here establishes agreement with compiled Core.

Core's `PBKDF2_SHA256` counts iterations in `uint64_t` with the loop test `j <= c` (D61, line 100), so its loop does not end at `c = 2^64 - 1` with a positive output length.
With a zero output length, Core's outer loop at line 88 runs no iteration.
A correspondence with Core can therefore cover only `c < 2^64 - 1` or a zero output length, and Core's scrypt digest uses `c = 1`.

## Scrypt RFC 7914 model

`Cryptography.Hash.Scrypt.Spec` adapts verified-garbage's `Spec/Scrypt.lean` at the pin, under BSD-3-Clause.
It retains lists of `BitVec 8`, 32-bit words, and the quadratic ROMix reference fill.
The PBKDF2 model uses DogeLib's executable SHA-256 through HMAC.
The general scrypt definition has no FIPS-based equality theorem.
`Pbkdf2.pbkdf2_eq_fips` remains a separate result with password and salt bounds.
For Dogecoin's parameters, `powHash_eq_fips` states the digest with the FIPS 180-4 model, as the [next subsection](#dogecoins-scrypt-digest) describes.

`blockMix_eq` expresses the output as the even-indexed `Y` blocks followed by the odd-indexed blocks, for every byte list and natural block parameter.
`serialize_length`, `salsa_length` and `yAt_length` give 64-byte outputs.
`blockMix_length` and `repeat_blockMix_length` preserve `128 * r` bytes under that input-length hypothesis.
These structural lemmas adapt VG's `Proof/Scrypt/BlockMix.lean` and the length lemmas of `Proof/Scrypt/RoMix.lean`.
They do not prove agreement with the RFC or Core (A1).

`fillLoop_eq` relates sequential array fill to the reference list of iterates, for every step function, count, initial state and initial array.
It equates both the stored states and the final state.
`fill_eq_spec` specializes it to BlockMix and an empty array.
The generic theorem applies to an implementation that stores whole states as array elements.
It provides no flattening theorem for a flat word array or commutation theorem for a conversion between state types.
Each of these two theorems, `blockMix_eq`, and the five length lemmas above depends on `propext` and `Quot.sound`, by `#print axioms`.

The component operations are total outside their RFC length domains.
Word reads supply zero for missing bytes, XOR truncates, and natural subtraction saturates at zero.
The top-level `scrypt` checks the published parameter bounds and delegates the output upper bound to PBKDF2.
The [errata review](../../tests/cryptography/scrypt/README.md#errata) records the retained parameter bound and Integerify interpretation (A1).
The model introduces no cryptographic hypothesis and makes no side-channel or resource-bound claim (A3).

The compiled known answers compare complete RFC 7914 outputs for Salsa20/8, BlockMix, ROMix and the `N = 16` scrypt case.
The [test cost report](../../tests/cryptography/scrypt/README.md#test-cost) distinguishes those passes from timed-out optional cases.
These comparisons rely on the compiler and runtime (B1), and are not kernel digest proofs (C2).
This model has no Core comparison or full header proof-of-work claim.
The [next subsection](#dogecoins-scrypt-digest) relates Dogecoin's executable to it.

## Dogecoin's scrypt digest

`Scrypt.scrypt_1024_1_1_256` follows Core's `scrypt_1024_1_1_256_sp_generic` and `xor_salsa8` (D61, lines 121–218).
Its input type, `Bytes 80`, admits exactly 80 bytes.
`powHash_eq_spec` runs `Spec.scrypt` on every such input, as password and salt, with N = 1024, r = 1, p = 1 and 32 output bytes.
It states that the model returns `some` of the executable's digest bytes.
The theorem has no hypothesis.
The model's HMAC uses DogeLib's executable SHA-256, as `Pbkdf2.pbkdf2_eq_spec` does.

`powHash_eq_fips` restates the digest with HMAC over the FIPS 180-4 SHA-256 model.
It writes scrypt out as its three steps for p = 1.
They are PBKDF2 to 128 bytes, scryptROMix with r = 1 and N = 1024, and PBKDF2 to 32 bytes.
It uses `Pbkdf2.pbkdf2_eq_fips` twice. The password has 80 bytes and the salts have 80 and 128 bytes, far below its bounds.
It does not restate `Spec.scrypt` with a second hash instance, so it adds no model definition.

The proof crosses the representation in these lemmas:

- `doubleRound_toBitVec`: the executable runs the 32 statements of each double round in Core's order.
  `step_comm` shows that two steps commute when neither writes a word that the other reads or writes.
  `columnsCore_eq` and `rowsCore_eq` sort Core's interleaved quarter-rounds into the RFC order of `Spec.doubleRound`.
  A reader compares the executable's statements with Core's text, but not Core's order with the RFC order.
- `xorSalsa8_toBitVec` and `blockMix_toModel`: `xor_salsa8(&X[0], &X[16])` and `xor_salsa8(&X[16], &X[0])` equal the model's `blockMix 1` under `toModel`, which serializes `X[0..31]` as little-endian words.
- `fill_flat`: the flat scratchpad `V` holds the words of the states that `fillLoop` stores whole, so `fillLoop_eq` gives the model's reference fill.
- `index_eq` and `integerify_toModel`: `32 * (X[16] & 1023)` in 32-bit arithmetic is 32 times Integerify of the model state modulo 1024.
- `flat_getElem!_lo` and `flat_getElem!_hi`: each `!` read of the scratchpad in the second loop is in bounds, so its default value is never used.
- `decode_toModel` and `encode_toBytes`: `le32dec` and `le32enc` convert between the 128 PBKDF2 bytes and the word state.
- `pbkdf2_some`: PBKDF2 with one iteration returns `some` for 128 and 32 output bytes, so the executable's `getD` defaults are never used.

`powHash_eq_spec` and `powHash_eq_fips` depend on `propext`, `Classical.choice` and `Quot.sound`, by `#print axioms` on Lean `v4.36.0`.
No theorem evaluates a scrypt digest in the kernel (C2).
The theorems relate two DogeLib definitions.
A reader must still compare the executable with D61 and the model with RFC 7914 (A1).
They say nothing about memory layout, so the little-endian and no-padding assumption of design record 0004, section 6, still applies to any comparison with Core.
They also cover only the generic Core variant, not the SSE2 variant.

`lake test` runs the five header and digest pairs of Core's `scrypt_hashtest` (D62) through the compiled executable, with the expected digests reversed from display order.
With `DOGELIB_SCRYPT_MODEL` set, it also runs the first pair through the compiled model.
The [test report](../../tests/cryptography/scrypt/README.md#dogecoin-header-digests) records the cost.
These runs rely on the compiler and runtime (B1).
`scrypt.hash` compares the five exact output digests and seeded header mutations with generic Core scrypt.

[Header proof of work](headers.md#header-proof-of-work) composes the digest with `checkProofOfWork` and `CheckAuxPowProofOfWork`.
The executable makes no constant-time or resource-bound claim (A3).

## Double SHA-256

`Sha256d.hash` is `CHash256` of Dogecoin Core (SOURCES.md, D8): SHA-256 applied to the SHA-256 digest of the message.
`size_hash` says that the digest has 32 bytes.
`hash_eq_spec` says that `Sha256d.hash` equals the FIPS 180-4 model applied twice, on every message shorter than 2^61 bytes.
The inner digest has 32 bytes, so the outer application needs no hypothesis of its own.
`hash_eq_spec` depends on `propext`, `Classical.choice` and `Quot.sound`, and `size_hash` on `propext` and `Quot.sound`, by `#print axioms`.

`lake test` checks the compiled `Sha256d.hash` against four values that Dogecoin Core asserts.
They are the genesis merkle root and the genesis block hashes of the main, test and regression-test networks.
The bytes to hash are derived by hand from `src/chainparams.cpp`, and the derivation is in `tests/KnownAnswers/Genesis.lean`.

Neither theorem says how Dogecoin orders the bytes of a hash for display, or which bytes it hashes.
Those belong to the definitions of the objects that are hashed.

## RIPEMD-160 and Hash160

`Ripemd160.hash` adapts EthLib's executable definition at `6a93711`, as SOURCES.md records.
It reads the message words with bounds proofs, as EthLib's `4f798a14` does, through copies of `little32` and `compress`.
`hash_eq_compress` proves `hash` equal to the fold of the public `compress`.
Its UInt32 arithmetic wraps, and its eight-byte length suffix reduces the bit length modulo 2^64.
Source inspection compares the tables, round functions, constants, padding and digest order with Core's `CRIPEMD160` at the compatibility pin.
This inspection is not a Lean equivalence proof.

For every message, `hash_size` proves a twenty-byte digest.
The padding theorems prove whole blocks, minimal zero padding, preservation of message bytes, the delimiter, zero bytes and the length-byte suffix.
The suffix theorem identifies `lengthBytes message.size`, without separately proving a mathematical decoding theorem for those bytes.
The constant theorems check integer square-root and cube-root inequalities.
The table theorems check that each sixteen-step group includes every word index.
Fourteen kernel-checked fixed-vector theorems cover eight published messages and six selected padding boundaries.

No theorem equates `Ripemd160.hash` with a separate model of RIPEMD-160.

`Hash160.hash_eq_composition` states the defining composition: executable RIPEMD-160 applied to executable SHA-256.
It holds for every message and does not establish independent functional correctness of the composition.
`Hash160.size_hash` proves a twenty-byte digest for every message.
Neither operation has a theorem about collision resistance, preimage resistance or constant-time execution.

With Lean `v4.36.0`, `#print axioms` reports `propext` and `Quot.sound` for both digest-size theorems and `hash_eq_composition`.
The RIPEMD-160 padding theorems use the same axioms, with `Classical.choice` also used by `pad_length_suffix`.
Both constant theorems use `propext` and `Quot.sound`, and the table theorems use only `propext`.
The fourteen fixed-vector theorems use all three standard axioms.

`lake test` checks nine author vectors and ten Core RIPEMD-160 vectors, including both million-byte Core messages.
It also checks twelve Hash160 digests produced by hashlib and independently matched by compiled Core `CHash160`.
Some author and Core records share an input and digest.
The fixture README records provenance, versions, encodings and checksums.
These comparisons cover the recorded inputs, and do not prove equality to Core on every message.
The compiler and runtime boundaries remain those of Gap B.

## Secp256k1 curve and ECDSA scalar verification

`Cryptography.Secp256k1.Ecdsa.verify` checks a point, a `Hash256` digest and natural R and S.
It rejects infinity, off-curve points and scalars outside `1 ≤ r, s < n`.
It reads the digest bytes big-endian in storage order and reduces the result modulo `n`.
It computes `u1 G + u2 Q` in Jacobian coordinates, converts to affine coordinates, and compares `x mod n` with R.
It rejects a result at infinity.
The scalar predicate `isLowS` is separate and does not restrict `verify`.

So `verify` accepts a high S, which Core's `secp256k1_ecdsa_verify` rejects before the equation (D52, line 411).
`verify` corresponds to the inner test `secp256k1_ecdsa_sig_verify`, and `Script.coreVerifier` normalizes S before it calls `verify`.
`Point.isOnCurve` is true for infinity, where Core's `secp256k1_ge_is_valid_var` returns 0 (D58, lines 260 to 270).
The two agree on every affine point, and `verify` rejects the key at infinity with its own test.

The arithmetic adapts EthLib at `bb6dfe55198243682bc2eaf94611af2dbce1be6f` without changes to its formulas (SOURCES.md E7 to E11).
The source argument for Core's verification equation is design record 0005, section 4.3.
That argument requires parsed points and scalars, and is not an equivalence theorem about the arithmetic implementation or Core's compiled code.
No theorem of the baseline library proves primality, the group law, inverses, square roots, scalar multiplication or the Jacobian formulas.

The optional package `CurveProofs` proves two of these, with Mathlib ([design record 0016](../design/0016-verifier-arithmetic-proofs.md), stage 0).
`Fp.modulus_prime` and `Fn.modulus_prime` state that `p` and `n` are prime, by Pratt certificates that the kernel evaluates.
`Fin.inverse_val` states that the Euclidean inverse is the inverse of `ZMod m` for a prime `m`.
`Fn.inv_mul_cancel` gives `a * Fn.inv a = 1` for each nonzero scalar, `Fn.inv_zero` gives `Fn.inv 0 = 0`, and `Fp` has the same pair.
These proofs adapt EthLib's proofs at the pinned commit (SOURCES.md E12 to E15).

The theorems are in an optional package.
A build of the baseline does not check them, and a consumer gets them only with the package and its Mathlib dependency.
A reader of them also trusts Mathlib's definitions of `ZMod` and `Nat.Prime` at the pinned revision.
The kernel replay covers the modules of the package, not the modules of Mathlib.

Stage 1 of the record proves the Jacobian formulas, for every prime modulus `m` and every elliptic curve `y^2 = x^3 + A x + B` over `ZMod m` with `2 ≠ 0`.
`Jacobian.OnCurve` holds for a form with `Z = 0`, and for a form whose affine point `(X / Z^2, Y / Z^3)` satisfies the equation.
`Jacobian.toPoint` sends a form on the curve to its element of Mathlib's group `WeierstrassCurve.Affine.Point`, and a form with `Z = 0` to 0.

- `Jacobian.double_spec`: the double of a form on the curve is on the curve, and its element is twice the element of the form.
- `Jacobian.add_spec`: the sum of two forms on the curve is on the curve, and its element is the sum of the two elements.
  The theorem has no hypothesis that the two points differ.
  Its proof covers a form at infinity, two forms of one point and two forms of opposite points.
- `Jacobian.toPoint_mulBits` and `Jacobian.toPoint_mulAdd`: for `k, l < 2 ^ fuel`, double and add gives `k • P`, and the shared chain of doublings gives `k • P + l • Q`.

Stage 2 states these results for secp256k1.
`Secp256k1.curve` is the curve `y^2 = x^3 + 7` over `ZMod p` as a Mathlib curve, and it is elliptic.
`Point.toPoint` sends a point with `isOnCurve` to its element of the group, and the point at infinity to 0.

- `Point.toPoint_add`: for two points on the curve, the element of `p + q` is the sum of the two elements. The points can be equal, opposite or at infinity. So `Point.add`, the addition rule of SEC 1, is the group law.
- `Point.toPoint_mulAdd`: for points `p` and `q` on the curve and scalars `k` and `l` of `Fn`, the element of `Point.mulAdd k p l q` is `k.val • toPoint p + l.val • toPoint q`.
- `Point.isOnCurve_mulAdd`: that result is on the curve. It can be the point at infinity.
- `Point.toPoint_inj`: two points on the curve with one element are equal. So a statement about the element is a statement about the point.
- `Point.mulAdd_eq`: `mulAdd k p l q = mul k p + mul l q` on points of the curve.

The point domain is `isOnCurve`, which is true for infinity, and the scalar domain is all of `Fn`.
So `Point.mulAdd`, which `Ecdsa.verify` calls, computes `k P + l Q` in the group of the curve.
Stage 3 proves the order of the group.

- `Point.isOnCurve_generator`: the base point `G` is on the curve.
- `Point.addOrderOf_generator`: `G` has the order `n` in the group. The kernel evaluates `n G` by the 256 Jacobian steps of `Point.mulBits` and gets the point at infinity, and `n` is prime.
- `card_point`: the group has exactly `n` elements, so the cofactor is 1. The curve has at most `2 p + 1` points, fewer than `3 n`, and no point of order 2, because `-7` is not a cube mod `p`.
- `nsmul_order`: `n • X = 0` for every element `X`. So the scalars `ZMod n` act on the group, and `Point.toPoint_mul'` states `Point.mul` with that action.
- `Point.exists_eq_mul_generator`: every point on the curve is `mul k generator` for some scalar `k` of `Fn`.

So a scalar of `Fn` acts on the group as an element of the field `ZMod n`.
Stage 4 needs that action for the quotients `e / s` and `r / s`.

Stage 4 states the result for `Ecdsa.verify` and for `coreVerifier`.
`Ecdsa.SatisfiesEquation q hash r s` is the verification equation of SEC 1 in the group of the curve.

It has three parts.
`r` and `s` are in `[1, n − 1]`.
`q` is on the curve and is not the point at infinity.
Some affine point `(x, y)` of the curve is `(e / s) G + (r / s) Q`, with `x mod n = r`.
`e`, `r` and `s` act as elements of the field `ZMod n`, and the statement has no `Fn.inv`, no `Point.mulAdd` and no Jacobian form.

- `Ecdsa.verify_iff`: `verify q hash r s` is true exactly when `SatisfiesEquation q hash r s` holds, for every point, digest and pair of natural numbers. When the sum is the point at infinity, both sides are false.
- `Ecdsa.verify_neg_s`: for `0 < s < n`, `verify q hash r (n − s) = verify q hash r s`. So the S normalization of `coreVerify` does not change the verdict of the equation.
- `Script.coreVerify_iff`: `coreVerify sig key digest` is true exactly when four conditions hold. `isValidPubKey key` holds, and the signature is not empty. `parsePubKey` and `parseDerLax` give a point and two scalars. The equation holds for the point, R and the normalized S. `coreVerifier_eq_some_true_iff` is the same statement for `coreVerifier`.
- `Ecdsa.verify_sign`: a signature of the formula of SEC 1 v2 §4.1.3 verifies. Take a nonzero private key `d`, a nonce `k`, `R = k G` with the coordinate `x`, `r = x mod n` and `s = k⁻¹ (e + r d)`, with `r` and `s` nonzero. Then `verify (d G) hash r s` is true. The theorem needs no signing operation, and it says nothing about how a signer chooses `k`.

The square root is stage 5, which the last paragraphs of this section describe.
A reader of the Jacobian theorems also trusts Mathlib's definition of the curve, of its points and of their addition.

By `#print axioms` with Lean `v4.36.0` and Mathlib `fc4f59e`, each theorem of the package that this section names depends on `propext`, `Classical.choice` and `Quot.sound`.
For stage 0 they are `Fin.inverse_val`, `Fp.modulus_prime`, `Fn.modulus_prime`, and `inv_zero` and `inv_mul_cancel` of `Fp` and of `Fn`.
For stage 1 they are `Jacobian.double_spec`, `Jacobian.add_spec`, `Jacobian.toPoint_mulBits` and `Jacobian.toPoint_mulAdd`.
For stage 2 they are `Point.toPoint_add`, `Point.toPoint_mulAdd`, `Point.isOnCurve_mulAdd`, `Point.toPoint_inj` and `Point.mulAdd_eq`.

For stage 3 they are `Point.addOrderOf_generator`, `card_point`, `nsmul_order`, `Point.toPoint_mul'` and `Point.exists_eq_mul_generator`.
For stage 5 they are `Fp.sqrt_eq_none_iff`, `decompress_eq_none_iff` and `decompress_of_isOnCurve`.
For stage 4 they are `Ecdsa.verify_iff`, `Ecdsa.verify_neg_s`, `Ecdsa.verify_sign`, `Script.coreVerify_iff` and `Script.coreVerifier_eq_some_true_iff`.
None depends on another axiom.

No theorem of the baseline library states that SEC 1 signing produces a signature that this verifier accepts.
`Ecdsa.verify_sign` of the optional package states it for the signature formula.

There is no unforgeability or constant-time claim.

`Ecdsa.wycheproof_p1363_1` kernel-checks one accepted verification on the stated coordinates, digest, R and S.
`lake test` checks 234 scalar pairs against independent Wycheproof expectations (W1).
Eighteen other P1363 records have signatures of a different length and check only the fixture boundary.
The fixture README records their provenance and the distinction.
These finite checks establish no all-input correctness claim.
`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for `Ecdsa.wycheproof_p1363_1`.

Four theorems relate `verify` to Core's final test, `secp256k1_ecdsa_sig_verify` (SOURCES.md D60, lines 207 to 275):

- `verify_r_zero` and `verify_s_zero`: a zero R or S gives `false`, as Core's lines 216 to 218 do.
- `verify_of_valid`: for `0 < r < n`, `0 < s < n` and a key on the curve other than infinity, `verify` is the test on `Point.mulAdd u1 G u2 Q`. It gives `false` at infinity and otherwise compares `x mod n` with R.
- `xmod_eq_iff`: for `x < p` and `r < n`, `x mod n = r` holds exactly when `x = r`, or `r + n < p` and `x = r + n`. Core tests those two cases in Jacobian coordinates (lines 244 to 272), so on an affine `x` the two tests agree.

The [public-key parser and Core's verifier](#secp256k1-public-key-parser-and-cores-verifier) connect `verify` to Script.
No foreign code decides a scalar verification in the Lean specification.
Compiled evaluation still depends on the compiler and runtime (B1 and B2).

## Secp256k1 public-key parser and Core's verifier

`Cryptography.Secp256k1.parsePubKey` is `secp256k1_ec_pubkey_parse` of the libsecp256k1 copy in Core at the pin (SOURCES.md D5, D52, D58 and D59).
It is written from that source, not adapted from EthLib, and it accepts the hybrid encodings `06` and `07`.
It omits the subgroup test, which returns true outside libsecp256k1's exhaustive-test build because the cofactor of secp256k1 is 1.
`Script.coreVerifier` is `CPubKey::Verify` (D50, lines 168 to 186) on a 64-bit build.
It runs Core's steps in order: `isValidPubKey`, `parsePubKey`, the empty-signature test, `parseDerLax`, S normalization and `Ecdsa.verify`.
The theorems are in `DogeLib.Cryptography.Proofs.Secp256k1.PubKey` and `DogeLib.Script.Proofs.CoreVerifier`.

`readCoordinate` reads its whole list as one big-endian integer, and `secp256k1_fe_set_b32` reads exactly 32 bytes (D59).
The two correspond on a list of exactly 32 bytes, and `parsePubKey` passes no other list.

For every input:

- `parsePubKey_valid`: a parsed key is a point on the curve other than infinity.
- `parsePubKey_hybrid_even` and `parsePubKey_hybrid_odd`: a hybrid key parses as the `04` key with the same coordinates. The result stays only when the parity of `y` matches the first byte.
- `isValidPubKey_of_parsePubKey`: a parsed key passes `isValidPubKey`.
- `coreVerifier_some`: `coreVerifier` always answers `some`. `transactionChecker_coreVerifier_some`: so does every `checkSig` request of `transactionChecker` with a script code shorter than 2^64 bytes.
- `coreVerifier_invalidKey`, `coreVerifier_badPoint`, `coreVerifier_emptySig` and `coreVerifier_badDer`: Core's first four steps give `some false`.
- `coreVerifier_eq_verify`: otherwise the result is `Ecdsa.verify` on the parsed point, the digest, R and `normalizeS S`.
- `parseDerLax_lt`: the lax parser stores scalars below `n`, for every size of `size_t`. `normalizeS_le_half`: after normalization S is at most half the order, so the high-S test of `secp256k1_ecdsa_verify` never rejects. `normalizeS_lt`: the normalized S is below `n`, and zero only when S is.
- `coreVerifier_normalize`: two signatures that parse to `(r, s)` and `(r, n − s)` give the same result for every key and digest.
- `coreVerify_valid`: on the request of `coreVerifier_eq_verify`, R and the normalized S are below `n` and the point passes the key test. With `verify_r_zero`, `verify_s_zero` and `verify_of_valid`, `coreVerifier` then rejects a zero R or S, as Core does, and otherwise computes the test on `Point.mulAdd`.
- `hashToInt_legacyOne`: the fixed digest one of `SIGHASH_SINGLE` gives `e = 2^248`, the value that Core's storage-order read gives.
- `multisigRecovery_sound_coreVerifier`: the soundness direction of the worked property with `coreVerifier`, with no verifier hypothesis.

These theorems leave one step of the agreement with Core to source review.

**Arithmetic agreement with Core (design record 0005, section 4.3).**

The optional package `CurveProofs` proves that `Ecdsa.verify` accepts exactly when the equation of SEC 1 holds in the group of the curve (`verify_iff`).
The group is Mathlib's `WeierstrassCurve.Affine.Point` for `y^2 = x^3 + 7` over `ZMod p`.
The proof covers `Fn.inv`, `Point.mulAdd`, the Jacobian formulas and the primality of `p` and `n`.
It includes the point at infinity and the cases of equal and opposite points.

That Core's `secp256k1_ecmult` and scalar inverse compute the same group element stays a source-review claim (A1).
Take R and S in `[1, n − 1]`, a key `Q` from `parsePubKey` and the digest scalar `e`.
Core's `secp256k1_ecdsa_sig_verify` must test the element `(e / S) G + (R / S) Q` of that group as section 4.3 of the record reads it (D60, lines 220 to 227).
This includes the case in which that element is the point at infinity.
No theorem models libsecp256k1.

A group element is unique, so the review compares Core's code with one mathematical statement, not with DogeLib's computation step by step.
The comparisons with Core stay finite evidence for that claim.

A reader of a `CurveProofs` theorem also trusts Mathlib's definitions of the curve, its points and their addition, at the pinned revision.
DogeLib's kernel replay covers the modules of the package, not the modules of Mathlib.
The theorems are in an optional package.
A build of the baseline does not check them, and a consumer gets them only with the package and its Mathlib dependency.

The comparison obligation has finite evidence from 598 dedicated `pubkey.verify` inputs, all with agreeing verdicts:

- 464 Wycheproof bitcoin cases, with Core as the verdict source because Core normalizes high S.
- Four Core-signed inputs and two reversed digest-one inputs.
- 20 key and signature parser boundaries.
- 36 constructed infinity cases, all rejected.
- 24 constructed verification points with `x ∈ [n,p)`, all accepted, and 24 changed-S cases, all rejected. Another 24 mismatched-R cases retain x above `n` and reject.

The [fixture notes](../../tests/cryptography/secp256k1/README.md) record their provenance and constructions.
The comparison also gives agreeing verdicts on all 925 Script corpus records and 159 eligible transaction inputs.
These include the 44 records and 60 inputs that require signature verification.
The 2,000 legacy transaction mutations give 1,956 agreeing verdicts and 44 unsupported flags.

These checks close the comparison obligation of stage 3.
They do not prove that Core's `secp256k1_ecmult` computes the group element on every scalar and point, and they compare no intermediate point.
The group arithmetic and the inverse of the Lean side are proved in the optional package, and Core's side is not.

`decompress` relies on `Fp.sqrt`, which returns a root only after it checks the square.
The optional package `CurveProofs` proves that it finds a root whenever one exists (design record 0016, stage 5).
`Fp.sqrt_eq_none_iff` states that `Fp.sqrt a` is `none` exactly when `a` has no square root in `ZMod p`, by Euler's criterion with `p = 3 mod 4`.
`decompress_eq_none_iff` states that `decompress x odd` is `none` exactly when `x^3 + 7` has no square root.
`decompress_of_isOnCurve` states that, for every affine point `(x, y)` of the curve, `decompress x` with the parity of `y` gives `(x, y)`.
So no point of the curve is lost by its compressed form, and `decompress_valid` gives the other direction.

These theorems are about the Lean definitions.
They do not say that `decompress` equals Core's `secp256k1_ge_set_xo_var`, which stays a source-review claim with the known answers as its evidence.
A build of the baseline does not check them, and a reader of them also trusts Mathlib's `ZMod` at the pinned revision.

The claim covers a 64-bit build of Core, because `parseDerLax` fixes `sizeof(size_t)` at 8 bytes.
A 32-bit build can differ only on a signature of at least 2^24 bytes (design record 0005, section 3).

`lake test` checks the parser on libsecp256k1's own `ec_pubkey_parse_pointtest` at the pin (D57).
The test tries 23 points with every first byte and every length from 3 to 65, and its formulas give the expectations.
`lake test` also runs 11 `coreVerifier` hand cases and both Core corpora with `coreVerifier`, as [Script signature opcodes and the checker](script.md#script-signature-opcodes-and-the-checker) states.
These finite checks establish no all-input correctness claim.
The oracle's `transaction` checker uses `coreVerifier`, and `pubkey.verify` calls `Script.coreVerify` for one signature ([docs/oracle.md](../oracle.md#public-key-verification)).
The Core harness answers the same requests with Core's `CPubKey::Verify`.

By `#print axioms` with Lean `v4.36.0`:

| Theorem | Axioms |
| --- | --- |
| `modulus_lt_two_mul`, `secp256k1Order_eq`, `secp256k1Order_eq_half` | None |
| `hashToInt_legacyOne` | `propext` |
| `normalizeS_le_half`, `normalizeS_sub` | `propext`, `Quot.sound` |
| `parseDerLax_nil`, `Fp.neg_mul_neg`, `decompress_valid`, `parsePubKey_valid`, `parsePubKey_hybrid_even`, `parsePubKey_hybrid_odd`, `isValidPubKey_of_parsePubKey`, `verify_r_zero`, `verify_s_zero`, `xmod_eq_iff`, `verify_of_valid`, the `coreVerifier_*` theorems, `coreVerify_valid`, `laxStore_lt`, `parseDerLaxWith_lt`, `parseDerLax_lt`, `normalizeS_lt`, `transactionChecker_coreVerifier_some`, `multisigRecovery_sound_coreVerifier` | `propext`, `Classical.choice`, `Quot.sound` |
