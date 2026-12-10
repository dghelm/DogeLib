# The optional package of verifier arithmetic proofs

**Status:** Proposed. No part of this record is adopted.
Section 14 lists the decisions for the maintainer.

**Date:** 2026-12-10
**Companions:** [Contribution policy](../../CONTRIBUTING.md), [architecture](../../ARCHITECTURE.md), [sources](../../SOURCES.md), [coverage](../../COVERAGE.md), [soundness](../../SOUNDNESS.md), [the soundness of cryptography](../soundness/cryptography.md), and [design record 0005](0005-signature-verifier.md).

## 1. Purpose and boundary

`Ecdsa.verify` computes a signature check with two operations of DogeLib's own arithmetic.
`Fn.inv` inverts a scalar, and `Point.mulAdd` computes `u1 G + u2 Q` in Jacobian coordinates.
No theorem of DogeLib says that these operations compute an inverse or a sum of points.
[Design record 0005](0005-signature-verifier.md), decision 3, left those theorems to a later package, because they need Mathlib.

This record proposes that package.
It is a third Lake package, beside the root package and `Refinement/`.
It depends on DogeLib and on Mathlib, and it is optional: the baseline builds, tests and releases without it.

The package would prove statements about the Lean definitions:

- `Fn.inv` and `Fp.inv` give the inverse of each nonzero element, and 0 for 0.
- The two moduli `p` and `n` are prime.
- The Jacobian `double`, `add`, `mulBits` and `mulAdd` compute the group law of the curve, also at infinity and for equal and opposite points.
- `Point.mulAdd k P l Q` is `k P + l Q` for points of the curve.
- `Ecdsa.verify` accepts exactly when the equation of SEC 1 holds in that group.

The package would not prove a statement about libsecp256k1.
It has no model of Core's C code, of `secp256k1_ecmult`, of its field or scalar representation, or of the compiled program.
It gives no unforgeability claim and no constant-time claim.
Section 7 states what stays a source-review claim.

Most of the proofs exist.
EthLib has them for the definitions that DogeLib adapted without a change.
So the record proposes an adaptation with attribution, with one bounded stage first that measures its cost in DogeLib's gates.

## 2. Reference software revision and sources

The record changes no pin.
The Dogecoin Core pin stays `e0a1c157791544e818c901bd9341896965afbf9d`, and no theorem here reads Core's source.

| Label | Source | Use |
| --- | --- | --- |
| X1 | EthLib, commit `bb6dfe55198243682bc2eaf94611af2dbce1be6f`, the pin of SOURCES.md, CC0 1.0 | The nine proof modules of section 4.2. The source of the adaptation that the record proposes. |
| X2 | EthLib, commit `6d767e7a8d5a9b88c4143e29d83a00a231a8c823` of 2026-11-18 | Lean `v4.36.0` with Mathlib `fc4f59e`. Not a pin. Decision 2 says how the record uses it. |
| M1 | Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the revision of `Refinement/lake-manifest.json`, Apache 2.0 | A dependency of the package. No file of Mathlib is copied. |
| S1 | SEC 1 v2, sections 2.2.1 and 4.1.4, and SEC 2 v2, section 2.4.1 | The addition rule, the verification steps and the parameters, as the baseline modules cite them. |

DogeLib's arithmetic modules adapt EthLib at X1 with unchanged definitions (SOURCES.md, E7 to E11).
They are `Cryptography/Inverse.lean`, `Cryptography/Jacobian.lean` and `Secp256k1/Field.lean`, `Curve.lean` and `Ecdsa.lean`.
CC0 1.0 is in the licence table of CONTRIBUTING.md, so the adaptation needs no new licence decision.

The package would use these parts of Mathlib:

- `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`: the type `WeierstrassCurve.Affine.Point` with its group structure.
- `Mathlib.NumberTheory.LucasPrimality`: Lucas' test.
- `Mathlib.FieldTheory.Finite.Basic`, `Mathlib.GroupTheory.OrderOfElement`, `Mathlib.Algebra.Module.ZMod` and `Mathlib.Data.ZMod.Basic`.

Mathlib also has Jacobian coordinates for a general Weierstrass curve.
EthLib's proofs do not use them: they relate DogeLib's formulas to the affine group directly.
The record follows EthLib.

### 2.1 The two EthLib commits

X1 is the commit that SOURCES.md pins, and its definitions are the ones that DogeLib has.
X2 is 1,409 commits later.
It is the first place where EthLib builds on Lean `v4.36.0`, with the Mathlib revision M1.

Between X1 and X2, six of the nine proof modules changed, by 351 added and 34 removed lines:

| Module | Change from X1 to X2 | Kind |
| --- | --- | --- |
| `Proofs/Inverse.lean` | none | |
| `Proofs/Pratt.lean` | none | |
| `Proofs/ShortWeierstrass.lean` | none | |
| `Proofs/PowMod.lean` | 33 lines | Documentation only. |
| `Proofs/Secp256k1/Field.lean` | 3 added | A new lemma `modulus_lt_two_pow`. |
| `Proofs/Secp256k1/Order.lean` | 4 changed | One proof gets a rewrite before `decide +kernel`. |
| `Proofs/Secp256k1/Ecdsa.lean` | 13 added | New lemmas for a changed definition. |
| `Proofs/Secp256k1/Curve.lean` | 85 added | Proofs for a changed definition. |
| `Proofs/Jacobian.lean` | 247 added | Proofs for a changed definition. |

The last three changes follow a change of the specification.
EthLib commit `e3ba4f466` made `Jacobian` generic over a field representation and added Montgomery arithmetic.
At X2, `EthLib/Cryptography/Jacobian.lean` differs from X1 by 123 added lines, and `Secp256k1/Curve.lean` and `Field.lean` by 31 and 24.
DogeLib does not have those definitions.

So the proofs at X2 are not proofs about DogeLib's definitions.
A copy from X2 would also need the changed definitions in the baseline, and a new pin in SOURCES.md.
Three modules are the same at both commits, and the three small changes are not needed at X1.
The record proposes X1 as the only source of the adaptation (decision 2).
X2 then serves one purpose: it shows that the three unchanged modules build with M1.

## 3. What the verifier computes today

`Ecdsa.verify q hash r s` runs these steps (`DogeLib/Cryptography/Secp256k1/Ecdsa.lean`):

1. It requires `0 < r < n` and `0 < s < n`.
2. It requires that `q` is not the point at infinity and that `q.isOnCurve` holds.
3. It reduces the digest to `e` mod `n`, and it computes `u1 = e * Fn.inv s` and `u2 = r * Fn.inv s`.
4. It computes `Point.mulAdd u1 generator u2 q`.
5. It rejects the point at infinity. For an affine point it accepts when `x.val % n = r`.

`Fn.inv` is `Fin.inverse`, the extended Euclidean algorithm, which sends 0 to 0.
`Point.mulAdd` converts both points to Jacobian forms and runs `Jacobian.mulAdd 0 256`.
That function makes 256 doublings, and it adds `P`, `Q` or `P + Q` after each one by the bits of the two scalars.
`Jacobian.add` tests three cases before its formula: a form at infinity, two forms of one point, and two forms of opposite points.
`Point.ofJacobian` converts the result back with one inverse of `Z`.

`Script.coreVerifier` calls `verify` on a key from `parsePubKey` and on scalars from the DER parser, after it normalizes S.
`parsePubKey_valid` shows that a parsed key is an affine point with `isOnCurve`.
So the domain of [design record 0005](0005-signature-verifier.md), section 4.3, is: scalars in `[1, n - 1]`, a parsed key, and any digest.

Today that step has finite evidence only.
`docs/soundness/cryptography.md` states it as an A1 claim: `Point.mulAdd`, with `Fn.inv`, must give the affine form of Core's `u1 G + u2 Q`.
It lists what a proof needs: the group law, correct Jacobian formulas, a correct `Fn.inv` and the primality of `n`.
598 dedicated comparisons with Core check verdicts, not intermediate points.

The existing theorems of `Cryptography.Proofs.Secp256k1` need no Mathlib.
They give the range checks of `verify`, the form of its last test, and the validity of a parsed key.

## 4. The package

### 4.1 Layout

```text
lakefile.lean                root package: DogeLib, Proofs, Exports, proposals. No dependency.
Refinement/                  optional package: Aeneas, and Mathlib through Aeneas
CurveProofs/                 optional package: Mathlib
CurveProofs/lakefile.lean
CurveProofs/lake-manifest.json
CurveProofs/lean-toolchain
CurveProofs/CurveProofs.lean         root module
CurveProofs/CurveProofs/...          the proof modules
```

```mermaid
flowchart BT
  DogeLib["root package: DogeLib, Proofs, Exports"]
  Refinement["Refinement/: Rust refinement"]
  CurveProofs["CurveProofs/: verifier arithmetic"]
  Aeneas["Aeneas"]
  Mathlib["Mathlib fc4f59e"]
  Refinement --> DogeLib
  Refinement --> Aeneas
  Aeneas --> Mathlib
  CurveProofs --> DogeLib
  CurveProofs --> Mathlib
```

An arrow means "requires".
The root package requires nothing, as today.
`CurveProofs` requires DogeLib from `..` and Mathlib at M1 directly.
It does not require Aeneas, and `Refinement` does not require `CurveProofs`.

Both optional packages name one Mathlib revision.
`Refinement` gets it through the manifest of Aeneas, and `CurveProofs` would name it in its own lakefile.
A check in CI would require that the two manifests have the same Mathlib revision (decision 4).
Each package has its own `.lake` directory, so each downloads the Mathlib cache once.

The library `CurveProofs` has `requiresModuleSystem := true` and no compiled modules, as `Refinement` has.
Its theorems are in the namespaces of the definitions, `DogeLib.Cryptography` and `DogeLib.Cryptography.Secp256k1`.
They are statements about the baseline definitions, and no baseline definition changes.

### 4.2 Modules

| Module | Source at X1 | Lines at X1 | Content |
| --- | --- | ---: | --- |
| `CurveProofs.Inverse` | `Proofs/Inverse.lean` | 89 | `Fin.inverse` is the inverse of `ZMod m` for a prime `m`. |
| `CurveProofs.PowMod` | `Proofs/PowMod.lean` | 67 | A power mod `m` that the kernel can evaluate, and its meaning in `ZMod m`. |
| `CurveProofs.Pratt` | `Proofs/Pratt.lean` | 60 | Lucas' test from a factored `m - 1`. |
| `CurveProofs.ShortWeierstrass` | `Proofs/ShortWeierstrass.lean` | 215 | The curve `y^2 = x^3 + a x + b` as a Mathlib curve, with its addition cases. |
| `CurveProofs.Jacobian` | `Proofs/Jacobian.lean` | 378 | `double_spec`, `add_spec`, `toPoint_mulBits`, `toPoint_mulAdd`. |
| `CurveProofs.Secp256k1.Field` | `Proofs/Secp256k1/Field.lean` | 423 | Both primality proofs, `Fin.powBits`, the square root. |
| `CurveProofs.Secp256k1.Curve` | `Proofs/Secp256k1/Curve.lean` | 306 | `toPoint`, `toPoint_add`, `toPoint_mulAdd`, `mulAdd_eq`. |
| `CurveProofs.Secp256k1.Order` | `Proofs/Secp256k1/Order.lean` | 208 | The group has `n` points, and `G` has order `n`. |
| `CurveProofs.Secp256k1.Ecdsa` | `Proofs/Secp256k1/Ecdsa.lean` | 172 | Lemmas on `verify`. New here: `verify_iff`. |

The nine modules have 1,918 lines at X1.
Each adapted file names its source and its changes in its module comment, as the baseline modules do.
SOURCES.md gets one mapping row for each module, with the commit X1.

Three parts of EthLib's `Ecdsa.lean` do not transfer unchanged.
Its digest type is `Vector UInt8 32`, and DogeLib's is `Hash256`.
Its `verify_sign` needs EthLib's signing operation, which DogeLib does not have.
Its other lemmas transfer.

## 5. The import boundary

The rules:

1. No baseline library imports a module of `CurveProofs`.
   The baseline libraries are `DogeLib`, `Proofs` and `Exports`.
2. No proposal library imports a module of `CurveProofs`.
3. No module of `CurveProofs` imports `Aeneas`, `AeneasMeta`, `Refinement`, `DogeLib.Proposals` or `ProposalExamples`.
4. No module of `Refinement` imports `CurveProofs`.

`scripts/CheckRefinementImports.lean` already forbids `Mathlib` in the baseline and proposal libraries.
A baseline module cannot import `CurveProofs` without Mathlib, because the root package does not have it.
So rules 1 and 2 hold today by the dependency structure, and the script would state them with one more prefix:

```lean
def refinementPrefixes : List Name := [`Aeneas, `AeneasMeta, `Mathlib, `Refinement, `CurveProofs]
```

Rules 3 and 4 need a run inside each optional package, because the root package cannot load their modules.
The script would take the directory of a package and a list of forbidden prefixes:

```bash
lake -d CurveProofs env lean --run scripts/CheckRefinementImports.lean --package CurveProofs
lake -d Refinement env lean --run scripts/CheckRefinementImports.lean --package Refinement
```

`scripts/test_import_boundaries.sh` gets a planted module for each new rule.
The name of the script no longer says all that it checks.
A rename to `scripts/CheckImportBoundaries.lean` changes AGENTS.md, CI and `scripts/release_gates.json` in one pull request (decision 3).

## 6. Theorem targets

Each target is a proposal, and a stage can change a name if its pull request says so.
"Adapted" means that the statement and the proof come from X1, with the namespace of DogeLib.
The statements use `toPoint`, the map from a DogeLib point to the group of Mathlib.
It sends infinity to 0, a point of the curve to its group element, and a pair off the curve to 0.
Every theorem that uses it assumes `isOnCurve`.

### 6.1 The inverse and the moduli

```lean
theorem Fin.inverse_val {m : Nat} [NeZero m] [Fact m.Prime] (a : Fin m) :
    ((Fin.inverse a).val : ZMod m) = (a.val : ZMod m)⁻¹

theorem Fp.modulus_prime : Nat.Prime Fp.modulus
theorem Fn.modulus_prime : Nat.Prime Fn.modulus

theorem Fn.inv_zero : Fn.inv 0 = 0
theorem Fn.inv_mul_cancel (a : Fn) (ne : a ≠ 0) : a * Fn.inv a = 1
```

The first three are adapted.
The domain of `Fin.inverse_val` is every element of `Fin m` for a prime `m`, with 0 sent to 0.
The last two are new corollaries whose statements need no Mathlib type.
Their domain is every scalar of `Fn`, and the same pair exists for `Fp`.

### 6.2 The Jacobian formulas

```lean
theorem Jacobian.double_spec {p : Jacobian m} (hp : OnCurve A B p) :
    OnCurve A B (double a p) ∧ toPoint A B (double a p) = toPoint A B p + toPoint A B p

theorem Jacobian.add_spec {p q : Jacobian m} (hp : OnCurve A B p) (hq : OnCurve A B q) :
    OnCurve A B (add a p q) ∧ toPoint A B (add a p q) = toPoint A B p + toPoint A B q

theorem Jacobian.toPoint_mulAdd (fuel k l : Nat) {p q : Jacobian m} (hp : OnCurve A B p)
    (hq : OnCurve A B q) (hk : k < 2 ^ fuel) (hl : l < 2 ^ fuel) :
    toPoint A B (mulAdd a fuel k p l q) = k • toPoint A B p + l • toPoint A B q
```

All three are adapted.
Their context is a prime `m`, a curve `y^2 = x^3 + A x + B` over `ZMod m` that is elliptic, the coefficient `a` with value `A`, and `2 ≠ 0`.
`OnCurve` holds for every form with `Z = 0`, so the domain includes each form of the point at infinity.
`add_spec` has no hypothesis that the two points differ.
Its proof covers the three cases that `Jacobian.add` tests: a form at infinity, equal points and opposite points.
The scalar domain of `toPoint_mulAdd` is `k, l < 2 ^ fuel`, and `Point.mulAdd` uses `fuel = 256`.

### 6.3 The curve

```lean
theorem Point.toPoint_add {p q : Point} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    toPoint (p + q) = toPoint p + toPoint q

theorem Point.toPoint_mulAdd (k l : Fn) {p q : Point} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) :
    toPoint (mulAdd k p l q) = k.val • toPoint p + l.val • toPoint q

theorem Point.isOnCurve_mulAdd (k l : Fn) {p q : Point} (hp : p.isOnCurve = true)
    (hq : q.isOnCurve = true) : (mulAdd k p l q).isOnCurve = true

theorem Point.toPoint_inj {p q : Point} (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) :
    toPoint p = toPoint q ↔ p = q

theorem card_point : Nat.card curve.Point = Fn.modulus
theorem addOrderOf_generator : addOrderOf (toPoint generator) = Fn.modulus
```

All are adapted.
The point domain is `isOnCurve`, which is true for infinity.
So `toPoint_mulAdd` covers a key at infinity and a result at infinity, and `verify` excludes the first by its own test.
The scalar domain is all of `Fn`, which is `[0, n - 1]`.
`toPoint_inj` makes the statement about `mulAdd` a statement about the DogeLib point, not only about its image.
`card_point` gives the scalars `ZMod n` an action on the group.

### 6.4 The verifier

`verify_iff` is new.
It states `Ecdsa.verify` by the group equation on its whole domain:

```lean
theorem Ecdsa.verify_iff (q : Point) (hash : Hash256) (r s : Nat) :
    verify q hash r s = true ↔
      ∃ (hr : 0 < r ∧ r < Fn.modulus) (hs : 0 < s ∧ s < Fn.modulus),
        q ≠ .infinity ∧ q.isOnCurve = true ∧
        ∃ x y : Fp, (affine x y).isOnCurve = true ∧
          toPoint (affine x y) =
            (e hash * (toScalar s)⁻¹) • toPoint generator + (toScalar r * (toScalar s)⁻¹) • toPoint q ∧
          x.val % Fn.modulus = r
```

`e hash` is the digest reduced mod `n`, and `toScalar` casts a natural number to `ZMod n`.
The right side has no `Fn.inv`, no `mulAdd` and no Jacobian form.
A sum at infinity has no affine point `(x, y)`, so the right side is false and `verify` rejects, as step 5 of section 3 does.
The stage that proves it fixes the exact form of the scalar terms.

Two corollaries follow:

- `verify_neg_s`, adapted: for `0 < s < n`, `verify q hash r (n - s) = verify q hash r s`.
  It relates the theorem to the S normalization of `coreVerifier`.
- A statement for `Script.coreVerifier`, on a key that `parsePubKey` accepts and scalars that the DER parser gives.
  The verdict is the right side of `verify_iff` for the normalized S.
  Its exact form belongs to its stage, because it reads the definition of `coreVerifier`.

### 6.5 The square root, optional

```lean
theorem Fp.sqrt_eq_none_iff {a : Fp} : a.sqrt = none ↔ ∀ b : ZMod Fp.modulus, b * b ≠ toZMod a
```

It is adapted.
With it, `decompress` finds a point whenever `x^3 + 7` is a square.
That is the separate obligation of `docs/soundness/cryptography.md` for compressed keys.
It is not part of the verification equation, so the record makes it an optional stage (decision 11).

## 7. What the targets do not give

The targets are theorems about two Lean objects: DogeLib's arithmetic and Mathlib's group.
They say nothing about Core.

The A1 step of section 3 has two halves today, and both are unproved:

1. DogeLib's `mulAdd` and `Fn.inv` compute `u1 G + u2 Q` in the group of the curve.
2. Core's `secp256k1_ecmult` and its scalar inverse compute the same element.
   `secp256k1_ecdsa_sig_verify` tests it as section 4.3 of record 0005 reads it.

The package proves the first half.
The second half stays a source-review claim with the finite evidence of the comparisons.
It becomes a smaller claim: a group element is unique, so the review no longer compares two computations step by step.
It compares Core's code with a mathematical statement.

The package also does not give these:

- A model of Core's field code, scalar code, window tables or endomorphism. The advisor's estimate for such a model and its agreement proof is 30 to 70 agent-days, and the record excludes it (decision 12).
- A statement about the compiled program of either side (gap B).
- Unforgeability, or any property of ECDSA as a scheme.
- Constant time.
- A check of Mathlib's definitions. The meaning of the group is Mathlib's `WeierstrassCurve.Affine.Point`, which a reader trusts as a definition (section 12).

## 8. The checking policy

The trust policy of SOUNDNESS.md holds in the package without an exception.
A proof uses only `propext`, `Classical.choice` and `Quot.sound`.
It has no `sorry` and no tactic that trusts compiled code.

### 8.1 Kernel evaluation

Some proofs at X1 make the kernel compute.
They add no axiom, and `lake exe check-decls` accepts them.
The record lists them, because their cost is a property of the proof:

| Where | What the kernel computes | Tactic |
| --- | --- | --- |
| `Secp256k1/Field.lean`, 20 certificates | Powers mod an integer of up to 256 bits, for Lucas' test of `p`, of `n` and of 18 prime factors | `decide`, with `set_option maxRecDepth 8000` |
| `Secp256k1/Order.lean`, `mulBits_order_generator` | `n G` by 256 Jacobian steps | `decide +kernel` |
| `Secp256k1/Order.lean`, `isOnCurve_generator` | One curve equation | `decide +kernel` |
| `Secp256k1/Curve.lean` and `Field.lean` | Small facts such as `2 ≠ 0` and `p % 4 = 3` | `decide` |

`decide +kernel` gives the kernel the whole evaluation without an elaborator check first.
It is not `decide +native`, and it adds no axiom.

I measured two of these on the baseline definitions, without Mathlib.
The machine is the maintainer's development machine, and the run had four cores.
Each number is the wall time of `lake env lean` on one file.
It is less the 0.35 seconds of a file with the import alone:

| Probe | Statement | Time |
| --- | --- | ---: |
| One power | `Fin.powBits 256 (3 : Fp) (Fp.modulus - 1) = 1`, by `decide` with `maxRecDepth 8000` | 0.05 s |
| The order | `Point.mulBits 256 Fn.modulus Point.generator = Point.infinity`, by `decide +kernel` | 0.27 s |
| One equation | `Point.generator.isOnCurve = true`, by `decide +kernel` | under 0.01 s |

The probes are not committed.
`Field.lean` has about 100 such powers in its 20 certificates, so the estimate for their kernel time is about 5 seconds.
That is an estimate from one probe, with DogeLib's `Fin.powBits` in the place of EthLib's `powModAux`.
The kernel time of the whole package is not measured.
Its larger cost is expected in the import of Mathlib and in the algebra of `add_spec`, which uses `field_simp` and `ring`.
Stage 0 and stage 1 measure both.

### 8.2 The replay budget

`scripts/replay.sh` replays each module in its own process, with a budget of 300 seconds.
The same budget applies to each module of the package.
The replay of a module loads its imports, here Mathlib, and checks the constants of that module alone.

If a module exceeds the budget, the fallbacks are, in this order:

1. Split the module. The 20 certificates of `Field.lean` are independent theorems, and each prime factor can have its own module.
2. Replace one deep evaluation by several smaller ones, such as a power in two halves.
3. Raise the budget for the package only, with the measured time in the pull request (decision 7).

A proof that needs a tactic outside the policy is not a fallback.
The stage stops instead (section 9).

### 8.3 Declaration check and replay scope

`lake exe check-decls` gets the package as a scope, as it has `Refinement`.
`scripts/replay.sh CurveProofs` replays every module of the package.
The modules of Mathlib are not replayed by DogeLib, and the record says so in SOUNDNESS.md.
`Refinement/` is not replayed today.
The new package does not take that status: its replay is a gate from stage 0 (decision 7).

## 9. Stage 0: feasibility, bounded

Stage 0 answers one question: does the adaptation build and pass DogeLib's gates at an acceptable cost?
Its size is small, 1 to 2 agent-days.

Content:

- The package of section 4.1, with its lakefile, manifest and toolchain file.
- The boundary rules of section 5, with their self-test.
- One slice of proofs: `Inverse`, `PowMod`, `Pratt`, and the two primality proofs with `Fin.inverse_val`, `Fn.inv_zero` and `Fn.inv_mul_cancel`.
  The slice has the deepest kernel evaluation of the package and no elliptic curve.
- The CI job and the gate rows of section 11.

All measurements run on the maintainer's development machine, within four cores (`taskset` to four cores, `LEAN_NUM_THREADS=4`), one heavy job at a time.

Exit conditions:

1. `lake -d CurveProofs build --wfail` passes. The pull request gives the wall time from an empty build directory with the Mathlib cache, and the peak memory.
2. `lake exe check-decls` with the package in scope has 0 findings.
3. `scripts/replay.sh CurveProofs` passes with the budget of 300 seconds for each module. The pull request gives the time of the slowest module.
4. The boundary check passes, and each planted import fails it.
5. The baseline gates give the same results as before the stage. No baseline file changes except the documents and the scripts of the gates.

Stop rule.
The stage stops, and its lane reports what it measured, when one of these holds:

- The slice does not build after 2 agent-days of work.
- A module does not replay within 300 seconds after one split by fallback 1 of section 8.2.
- The build from the cache takes more than 30 minutes, or more than 16 GB of memory, within four cores.
- A proof needs an axiom or a tactic outside the trust policy.
- The Mathlib revision M1 lacks a lemma that the slice needs, and no proof of it fits in the slice.

After stage 0 the maintainer decides go or no-go for the stages below (decision 13).
A no-go leaves the package with the inverse and the primality theorems, or removes it.
The record does not authorize stage 1 by itself.

## 10. The stages after stage 0

Each stage is one lane and one pull request.
The sizes are estimates from the line counts at X1.
They assume that the proofs transfer with small changes, which stage 0 tests for one slice only.

| Stage | Content | Lines at X1 | Estimate | Main risk |
| --- | --- | ---: | --- | --- |
| 0 | Package, boundary, inverse, primality | 639 of `Inverse`, `PowMod`, `Pratt` and `Field` | 1 to 2 agent-days | The build and replay cost with Mathlib. |
| 1 | `ShortWeierstrass` and `Jacobian` | 593 | 2 to 3 agent-days | `field_simp` and `ring` in `add_spec` behave differently at M1 than at X1's Mathlib. |
| 2 | `Secp256k1.Curve` | 306 | 1 to 2 agent-days | Small. It follows stage 1. |
| 3 | `Secp256k1.Order` | 208 | 1 to 2 agent-days | The count of points needs the order of `G` by `decide +kernel`. |
| 4 | `Secp256k1.Ecdsa`: lemmas, `verify_iff`, the `coreVerifier` corollary, and the documents | 172, and about 200 new | 2 to 4 agent-days | `verify_iff` is new, so its size is the least certain. |
| 5, optional | The square root and `decompress` | in `Field` | 1 agent-day | It touches the statement about `parsePubKey`. |

The total is 8 to 14 agent-days.
The advisor's estimate for this part was 15 to 30, before the proofs at X1 were inspected.

Exit conditions of stage 1:

1. `Jacobian.double_spec`, `add_spec`, `toPoint_mulBits` and `toPoint_mulAdd` are proved with the statements of section 6.2.
2. The gates of stage 0 pass, with the measured build and replay times in the pull request.

Exit conditions of stage 2:

1. The targets of section 6.3 without the two order theorems are proved.
2. The pull request states each difference from X1.

Exit conditions of stage 3:

1. `card_point` and `addOrderOf_generator` are proved.
2. The replay of the module is within the budget, with its time in the pull request.

Exit conditions of stage 4:

1. `verify_iff`, `verify_neg_s` and the corollary for `coreVerifier` are proved, or the pull request states each change of a statement.
2. SOUNDNESS.md, `docs/soundness/cryptography.md` and COVERAGE.md have the text of section 12.
3. The evidence columns of COVERAGE.md keep the two achievements apart: the proved Lean arithmetic, and the comparison with Core.

Stage 5 exits when `Fp.sqrt_eq_none_iff` and a completeness statement for `decompress` are proved, and the soundness page drops the square-root obligation.

Stages 2 and 3 need stage 1, and stage 4 needs stages 2 and 3.
Stage 5 needs stage 0 only.

## 11. CI and gates

A new job `curve-proofs` of the workflow `ci`:

1. Get the repository, install the toolchain, and build the root package, as the job `lean` does.
2. `lake -d CurveProofs update` must leave `CurveProofs/lake-manifest.json` unchanged.
3. The Mathlib revision of that manifest must equal the one of `Refinement/lake-manifest.json`.
4. `lake -d CurveProofs exe cache get`, then `lake -d CurveProofs build --wfail`.
5. The declaration check with the package in scope.
6. The boundary check inside the package.

The job runs on every pull request and every push to `main` (decision 8).
It does not block the job `lean`, so a baseline pull request gets its result without Mathlib.

The workflow `replay` runs `scripts/replay.sh CurveProofs` on pushes to `main` and weekly, after the build of the package.

AGENTS.md gets three rows: the build of the package, its declaration check, and its replay.
The row of the import boundaries gets the new rules.
`scripts/release_gates.json` lists the three new gates under `run`.

A contributor without the package runs the baseline gates as today.
`lake exe check-decls --skip-refinement` already marks the refinement as not checked.
The default check would also need the package, and a flag would skip it with the summary `CurveProofs NOT checked` (decision 9).
Production CI never uses a skip flag.

## 12. What SOUNDNESS.md would then say

The text below is for stage 4.
Earlier stages add a line to COVERAGE.md and nothing to the claims.

For A1 (source correspondence), in `docs/soundness/cryptography.md`:

> **Arithmetic agreement with Core (design record 0005, section 4.3).**
> The optional package `CurveProofs` proves that `Ecdsa.verify` accepts exactly when the equation of SEC 1 holds in the group of the curve (`verify_iff`).
> The group is Mathlib's `WeierstrassCurve.Affine.Point` for `y^2 = x^3 + 7` over `ZMod p`.
> The proof covers `Fn.inv`, `Point.mulAdd`, the Jacobian formulas and the primality of `p` and `n`.
> It includes the point at infinity and the cases of equal and opposite points.
>
> That Core's `secp256k1_ecmult` and scalar inverse compute the same group element stays a source-review claim.
> No theorem models libsecp256k1.
> The comparisons with Core stay finite evidence for that claim.

For A4 (idealisations) and the list of what a reader trusts:

> A reader of a `CurveProofs` theorem also trusts Mathlib's definitions of the curve, its points and their addition, at the pinned revision.
> DogeLib's kernel replay covers the modules of the package, not the modules of Mathlib.
> The theorems are in an optional package.
> A build of the baseline does not check them, and a consumer gets them only with the package and its Mathlib dependency.

The sentence "No general theorem here proves primality, the group law, inverses, square roots, scalar multiplication or the Jacobian formulas" changes.
It would say which of them the package proves, and that the baseline library still has none.

COVERAGE.md gets one row for the verifier arithmetic.
Its theorem column names `verify_iff` with the package, and its comparison column keeps the Core counts.
The row *Core signature verifier* keeps "None" for a refinement and for a theorem about Core.

The baseline documents would cite theorems of an optional package (decision 10).
Each citation says that the theorem is in `CurveProofs`.

## 13. Excluded

- Any model of libsecp256k1: its 5 by 52 bit field, its scalar code, `secp256k1_ecmult`, its tables and its endomorphism.
- The compiled code of either side.
- A signing operation, and so `verify_sign`.
- Unforgeability and every other security property of ECDSA.
- Constant time.
- Key recovery and the other proof modules of EthLib's secp256k1 directory.
- Other curves, and Schnorr signatures.
- A change to a baseline definition. If a proof shows a fault in one, the lane reports it and stops, and a separate pull request fixes the baseline.
- Proofs for `Refinement/`, and any use of Aeneas.

## 14. Decisions

**Date:** 2026-12-10. **Decision maker:** Maintainer.
Each row is open.

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | The package | Adopt an optional third package for the verifier arithmetic proofs, with stage 0 first. | Keep the A1 step as a source-review claim with finite evidence. | Open |
| 2 | The EthLib commit of the adaptation | Copy the nine modules from X1, `bb6dfe5`, the pin of SOURCES.md, whose definitions DogeLib has. Use X2 only as evidence that three unchanged modules build with M1. | Copy from X2, `6d767e7a8`. That needs the Montgomery and generic `Jacobian` definitions in the baseline. It also needs a change of the EthLib pin in SOURCES.md, which is a maintainer decision of its own. | Open |
| 3 | Names | Directory and library `CurveProofs`, package `dogelib-curve-proofs`. Rename the boundary script to `scripts/CheckImportBoundaries.lean`. | Another name, such as `VerifierProofs`. Keep the script name. | Open |
| 4 | The Mathlib revision | `CurveProofs` requires Mathlib directly at M1, the revision of the Refinement manifest. CI requires that the two manifests agree. SOURCES.md records the revision as a pin, which only the maintainer changes. | Get Mathlib through Aeneas, as `Refinement` does. Then the package depends on Aeneas without a use for it. | Open |
| 5 | Kernel evaluation in proofs | Allow `decide`, `decide +kernel` and `set_option maxRecDepth` in the package, as X1 has them. They add no axiom. | Forbid `decide +kernel`. The order of `G` then needs another proof. | Open |
| 6 | Mathlib types in statements | The statements of the package use Mathlib types. The inverse also gets corollaries with baseline types only. | Require a Mathlib-free statement for every target. The group law has none. | Open |
| 7 | Kernel replay | Replay every module of the package, in the `replay` workflow, with the budget of 300 seconds and the fallbacks of section 8.2. | A larger budget for the package from the start. Or no replay, as for `Refinement/`. | Open |
| 8 | When CI runs the package | On every pull request and every push to `main`, in a job of its own. | Only when a file of the package or of the arithmetic modules changes. A change of an import can then pass without the job. | Open |
| 9 | The default declaration check | The default `lake exe check-decls` needs the package, and `--skip-curve-proofs` skips it with a visible summary line. | The default check ignores the package, and a separate command checks it. | Open |
| 10 | Citations from the baseline documents | SOUNDNESS.md and COVERAGE.md may cite a theorem of `CurveProofs`, and each citation names the package. | The baseline documents state only that the optional package exists. | Open |
| 11 | The square root | Stage 5 is optional, and the maintainer decides it after stage 4. | Include it in stage 0, because it is in `Field.lean`. | Open |
| 12 | A model of Core's `secp256k1_ecmult` | Excluded. The second half of the A1 step stays source review. | A later record proposes it, with the advisor's estimate of 30 to 70 agent-days as its starting point. | Open |
| 13 | Go or no-go after stage 0 | The maintainer decides before stage 1, from the measurements of stage 0 and its stop rule. | Authorize all stages now. | Open |

## 15. Remaining risks

- **The cost with Mathlib is unmeasured.** The probes of section 8.1 ran without Mathlib. The build time, the memory and the replay time of a module that imports Mathlib are the questions of stage 0.
- **The proofs at X1 were built with another Mathlib.** X1 uses Mathlib `v4.35.0`. Three modules are unchanged at X2, which builds with M1. The six others were not built with M1 in the form of X1, and a tactic such as `field_simp` can behave differently.
- **A reader can read too much into the result.** The package proves the Lean arithmetic. It does not prove libsecp256k1. Sections 7 and 12 keep the two apart, and COVERAGE.md must keep them in separate columns.
- **Two packages share one Mathlib revision.** A change of the Aeneas pin can move the Mathlib revision of `Refinement`. The check of decision 4 makes that visible, and then both packages move in one pull request.
- **CI time.** A second Mathlib cache download adds minutes to each run. Decision 8 has the alternative.
- **`verify_iff` is new.** Its statement in section 6.4 is a proposal, and its proof has no source. Stage 4 has the widest estimate for that reason.
- **The meaning of the group rests on Mathlib.** DogeLib does not replay Mathlib and does not review its definition of the addition of points. That is a new item of trust for a reader of the package, and none for a reader of the baseline.
