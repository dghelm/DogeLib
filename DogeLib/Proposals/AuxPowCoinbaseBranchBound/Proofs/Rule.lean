module

public import DogeLib.Block.Proofs.AuxPowCheck
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound

/-!
# Proofs: the rule of `Proposals.AuxPowCoinbaseBranchBound`

Rule-level theorems of design record 0018, section 9.2.
Each is about the test or about a check of one AuxPoW, for one header or one payload.
None is a claim about a block, a chain or the network.

- `branchTest_eq_ok_iff`: the test accepts exactly when `active` is false, the header has no AuxPoW, or its coinbase branch has at most 30 hashes.
- `branchTest_eq_error_iff`: the test rejects exactly when `active` is true and the coinbase branch has more than 30 hashes, and the error holds the length.
- `branchTest_folds_le`: for a header that the test accepts with `active` true, and whose AuxPoW `AuxPow.check` accepts, the two branches have at most 60 hashes together.
- `checkBounded_eq`: `checkBounded` is the added test after tests 1 to 3, and `AuxPow.check` otherwise.
- `checkBounded_eq_ok_iff` and `checkBounded_inactive_eq_ok_iff`: `checkBounded` accepts what `AuxPow.check` and the bound accept.
- `checkBounded_long`: when tests 1 to 3 pass, a long coinbase branch gets the error of the rule.

`AuxPow.check_pad` is in the baseline proof library, `DogeLib.Block.Proofs.AuxPowCheck`.
It states that `AuxPow.check` does not bound the coinbase branch.

## What the bound of 60 covers

`branchTest_folds_le` bounds two list lengths.
`checkMerkleBranch.go` calls `merklePair` once for each hash of its list, by its definition.
So the two folds of an accepted check have at most 60 calls of `merklePair`.
No theorem here counts calls, and Lean has no cost model here.

The bound holds for a header that `AuxPow.check` and the test with `active` true both accept.
It does not hold for a header that the revision rejects: on both paths of the revision, `AuxPow.check` folds the whole coinbase branch before the test runs.
It does not hold with `active` false.
It covers the two folds and nothing else.
The read of the header, the transaction ID of the transaction of the AuxPoW, the search of its script and the scrypt digest are outside it.

## Hypotheses

| Hypothesis | Used by | Where a node enforces it |
| --- | --- | --- |
| `AuxPow.check` accepts the AuxPoW. | `branchTest_folds_le` | Core's `CheckAuxPowProofOfWork` (SOURCES.md, D6, lines 118 to 122), under `fCheckPOW`. On the header index, step 2 of `AcceptBlockHeader` (D33, lines 3224 and 3225). |
| Tests 1 to 3 of `AuxPow.check` pass. | `checkBounded_long` | The same call. The hypothesis says that the run reaches the added test. |

No theorem here assumes a property of a hash function, and none evaluates scrypt.
-/

@[expose] public section

namespace DogeLib.Proposals.AuxPowCoinbaseBranchBound

open DogeLib.Block DogeLib.Proposals.Framework

/-! ## The test -/

/--
The target `branchTest_eq_ok_iff` of design record 0018, section 9.2.
For every value of `active` and every header, the test accepts exactly when one of three conditions holds.
`active` is false, or the header has no AuxPoW, or the coinbase branch of its AuxPoW has at most 30 hashes.
-/
theorem branchTest_eq_ok_iff {active : Bool} {h : BlockHeader} :
    branchTest active h = .ok () ↔
      active = false ∨ h.auxpow = none ∨ ∃ a, h.auxpow = some a ∧ a.merkleBranch.val.length ≤ 30 := by
  unfold branchTest coinbaseBranchLength maxCoinbaseBranchLength
  cases ha : h.auxpow with
  | none => simp
  | some a =>
    cases active with
    | false => simp
    | true =>
      by_cases hl : a.merkleBranch.val.length > 30
      · simp [hl]
      · simp [hl]; omega

/--
For every value of `active`, header and error, the test rejects with that error exactly when `active` is true and the header has an AuxPoW whose coinbase branch has more than 30 hashes.
The error is `coinbaseBranchTooLong` with the number of hashes of that branch.
-/
theorem branchTest_eq_error_iff {active : Bool} {h : BlockHeader} {e : RevisionError} :
    branchTest active h = .error e ↔
      active = true ∧ ∃ a, h.auxpow = some a ∧ 30 < a.merkleBranch.val.length ∧
        e = .coinbaseBranchTooLong a.merkleBranch.val.length := by
  unfold branchTest coinbaseBranchLength maxCoinbaseBranchLength
  cases ha : h.auxpow with
  | none => simp
  | some a =>
    cases active with
    | false => simp
    | true =>
      by_cases hl : a.merkleBranch.val.length > 30
      · simp [hl, eq_comm]
      · simp [hl]

/--
The target `branchTest_folds_le` of design record 0018, section 9.2.
Let the test with `active` true accept a header with the AuxPoW `a`.
Let `AuxPow.check` accept `a`, for any block hash, chain ID and value of `fStrictChainId`.
Then the chain branch and the coinbase branch of `a` have at most 60 hashes together.

The theorem bounds two list lengths. It counts no step of a fold.
It says nothing about a header that the test or the check rejects.
-/
theorem branchTest_folds_le {h : BlockHeader} {a : AuxPow} (htest : branchTest true h = .ok ())
    (haux : h.auxpow = some a) {hashAuxBlock : Hash256} {chainId : Int32} {strictChainId : Bool}
    (hcheck : a.check hashAuxBlock chainId strictChainId = .ok ()) :
    a.chainMerkleBranch.val.length + a.merkleBranch.val.length ≤ 60 := by
  have hchain := ((AuxPow.check_eq_ok_iff a hashAuxBlock chainId strictChainId).mp hcheck).2.2.1
  rcases branchTest_eq_ok_iff.mp htest with hf | hn | ⟨a', ha', hl⟩
  · cases hf
  · rw [haux] at hn; cases hn
  · rw [haux] at ha'
    cases ha'
    omega

/-! ## Place B -/

/--
`checkBounded` in terms of `AuxPow.check`, for every payload and all arguments.
If a test of tests 1 to 3 fails, the result is the error of that test.
Otherwise, with `active` true and a coinbase branch of more than 30 hashes, the result is the error of the rule.
In every other case the result is the result of `AuxPow.check`, with its error under `BoundedCheckError.check`.
-/
theorem checkBounded_eq (active : Bool) (a : AuxPow) (hashAuxBlock : Hash256) (chainId : Int32)
    (strictChainId : Bool) :
    checkBounded active a hashAuxBlock chainId strictChainId =
      if a.index ≠ 0 then .error (.check .notCoinbase)
      else if strictChainId && a.parentBlock.chainId == chainId then .error (.check .parentHasChainId)
      else if a.chainMerkleBranch.val.length > 30 then .error (.check .chainBranchTooLong)
      else if active && a.merkleBranch.val.length > 30 then .error (.coinbaseBranchTooLong a.merkleBranch.val.length)
      else (a.check hashAuxBlock chainId strictChainId).mapError .check := by
  unfold checkBounded AuxPow.check maxCoinbaseBranchLength
  by_cases h1 : a.index ≠ 0
  · simp only [ite_eq_left h1]
  simp only [ite_eq_right h1]
  by_cases h2 : (strictChainId && a.parentBlock.chainId == chainId) = true
  · simp only [ite_eq_left h2]
  simp only [ite_eq_right h2]
  by_cases h3 : a.chainMerkleBranch.val.length > 30
  · simp only [ite_eq_left h3]
  simp only [ite_eq_right h3]
  by_cases h4 : (active && decide (a.merkleBranch.val.length > 30)) = true
  · simp only [ite_eq_left h4]
  simp only [ite_eq_right h4]
  by_cases h5 : checkMerkleBranch a.tx.tx.txid a.merkleBranch.val a.signedIndex ≠ a.parentBlock.hashMerkleRoot
  · simp only [ite_eq_left h5]
    rfl
  simp only [ite_eq_right h5]
  cases a.tx.tx.inputs.val with
  | nil => rfl
  | cons input rest =>
    dsimp only
    cases searchChainRoot input.scriptSig.bytes.val
        (checkMerkleBranch hashAuxBlock a.chainMerkleBranch.val a.signedChainIndex).displayBytes with
    | error e => rfl
    | ok w =>
      obtain ⟨size, nonce⟩ := w
      dsimp only
      split
      · rfl
      · split <;> rfl

/--
The target `AuxPow.checkBounded_eq_ok_iff` of design record 0018, section 9.2, for `active` true.
For every payload and all arguments, `checkBounded` with `active` true accepts exactly when `AuxPow.check` accepts and the coinbase branch has at most 30 hashes.
So the test inside the check (place B) and the test after the check (place A) accept the same payloads.
-/
theorem checkBounded_eq_ok_iff (a : AuxPow) (hashAuxBlock : Hash256) (chainId : Int32) (strictChainId : Bool) :
    checkBounded true a hashAuxBlock chainId strictChainId = .ok () ↔
      a.check hashAuxBlock chainId strictChainId = .ok () ∧ a.merkleBranch.val.length ≤ 30 := by
  rw [checkBounded_eq]
  constructor
  · intro h
    by_cases h1 : a.index ≠ 0
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : (strictChainId && a.parentBlock.chainId == chainId) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : a.chainMerkleBranch.val.length > 30
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (true && decide (a.merkleBranch.val.length > 30)) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    refine ⟨?_, by simpa using h4⟩
    cases hc : a.check hashAuxBlock chainId strictChainId with
    | error e => rw [hc] at h; cases h
    | ok u => rfl
  · rintro ⟨hc, hl⟩
    obtain ⟨h1, h2, h3, -⟩ := (AuxPow.check_eq_ok_iff a hashAuxBlock chainId strictChainId).mp hc
    have h2' : ¬ (strictChainId && a.parentBlock.chainId == chainId) = true := by
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h2 h.1 h.2
    rw [ite_eq_right (by simp [h1]), ite_eq_right h2', ite_eq_right (by omega),
      ite_eq_right (by simp; omega), hc]
    rfl

/--
The target `AuxPow.checkBounded_eq_ok_iff` of design record 0018, section 9.2, for `active` false.
For every payload and all arguments, `checkBounded` with `active` false accepts exactly when `AuxPow.check` accepts.
-/
theorem checkBounded_inactive_eq_ok_iff (a : AuxPow) (hashAuxBlock : Hash256) (chainId : Int32)
    (strictChainId : Bool) :
    checkBounded false a hashAuxBlock chainId strictChainId = .ok () ↔
      a.check hashAuxBlock chainId strictChainId = .ok () := by
  rw [checkBounded_eq]
  constructor
  · intro h
    by_cases h1 : a.index ≠ 0
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : (strictChainId && a.parentBlock.chainId == chainId) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : a.chainMerkleBranch.val.length > 30
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    rw [ite_eq_right (by simp)] at h
    cases hc : a.check hashAuxBlock chainId strictChainId with
    | error e => rw [hc] at h; cases h
    | ok u => rfl
  · intro hc
    obtain ⟨h1, h2, h3, -⟩ := (AuxPow.check_eq_ok_iff a hashAuxBlock chainId strictChainId).mp hc
    have h2' : ¬ (strictChainId && a.parentBlock.chainId == chainId) = true := by
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h2 h.1 h.2
    rw [ite_eq_right (by simp [h1]), ite_eq_right h2', ite_eq_right (by omega), ite_eq_right (by simp), hc]
    rfl

/--
The target `AuxPow.checkBounded_long` of design record 0018, section 9.2.
Let tests 1 to 3 of `AuxPow.check` pass for the payload `a`.
`nIndex` is zero, the test of the chain ID passes, and the chain branch has at most 30 hashes.
Let the coinbase branch have more than 30 hashes.
Then `checkBounded` with `active` true returns the error of the rule, with the number of hashes.

In the definition, the added test comes before both folds.
A payload that fails test 1, 2 or 3 keeps the error of that test (`checkBounded_eq`).
-/
theorem checkBounded_long (a : AuxPow) (hashAuxBlock : Hash256) (chainId : Int32) (strictChainId : Bool)
    (h1 : a.index = 0) (h2 : strictChainId = true → a.parentBlock.chainId ≠ chainId)
    (h3 : a.chainMerkleBranch.val.length ≤ 30) (hlong : 30 < a.merkleBranch.val.length) :
    checkBounded true a hashAuxBlock chainId strictChainId =
      .error (.coinbaseBranchTooLong a.merkleBranch.val.length) := by
  have h2' : ¬ (strictChainId && a.parentBlock.chainId == chainId) = true := by
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h2 h.1 h.2
  rw [checkBounded_eq, ite_eq_right (by simp [h1]), ite_eq_right h2', ite_eq_right (by omega),
    ite_eq_left (by simpa using hlong)]

end DogeLib.Proposals.AuxPowCoinbaseBranchBound
