module

public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Block
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Index
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Rule
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.SoftFork

/-!
# `DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs`

The theorems of the proposed revision `AuxPowCoinbaseBranchBound` (design record 0018).

- `Proofs.Rule` has the rule-level theorems of section 9.2: the test, the bound of 60 on the two branches, and `checkBounded`.
- `Proofs.Block` has the block-level theorems of section 9.3 for every context: the inactive equality, the restriction, `auxPowCoinbaseBranchBound_enforced`, the three cases of the whole revision and the activation.
- `Proofs.SoftFork` has the two witnesses and the block-level `SoftFork` of section 9.3.
- `Proofs.Index` has the index-level theorems of section 9.4.

`AuxPow.check_pad` is in the baseline proof library, `DogeLib.Block.Proofs.AuxPowCheck`.
The index-level theorems of the framework are in `DogeLib.Proposals.Framework.Proofs.Header`.
-/
