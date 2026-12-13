module

public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Block
public import DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs.Rule

/-!
# `DogeLib.Proposals.AuxPowCoinbaseBranchBound.Proofs`

The theorems of the proposed revision `AuxPowCoinbaseBranchBound` (design record 0018).

- `Proofs.Rule` has the rule-level theorems of section 9.2: the test, the bound of 60 on the two branches, and `checkBounded`.
- `Proofs.Block` has the inactive equality, the restriction and `auxPowCoinbaseBranchBound_enforced` of section 9.3.

The other targets of sections 9.3 and 9.4 are not proved yet.
`AuxPow.check_pad` is in the baseline proof library, `DogeLib.Block.Proofs.AuxPowCheck`.
The index-level theorems of the framework are in `DogeLib.Proposals.Framework.Proofs.Header`.
-/
