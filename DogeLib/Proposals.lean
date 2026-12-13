module

public import DogeLib.Proposals.AuxPowCoinbaseBranchBound
public import DogeLib.Proposals.Framework.Activation
public import DogeLib.Proposals.Framework.Block
public import DogeLib.Proposals.Framework.Compatibility
public import DogeLib.Proposals.Framework.Header
public import DogeLib.Proposals.Framework.Script
public import DogeLib.Proposals.No64ByteTransactions
public import DogeLib.Proposals.RelativeLockTime

/-!
# `DogeLib.Proposals`

Root of the `Proposals` Lake library: proposed revisions of the baseline, and the framework that states them.
Design record 0007 sets the contract.

A proposed revision is behaviour intentionally different from the baseline, the specification of Dogecoin Core at the pin in SOURCES.md.
No module of the `DogeLib`, `Proofs` or `Exports` libraries imports this library.
`scripts/CheckImportBoundaries.lean` checks that boundary.

- `DogeLib.Proposals.Framework.Script` holds the Script loop with the instruction step as a parameter, and the restriction relation.
- `DogeLib.Proposals.Framework.Activation` holds the activation model.
- `DogeLib.Proposals.Framework.Block` holds `connectBlockWith` and `validateBlockWith`: block connection and block validation with the parts that a revision changes as parameters (design record 0011, section 10.1, design record 0012, section 6.3, design record 0017, section 6.2, and design record 0018, section 6.2).
- `DogeLib.Proposals.Framework.Header` holds `acceptBlockHeaderWith` and `processNewBlockHeadersWith`: the header index with a test of the full header as a parameter (design record 0018, sections 6.2 and 6.5).
- `DogeLib.Proposals.Framework.Compatibility` holds the compatibility classes and the legacy projection.
- `DogeLib.Proposals.RelativeLockTime` is the revision of design record 0012: the rules of BIP 68, BIP 112 and BIP 113, which discussion 3509 of `dogecoin/dogecoin` proposed for Dogecoin.
- `DogeLib.Proposals.No64ByteTransactions` is the revision of design record 0017: no transaction of a block has a base serialization of exactly 64 bytes. BIP 54 states that rule for Bitcoin.
- `DogeLib.Proposals.AuxPowCoinbaseBranchBound` is the revision of design record 0018: a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes. The library has stage 1 of that record, so the proposal is partial.

A proposal lives under `DogeLib.Proposals.<Name>`, and this root imports it.
The library states a proposal. It does not argue for or against its activation.

The library holds only proposed revisions. The two examples of the framework, `ExampleFaultyLocktime` and `ExampleVersionVerify`, are in the test-only `ProposalExamples` library under `tests/`, which no production library imports.
-/
