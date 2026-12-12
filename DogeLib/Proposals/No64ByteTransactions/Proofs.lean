module

public import DogeLib.Proposals.No64ByteTransactions.Proofs.Block
public import DogeLib.Proposals.No64ByteTransactions.Proofs.Branch
public import DogeLib.Proposals.No64ByteTransactions.Proofs.SoftFork

/-!
# `DogeLib.Proposals.No64ByteTransactions.Proofs`

The theorems of the proposed revision `No64ByteTransactions` (design record 0017).

- `Proofs.Block` has the rule-level theorems, the inactive equality, the restriction and `no64ByteTransactions_enforced`.
- `Proofs.SoftFork` has `no64ByteTransactions_eq`, the two witnesses and the block-level soft-fork theorem `no64ByteTransactions_softFork`.
- `Proofs.Branch` has the corollaries for a Merkle branch to a block that the active revision accepted.
-/
