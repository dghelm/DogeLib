module

public import DogeLib.Block.Proofs.ValidatedBranch
public import DogeLib.Proposals.No64ByteTransactions.Proofs.Block

/-!
# Proofs: `Proposals.No64ByteTransactions`, a Merkle branch to an accepted block

The corollaries of design record 0017, section 9.4.

`validateBlock_branch_input` concludes one of four statements for a transaction `t`, a branch and a block (design record 0015, section 5.4):

1. `t` is the transaction of the block at the real position of the index.
2. `BranchCollision`: two named inputs have one double SHA-256 digest.
3. The branch is shorter than the depth, and `EncodesInnerNode`. The 64 bytes are the serialization of `t`, the transaction that the client holds.
4. The branch is longer than the depth, and `LeafEncodesBranchStep`. The 64 bytes are the serialization of a transaction of the block.

The rule of the revision is about the transactions of the block, so it removes statement 4.
It does not remove statement 3: that statement does not say that `t` is in the block.

- `no64ByteTransactions_branch_input`: for a block that the active revision accepted, statement 1, 2 or 3 holds. In statement 1, `t` does not have 64 bytes.
- `no64ByteTransactions_branch_input_of_length_ne_64`: when the base serialization of `t` does not have 64 bytes, statement 1 or 2 holds.

## Hypotheses

| Hypothesis | Who can establish it |
| --- | --- |
| The active revision accepted the block, with the Merkle check. | A party that validated the block under the revised rules. No software at the pin enforces the rule, and a header with work does not establish it (design record 0015, section 7). |
| The hash of the block is not the mainnet genesis hash. | A client that holds the header. |
| The base serialization of `t` does not have 64 bytes. | A client that holds `t`. The second corollary alone needs it. |

`BranchCollision` stays in both conclusions, and DogeLib does not assume that it is false.
The theorems are about the Lean definitions.
They say nothing about a block below an activation height, where the revision is inactive.
-/

@[expose] public section

namespace DogeLib.Proposals.No64ByteTransactions

open DogeLib.Block DogeLib.Script DogeLib.Transaction DogeLib.Serialization DogeLib.Work
open DogeLib.Proposals.Framework

variable {ρ' μ' : Type}

/--
The target `no64ByteTransactions_branch_input` of design record 0017, section 9.4.

Let `validateBlockWithActive` with the active revision accept the block `b` with the Merkle check, so `fCheckMerkleRoot` is true.
Let the hash of `b` not be the mainnet genesis hash.
Let the fold of the ID of `t` along `branch` with `index` give `hashMerkleRoot` of the header of `b`.

Then one of three statements holds:

1. The branch has the depth of the transaction list, and `t` is the transaction of `b` at `realPosition`.
   The base serialization of `t` does not have 64 bytes.
   If `t` is not a coinbase, `InputsChecked` holds for `t` at that position.
2. `BranchCollision`: two different inputs of the two folds have one double SHA-256 digest.
3. The branch is shorter than the depth, and `EncodesInnerNode` holds.

Statement 4 of `validateBlock_branch_input`, `LeafEncodesBranchStep`, is false: no transaction of the block has 64 bytes (`no64ByteTransactions_enforced`).
Statement 3 stays. Its 64 bytes are the serialization of `t`, and a client removes it with a test of `t` (`no64ByteTransactions_branch_input_of_length_ne_64`).
For every pair of embeddings, verifier, flag `fCheckPOW`, context and coin set.
-/
theorem no64ByteTransactions_branch_input {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
    {E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason} (verify : SignatureVerifier)
    (fCheckPOW : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlockWithActive V E (blockRevision verify) true fCheckPOW true ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot) :
    (branch.length = merkleDepth b.transactions.length ∧
        b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
        (Codec.encode t).length ≠ 64 ∧
        (t.isCoinBase = false →
          InputsChecked verify ctx s b (realPosition b.transactions.length branch.length index.toNat) t)) ∨
      BranchCollision b.transactions t branch index ∨
      (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) := by
  have hno := no64ByteTransactions_enforced accepted
  rcases validateBlock_branch_input verify fCheckPOW ctx s b r (no64ByteTransactions_restricts accepted) notGenesis
      t branch index root with ⟨hdepth, hmem, hchecked⟩ | h | h | h
  · exact Or.inl ⟨hdepth, hmem, hno t (List.mem_of_getElem? hmem), hchecked⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h.2 (not_leafEncodesBranchStep_of_length_ne_64 b.transactions t branch index hno)

/--
The target `no64ByteTransactions_branch_input_of_length_ne_64` of design record 0017, section 9.4.

Take the hypotheses of `no64ByteTransactions_branch_input`, and let the base serialization of `t` not have 64 bytes.
Then statement 1 or statement 2 of that theorem holds: `t` is the transaction of `b` at `realPosition`, or `BranchCollision` holds.
Statement 3 is false, because `EncodesInnerNode` gives `t` a serialization of 64 bytes.

The hypothesis on `t` is a test of the client on the transaction that it holds.
By statement 1 of `no64ByteTransactions_branch_input`, the test refuses no transaction of a block that the active revision accepted.
-/
theorem no64ByteTransactions_branch_input_of_length_ne_64
    {V : ValidateEmbedding ConnectRejection ConnectReason ρ' μ'}
    {E : ConnectEmbedding ScriptError Unsupported ConnectRejection ConnectReason} (verify : SignatureVerifier)
    (fCheckPOW : Bool) (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlockWithActive V E (blockRevision verify) true fCheckPOW true ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot)
    (length : (Codec.encode t).length ≠ 64) :
    (branch.length = merkleDepth b.transactions.length ∧
        b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
        (t.isCoinBase = false →
          InputsChecked verify ctx s b (realPosition b.transactions.length branch.length index.toNat) t)) ∨
      BranchCollision b.transactions t branch index := by
  rcases no64ByteTransactions_branch_input verify fCheckPOW ctx s b r accepted notGenesis t branch index root with
    ⟨hdepth, hmem, _, hchecked⟩ | h | h
  · exact Or.inl ⟨hdepth, hmem, hchecked⟩
  · exact Or.inr h
  · exact absurd h.2 (not_encodesInnerNode_of_length_ne_64 t b.transactions length)

end DogeLib.Proposals.No64ByteTransactions
