module

public import DogeLib.Block.Proofs.MerkleBranchSound
public import DogeLib.Block.Proofs.Validate
public import DogeLib.Block.Proofs.ValidateChain
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# A Merkle branch to a validated block

The theorems are the target of stage 8 of design record 0015 (section 9), `validateBlock_branch_input`, and its companions.
They join two results that stand apart in the rest of the library:

- `checkBlock_branch_sound`: a transaction whose Merkle branch folds to the root of a header is in the block of that header, apart from three named alternatives.
- `validateBlock_inputs_checked`: each input of a transaction of an accepted block spent a present coin, a mature one if it is a coinbase coin, and `verifyLegacySpend` accepted it.

`validateBlock_ok_iff` links them: an accepted `validateBlock` with the Merkle check has an accepted `checkBlock` with that check.

- `InputsChecked` names the facts of `validateBlock_inputs_checked` for one transaction at one position, and `inputsChecked_iff` unfolds it.
- `validateBlock_branch_input`: the target.
- `validateBlock_branch_input_of_length_ne_64`: for a transaction that is not 64 bytes, `EncodesInnerNode` is not a case.
- `validateBlock_branch_input_exact`: with the two tests of `branch_position_exact`, the position is the index.
- `validateChainStep_branch_input` and `validateChain_branch_input`: the same for a step and for a block of an accepted chain.
  There the context comes from the block index of the chain state, not from a supplied view.

## What the theorems do not give

- They are about a block that one party validated, on a coin set and a context that the party supplied.
  No theorem says that the coin set is the coin set of a chain.
  For `validateBlock`, no theorem says that the view is the chain of the block.
  For `validateChain`, the first state is supplied, and only a chain from `ChainState.empty` has every entry from a step.
- They give a light client nothing by themselves.
  The client did not run `validateBlock`, and a branch is no evidence that another party did.
- They remove no alternative of `branch_sound`.
  `BranchCollision` stays as a named collision, and `LeafEncodesBranchStep` stays in every form.
- The facts of the inputs are those of the spine, at the height of the context, with the flags of that height and the verifier of the call.
  They say nothing about a later spend of an output of the transaction.
- `validateBlock` is not Core's `AcceptBlock`, and the module documentation of `DogeLib.Block.Validate` lists what it leaves out.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction
open DogeLib.Script
open DogeLib.Work
open DogeLib.Serialization

/-! ## The facts of the inputs of one transaction -/

/--
The facts that `validateBlock_inputs_checked` gives for the transaction `tx` at the position `index` of the block `b`.
The coin set is `coinsBefore s ctx.height b.transactions index`: the set `s` after the transactions of `b` before that position.

1. The value of the outputs of `tx` is at most the value of the coins that its inputs spend.
2. Each input of `tx` has a coin in that coin set under its `prevout`.
3. If that coin is a coinbase coin, it has its maturity at the height of the context.
4. The input has an `InputContext`, and `verifyLegacySpend` accepted it on the `scriptPubKey` of the coin.
   The flags are `connectScriptFlags` of the height of the context, and the verifier is `verify`.
-/
def InputsChecked (verify : SignatureVerifier) (ctx : ValidateContext) (s : CoinSet) (b : Block)
    (index : Nat) (tx : Transaction) : Prop :=
  tx.valueOut ≤ inputValue (coinsBefore s ctx.height b.transactions index) tx.inputs.val ∧
    ∀ (i : Nat) (input : TxIn), tx.inputs.val[i]? = some input →
      ∃ coin, (coinsBefore s ctx.height b.transactions index).coin input.prevout = some coin ∧
        (coin.coinbase = true → coin.height + coinbaseMaturity coin.height ≤ ctx.height) ∧
        ∃ ictx, inputContext? tx i = some ictx ∧
          verifyLegacySpend ictx coin.out.scriptPubKey (connectScriptFlags ctx.height) verify = .accepted

/-- `InputsChecked` is the conjunction of its four facts, for every verifier, context, coin set, block, position and transaction. -/
theorem inputsChecked_iff (verify : SignatureVerifier) (ctx : ValidateContext) (s : CoinSet) (b : Block)
    (index : Nat) (tx : Transaction) :
    InputsChecked verify ctx s b index tx ↔
      tx.valueOut ≤ inputValue (coinsBefore s ctx.height b.transactions index) tx.inputs.val ∧
        ∀ (i : Nat) (input : TxIn), tx.inputs.val[i]? = some input →
          ∃ coin, (coinsBefore s ctx.height b.transactions index).coin input.prevout = some coin ∧
            (coin.coinbase = true → coin.height + coinbaseMaturity coin.height ≤ ctx.height) ∧
            ∃ ictx, inputContext? tx i = some ictx ∧
              verifyLegacySpend ictx coin.out.scriptPubKey (connectScriptFlags ctx.height) verify = .accepted :=
  Iff.rfl

/--
`validateBlock_inputs_checked` with `InputsChecked`.
Let `validateBlock` accept the block `b` on the coin set `s`, and let the hash of `b` not be the mainnet genesis hash.
Then `InputsChecked` holds for each transaction of `b` that is not a coinbase, at its position.
-/
theorem validateBlock_inputsChecked (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (index : Nat) (tx : Transaction) (member : b.transactions[index]? = some tx)
    (notCoinbase : tx.isCoinBase = false) :
    InputsChecked verify ctx s b index tx :=
  validateBlock_inputs_checked verify fCheckPOW fCheckMerkleRoot ctx s b r accepted notGenesis index tx member
    notCoinbase

/-! ## A branch to a block that `validateBlock` accepted -/

/--
The target `validateBlock_branch_input` of design record 0015, section 9.

Let `validateBlock` accept the block `b` on the coin set `s` with the Merkle check, so `fCheckMerkleRoot` is true.
Let the hash of `b` not be the mainnet genesis hash.
Let the fold of the ID of `t` along `branch` with `index` give `hashMerkleRoot` of the header of `b`.

Then one of four statements holds:

1. The branch has the depth of the transaction list, and `t` is the transaction of `b` at `realPosition`.
   If `t` is not a coinbase, `InputsChecked` holds for `t` at that position.
2. `BranchCollision`: two different inputs of the two folds have one double SHA-256 digest.
3. The branch is shorter than the depth, and `EncodesInnerNode` holds.
4. The branch is longer than the depth, and `LeafEncodesBranchStep` holds.

Statements 2 to 4 are those of `branch_sound`, unchanged.
The position of statement 1 is `realPosition`, which can differ from the index.
The coin set of `InputsChecked` is the set before that position, so the position is part of the claim.

The theorem is about a block that the caller validated on a coin set and a context that the caller supplied.
It gives a party that holds only a header and a branch nothing by itself.
With `fCheckMerkleRoot` false, `checkBlock` does not compare the root, and the theorem has no such form.
-/
@[theorem_tag property]
theorem validateBlock_branch_input (verify : SignatureVerifier) (fCheckPOW : Bool)
    (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlock verify fCheckPOW true ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot) :
    (branch.length = merkleDepth b.transactions.length ∧
        b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
        (t.isCoinBase = false →
          InputsChecked verify ctx s b (realPosition b.transactions.length branch.length index.toNat) t)) ∨
      BranchCollision b.transactions t branch index ∨
      (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) ∨
      (merkleDepth b.transactions.length < branch.length ∧
        LeafEncodesBranchStep b.transactions t branch index) := by
  have checked := (validateBlock_ok_iff.mp accepted).2.2.1
  rcases checkBlock_branch_sound .mainnet fCheckPOW b t branch index checked root with
    ⟨depth, member⟩ | other
  · exact Or.inl ⟨depth, member, fun notCoinbase =>
      validateBlock_inputsChecked verify fCheckPOW true ctx s b r accepted notGenesis _ t member notCoinbase⟩
  · exact Or.inr other

/--
`validateBlock_branch_input` on the client domain of transactions that are not 64 bytes.

Take the hypotheses of `validateBlock_branch_input`, and let the base serialization of `t` not have 64 bytes.
Then statement 1, 2 or 4 of that theorem holds.
Statement 3 is false, because `EncodesInnerNode` gives `t` a serialization of 64 bytes (`branch_sound_of_length_ne_64`).
`LeafEncodesBranchStep` stays in the conclusion.
-/
@[theorem_tag property]
theorem validateBlock_branch_input_of_length_ne_64 (verify : SignatureVerifier) (fCheckPOW : Bool)
    (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlock verify fCheckPOW true ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot)
    (length : (Codec.encode t).length ≠ 64) :
    (branch.length = merkleDepth b.transactions.length ∧
        b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
        (t.isCoinBase = false →
          InputsChecked verify ctx s b (realPosition b.transactions.length branch.length index.toNat) t)) ∨
      BranchCollision b.transactions t branch index ∨
      (merkleDepth b.transactions.length < branch.length ∧
        LeafEncodesBranchStep b.transactions t branch index) := by
  rcases validateBlock_branch_input verify fCheckPOW ctx s b r accepted notGenesis t branch index root with
    h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h.2 (not_encodesInnerNode_of_length_ne_64 t b.transactions length)
  · exact Or.inr (Or.inr h)

/--
`validateBlock_branch_input` with an exact position.

Take the hypotheses of `validateBlock_branch_input`.
Let the index be below `2 ^ branch.length`, and let `branchCopyStep` be false: no step with index bit 1 has a branch hash that equals its running hash.
Then statement 1 has the index itself as the position: the index is below the number of transactions, and `t` is the transaction of `b` at the index.
If `t` is not a coinbase, `InputsChecked` holds for `t` at the index.
Statements 2 to 4 are unchanged (`branch_position_exact`).
-/
@[theorem_tag property]
theorem validateBlock_branch_input_exact (verify : SignatureVerifier) (fCheckPOW : Bool)
    (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (accepted : validateBlock verify fCheckPOW true ctx s b = .ok r)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot)
    (below : index.toNat < 2 ^ branch.length)
    (noCopy : branchCopyStep t.txid branch index = false) :
    (branch.length = merkleDepth b.transactions.length ∧ index.toNat < b.transactions.length ∧
        b.transactions[index.toNat]? = some t ∧
        (t.isCoinBase = false → InputsChecked verify ctx s b index.toNat t)) ∨
      BranchCollision b.transactions t branch index ∨
      (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) ∨
      (merkleDepth b.transactions.length < branch.length ∧
        LeafEncodesBranchStep b.transactions t branch index) := by
  have checked := (validateBlock_ok_iff.mp accepted).2.2.1
  obtain ⟨c, rest, list, _, listRoot, _⟩ := checkBlock_ok_merkle .mainnet fCheckPOW b checked
  rcases branch_position_exact b.transactions t branch index (by rw [list]; simp) below
      (root.trans listRoot.symm) noCopy with ⟨depth, inList, member⟩ | other
  · exact Or.inl ⟨depth, inList, member, fun notCoinbase =>
      validateBlock_inputsChecked verify fCheckPOW true ctx s b r accepted notGenesis _ t member notCoinbase⟩
  · exact Or.inr other

/-! ## A branch to a block of an accepted chain -/

/--
`validateBlock_branch_input` for one step of a chain.

Let `validateChainStep` accept the block `b` on the state `st` with the Merkle check.
Let the hash of `b` not be the mainnet genesis hash.
Let the fold of the ID of `t` along `branch` with `index` give `hashMerkleRoot` of the header of `b`.

Then the index of `st` has an entry `prev` under `hashPrevBlock` of the header, and that hash is the tip of `st`.
`chainContext` gave a context `ctx` at the height of `prev` plus one.
One of the four statements of `validateBlock_branch_input` holds, with that context and the coin set of `st`.

Here the height comes from the index entry of the tip, not from a supplied view.
The state `st` is still supplied: the theorem does not show that its index or its coin set belongs to a chain.
-/
@[theorem_tag property]
theorem validateChainStep_branch_input (verify : SignatureVerifier) (fCheckPOW : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (st st' : ChainState) (b : Block)
    (accepted : validateChainStep verify fCheckPOW true adjustedTime checkpointsEnabled st b = .ok st')
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot) :
    ∃ (prev : IndexEntry) (ctx : ValidateContext),
      st.index.lookup b.header.pure.hashPrevBlock = some prev ∧
      st.tip = some b.header.pure.hashPrevBlock ∧
      chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure = .ok ctx ∧
      ctx.height = prev.height + 1 ∧
      ((branch.length = merkleDepth b.transactions.length ∧
          b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
          (t.isCoinBase = false →
            InputsChecked verify ctx st.coins b
              (realPosition b.transactions.length branch.length index.toNat) t)) ∨
        BranchCollision b.transactions t branch index ∨
        (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) ∨
        (merkleDepth b.transactions.length < branch.length ∧
          LeafEncodesBranchStep b.transactions t branch index)) := by
  obtain ⟨prev, ctx, found, tip, context, height, -⟩ :=
    validateChainStep_inputs_checked verify fCheckPOW true adjustedTime checkpointsEnabled st st' b accepted
      notGenesis
  obtain ⟨-, ctx', r, -, context', validated, -, -⟩ := validateChainStep_ok_iff.mp accepted
  rw [context] at context'
  cases context'
  exact ⟨prev, ctx, found, tip, context, height,
    validateBlock_branch_input verify fCheckPOW ctx st.coins b r validated notGenesis t branch index root⟩

/--
`validateBlock_branch_input` for a block of an accepted chain.

Let `validateChain` accept the list `blocks` from the state `st` with the Merkle check, and let `b` be the block at position `i`.
Let the hash of `b` not be the mainnet genesis hash.
Let the fold of the ID of `t` along `branch` with `index` give `hashMerkleRoot` of the header of `b`.

Then the chain accepts the first `i` blocks with a state `before`.
The conclusion of `validateChainStep_branch_input` holds for `b` on `before`.
So the coin set of `InputsChecked` is the coin set after the `i` blocks before `b`, and the height is that of the tip of `before` plus one.

For a chain from `ChainState.empty`, the state `before` comes from the steps of the chain alone.
The theorem does not show that the chain is the chain that any node follows.
-/
@[theorem_tag property]
theorem validateChain_branch_input (verify : SignatureVerifier) (fCheckPOW : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (position : Nat) (st st' : ChainState)
    (blocks : List Block)
    (accepted : validateChain verify fCheckPOW true adjustedTime checkpointsEnabled position st blocks
      = .ok st')
    (i : Nat) (b : Block) (member : blocks[i]? = some b)
    (notGenesis : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (t : Transaction) (branch : List Hash256) (index : UInt32)
    (root : merkleRootFromBranch t.txid branch index = b.header.pure.hashMerkleRoot) :
    ∃ (before : ChainState) (prev : IndexEntry) (ctx : ValidateContext),
      validateChain verify fCheckPOW true adjustedTime checkpointsEnabled position st (blocks.take i)
        = .ok before ∧
      before.index.lookup b.header.pure.hashPrevBlock = some prev ∧
      before.tip = some b.header.pure.hashPrevBlock ∧
      chainContext adjustedTime checkpointsEnabled before.index before.versionBits b.header.pure = .ok ctx ∧
      ctx.height = prev.height + 1 ∧
      ((branch.length = merkleDepth b.transactions.length ∧
          b.transactions[realPosition b.transactions.length branch.length index.toNat]? = some t ∧
          (t.isCoinBase = false →
            InputsChecked verify ctx before.coins b
              (realPosition b.transactions.length branch.length index.toNat) t)) ∨
        BranchCollision b.transactions t branch index ∨
        (branch.length < merkleDepth b.transactions.length ∧ EncodesInnerNode t b.transactions) ∨
        (merkleDepth b.transactions.length < branch.length ∧
          LeafEncodesBranchStep b.transactions t branch index)) := by
  obtain ⟨before, after, prefixAccepted, step, -⟩ := validateChain_ok_steps accepted i b member
  obtain ⟨prev, ctx, found, tip, context, height, cases⟩ :=
    validateChainStep_branch_input verify fCheckPOW adjustedTime checkpointsEnabled before after b step
      notGenesis t branch index root
  exact ⟨before, prev, ctx, prefixAccepted, found, tip, context, height, cases⟩

end DogeLib.Block
