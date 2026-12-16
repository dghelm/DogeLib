# A legacy projection for block validation

**Status:** Proposed.

**Date:** 2026-12-16

**Companions:** [Design record 0007](0007-proposed-revisions.md), section 8, and [design record 0019](0019-claims-of-a-soft-fork.md), sections 3, 4 and 6.

## 1. Purpose and boundary

A proposed revision accepts a block with witness data on an ordinary spend.
The baseline can reject the same block with `unexpected-witness`.
Which block does a baseline node receive, and which coins does it spend and create?

This record proposes a legacy projection for [issue #316](https://github.com/dghelm/DogeLib/issues/316).
The projection removes witness data from ordinary transactions in the block body.
The proof must show that the baseline accepts the projected block and makes the same coin changes in the same order.
AuxPoW-related transactions are outside the scope of this record.

The targets concern one block in a supplied protocol context.
This record defines no rule for acceptance of witness data and establishes no result.

## 2. Sources and terms

[WitnessTransaction](../../DogeLib/Transaction/Witness.lean) pairs a base transaction with one stack per input.
[Block.transactions](../../DogeLib/Block/Block.lean) returns the base transactions in block order.
An *ordinary spend* here is a non-coinbase transaction in that list.
The block's own coinbase participates in the block transformation and the coin updates.
Its input spends no output.

In [contextualCheckBlockBody](../../DogeLib/Block/ContextualBody.lean), suppose that finality and the coinbase checks pass and `segwitActive` is false.
Any nonempty witness stack then causes `.unexpectedWitness`.
The weight check comes later.
[validateBlockWithActive](../../DogeLib/Proposals/Framework/Block.lean) calls `checksBeforeConnect` on the supplied block before the revision's transaction tests.
A change to the spend check alone cannot admit that block.

[LegacyProjection](../../DogeLib/Proposals/Framework/Compatibility.lean) supplies two maps, `message` and `state`.
Record 0007, section 8.4, leaves their choice to the revision.
This record proposes the maps below for revisions that preserve the base transactions and the baseline coin operations.
Each revision must justify both maps from its protocol.

## 3. The projection

### 3.1 Transactions and blocks

For each ordinary transaction `w`, relate it to exactly one legacy transaction `u` by the first equation.
The next two equations define the block map `M` on decoded blocks.

```text
u = T(w) = WitnessTransaction.ofBase w.tx
M(b).header  = b.header
M(b).vtx.val = b.vtx.val.map T
```

Each input gets an empty stack.
The version, every input's outpoint, `scriptSig` and sequence, every output's amount and `scriptPubKey`, and the lock time stay unchanged.
Both lists retain their lengths and order.
The block retains its transaction count and order, including the coinbase at its original position in a valid block.

Prove that `T` and `M` are idempotent and that `T(w).encode` equals the base serialization of `w.tx`.
Prove that `M(b).transactions = b.transactions`.
Equal base bytes give equal transaction IDs and hence the same ordered leaves for the transaction Merkle root.
No assumption about hash collisions is necessary.
A claim about bytes delivered to a node also needs a proof that its decoder returns the projected value and consumes the whole message.

### 3.2 State and context

Take `P(s)` to be the [CoinSet](../../DogeLib/Block/Coins.lean) component of revised state `s`.
When the revision uses only that set, `P` is the identity.
Keep the complete entries, including output positions, creation heights and coinbase flags.
A revision with private state must show that its updates preserve this interpretation.

Use the same predecessor, height, time, header view and baseline deployment data on both sides.
Fix the baseline verifier and derive the baseline flags from that context.
The revision must identify the corresponding context and prove any relation it needs between the two sets of flags.

## 4. Inputs and the signature digest

### 4.1 Lookup before the spend

Let `s` be the state after the first `j` transactions, immediately before the transaction at zero-based position `j`.
Let `inputs(w)` denote `w.tx.inputs.val`.
For every ordinary spend and every index `i < inputs(w).length`, the target `input_projects` is

```text
inputs(T(w))[i].prevout = inputs(w)[i].prevout
P(s).coin inputs(T(w))[i].prevout = revisedCoin(s, inputs(w)[i].prevout)
```

Here `revisedCoin` returns the optional baseline coin observed by the revised input check.
Prove the second equation for the actual lookup of the revision, including absence.
For a successful lookup of coin `c`, both sides give the same outpoint, signed amount `c.out.amount` and bytes of `c.out.scriptPubKey`.
The height and coinbase flag agree too.

Lift this result to [lookupInputs](../../DogeLib/Block/Connect.lean).
On success the list has exactly one coin per input in input order.
On a missing coin the lookup fails and supplies no partial list.
A separate validity check must still reject duplicate spends.

For example, let a transaction create output `p` and let a later spend in the block have inputs `[q, p]`.
Suppose that `q` was available at block entry and remains unspent.
The second lookup must see `p` in the state after its creation.
An initial snapshot can miss it, and a list in creation order can put the wrong amount at index zero.

### 4.2 Interface

For `n = inputs(w).length`, let `spent` be the vector of outputs from the successful lookup, in order.
The revision supplies the types `Context`, `Digest` and `Error` and an operation of this shape.

```text
digest (ctx : Context) (w : WitnessTransaction)
       (spent : Vector TxOut w.tx.inputs.val.length)
       (i : Fin w.tx.inputs.val.length) : Except Error Digest
```

The caller must establish that for every index `k`, `spent[k]` is the output of the coin at input `k` in the transaction pre-state.
Length alone cannot establish this condition.
Until section 4.1 supplies the proof, a consumer must state the correspondence as a hypothesis.
The caller checks an external index before conversion and propagates a lookup or digest failure without a default value.
The coinbase makes no call.

This interface chooses neither a preimage nor a digest algorithm.
Equal ordered arguments support substitution in the same function.
No equality between revised and baseline signature digests follows.

## 5. From one input to one block

### 5.1 Connection

Fix a revision and a supported context.
For each input, require a Script-local theorem under the actual flags and checker arguments.
Acceptance by the revised spend check must imply acceptance by the baseline check on the projected input.
Section 4 supplies the ordered outputs for that proof.
The revision must also prove that each successful non-Script check implies its baseline counterpart.

Let `A` retain the baseline fields of the transaction accumulator, including the coin set, fees, signature operation cost and accumulated changes.
For each reachable prefix, transaction index `j` and revised accumulator `a`, the target `connect_step_projects` is

```text
revisedConnectTransaction(j, a, w) = ok(a')
  ⇒ connectTransaction(verify, ctx, flags, j, A(a), T(w).tx) = ok(A(a'))
```

The revision must establish the initial accumulator relation and preserve the prefix invariant at each step.
Use section 4.1 before any input is spent.
Prove that both steps spend the same coins in input order and add the same spendable outputs under the same transaction ID and height.
For the coinbase, prove the creation step with no spent coins.
Account for overwrite checks, fee arithmetic, maturity and the baseline cost limit.
Keep any additional cost of the revision separate.

[ConnectState](../../DogeLib/Block/Connect.lean) stores the newest changes first.
Induction over the transaction list preserves the whole accumulator, so the final reversal gives the same ordered list of `CoinChange` values.
To obtain `connectBlock` success, also cover the initial block check, the genesis return, the duplicate transaction check and the final subsidy and reward checks.
An unsupported case gives no success.

### 5.2 Validity through the projection

Let `B` be [validateBlock](../../DogeLib/Block/Validate.lean) on mainnet with both proof of work and Merkle root checks enabled.
Use baseline contexts `c` with `segwitActive` and `csvActive` false.
Let `R` be the revision's validator with the corresponding checks enabled.
Write its success as a successor state and the ordered list of baseline coin changes.
For every admissible starting state, block and activation value, require

```text
R(active, c, s, b) = ok(t, changes)
  ⇒ B(c, P(s), M(b)) = ok({ coins := P(t), changes := changes })
```

The proof must derive success of the header, transaction and contextual checks before it uses section 5.1.
Preserve finality, the coinbase height prefix and the base size bound.
Show that the projected body has no nonempty stack and satisfies the baseline weight limit.
The revised validator must check its own resource limits on the original block.
A projection alone does not justify those limits.

Keep the four obligations of record 0007, section 8.
The implication above gives restriction through the projection.
Inactive equality compares the entire embedded baseline result on the original block, including each error and unsupported case.
Prove that an inactive success fixes the block under `M`.

For strictness, exhibit baseline success on a projection and active rejection on its original block.
For use, exhibit active success on a block where the revised rule runs on an ordinary spend with witness data.
An unsupported result cannot serve as either witness.

### 5.3 Bundles and paths

Decision 4 of record 0019 starts with independent tests and the identity projection.
Its removal theorem cannot justify removal of a rule that changes how another rule reads a transaction.
For each such group, prove section 5.2 for the combined validator and justify the maps for each selection claimed.
A path theorem also needs corresponding initial states, context derivation from each prefix and preservation of the conditions for the next step.

## 6. Stages and exit conditions

### Stage 1. Messages and lookup

1. Define the maps in the proposal library and prove the field, order, encoding and idempotence targets of section 3.
2. Prove `input_projects` and the ordered lookup result, including absence.
3. Check a spend of an earlier output in the same block and a missing output.

### Stage 2. The digest interface and connection

1. Derive the vector correspondence at the call site and check the first and last valid indices.
   A test with two distinct outputs must detect a swap.
2. Prove `connect_step_projects` and the induction for `connectBlock` under the explicit local hypotheses.
3. Check the exact changes for a creation followed by a spend in the same block.

### Stage 3. Block validity

1. Prove the conditional implication of section 5.2 and inactive equality for the proposed interface.
2. In a separate test package, discharge the hypotheses for a test rule and supply both witnesses.
   Follow record 0019, stage 6, for the package boundary.
3. Check an original block that gives `unexpected-witness` under the baseline, its accepted projection and the active result.
   Compare the complete coin changes and check inactive errors on the original input.

For each stage, build with warnings as errors and run the declaration, import boundary and conformance checks for the affected libraries.
Record the hypotheses and evidence separately for the framework and for each revision.

## 7. Excluded

This record makes no claim about deployment, network convergence, historical acceptance or cryptographic security.
It specifies no particular signature rule or wire protocol.

## 8. Decisions for the maintainer

All decisions are open.

| Number | Topic | Proposal | Alternative |
| --- | --- | --- | --- |
| 1 | Scope | Give the projection its own record and keep decision 4 of record 0019 intact | Defer the maps to the first revision that needs them |
| 2 | State | Preserve the baseline coin set and exact ordered changes | Admit a different representation with a separate proof of correspondence |
| 3 | Digest | Require all spent outputs in input order and a bounded index | Give the digest a lookup function and prove the order at each use |
| 4 | Evidence | Require a separate test package to discharge the hypotheses | Leave the first application to a revision's own record |

## 9. Remaining risks

Two outputs can have equal amounts and different scripts.
A test of amounts alone can miss a permutation.
Even exact coin changes say nothing about which data a digest commits to.
A revision must state and prove that property separately.

A conditional implication can hold for a validator that accepts nothing.
The use witness must exercise the revised path with all required checks on.
A proof on supplied contexts also leaves open whether a chain can reach those contexts.
