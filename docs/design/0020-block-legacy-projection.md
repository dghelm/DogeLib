# A legacy projection for block validation

**Status:** Adopted on 2026-12-16, with the decisions that section 8 records.
This record is frozen.
Implementation status belongs in ROADMAP.md and COVERAGE.md.

**Date:** 2026-12-16

**Companions:** [Design record 0007](0007-proposed-revisions.md), section 8, and [design record 0019](0019-claims-of-a-soft-fork.md), sections 3, 4 and 6.

## 1. Purpose and boundary

A proposed revision accepts a block with witness data on an ordinary spend.
The baseline can reject the same block with `unexpected-witness`.
Which block does a baseline node receive, and which coins does it spend and create?

This record proposes a legacy projection for [issue #316](https://github.com/dghelm/DogeLib/issues/316).
The projection removes witness data from every entry of `b.vtx.val`, both the block's own coinbase and ordinary spends.
The proof must show that the baseline accepts the projected block and makes the same coin changes in the same order.
AuxPoW-related transactions are outside the scope of this record.

The targets concern one block in a supplied protocol context.
This record defines no rule for acceptance of witness data and establishes no result.

## 2. Sources and terms

[WitnessTransaction](../../DogeLib/Transaction/Witness.lean) pairs a base transaction with one stack per input.
[Block.transactions](../../DogeLib/Block/Block.lean) returns the base transactions in block order.
An *ordinary spend* is a non-coinbase entry of `b.vtx.val`, of type `WitnessTransaction`.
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

The first equation relates each entry `w` of `b.vtx.val` to exactly one legacy transaction `u`.
Apply `T` to the block's own coinbase and every ordinary spend.
The next two equations define the block map `M` on decoded blocks.

```text
u = T(w) = WitnessTransaction.ofBase w.tx
M(b).header  = b.header
M(b).vtx.val = b.vtx.val.map T
```

Each input gets an empty stack.
The version, every input's outpoint, `scriptSig` and sequence, every output's amount and `scriptPubKey`, and the lock time stay unchanged.
Both lists retain their lengths and order.
The block retains its transaction count and order.
In a block that `checkBlock` accepts, the coinbase stays first.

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
Fix the baseline verifier and derive the baseline Script flags from that context.
The revision must identify the corresponding context and prove any relation it needs between the two sets of flags.

## 4. Inputs and the signature digest

### 4.1 Lookup before the spend

Let `s` be the state after the first `j` transactions, immediately before the transaction at zero-based position `j`.
When `P` is not the identity, assume that `s` satisfies the revision's invariant on private state.
The revision must establish that invariant at block entry and preserve it after each successful transaction.
Let `inputs(w)` denote `w.tx.inputs.val`.
For every ordinary spend and every index `i < inputs(w).length`, the target `input_projects` is

```text
inputs(T(w))[i].prevout = inputs(w)[i].prevout
P(s).coin inputs(T(w))[i].prevout = revisedCoin(s, inputs(w)[i].prevout)
```

Here `revisedCoin` returns the optional baseline coin observed by the revised input check.
The framework proves the first equation.
Each revision must prove the second equation for its actual lookup under the stated invariant, including absence.
For a successful lookup of coin `c`, both sides give the same outpoint, signed amount `c.out.amount` and bytes of `c.out.scriptPubKey`.
The height and coinbase flag agree too.

The framework lifts this pointwise agreement to [lookupInputs](../../DogeLib/Block/Connect.lean).
On success the list has exactly one coin per input in input order.
On a missing coin the lookup fails and supplies no partial list.
A separate validity check must still reject duplicate spends.

For example, let a transaction create output `p` and let a later spend in the block have inputs `[p, q]`.
Suppose that `q` was available at block entry and remains unspent.
The first lookup must see `p` in the state after its creation.
The initial snapshot lacks that output, and a list in creation order puts `q` at index zero.

### 4.2 Interface

Let `spent` be the vector of outputs from the successful lookup, in order.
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

Let `f = (fCheckPOW, fCheckMerkleRoot)` select the proof of work and Merkle root checks.
Let `B(f, c, P(s), b)` denote [validateBlock](../../DogeLib/Block/Validate.lean) on mainnet with those flags.
Use baseline contexts `c` with `segwitActive` and `csvActive` false.
Let `R` be the revision's validator with the same flag pair.
Write its success as a successor state and the ordered list of baseline coin changes.

All four obligations below use the same domain of decoded blocks, states and contexts.
Outside genesis, the caller establishes that `hashPrevBlock` names the first entry in the supplied view and that `P(s)` is that predecessor's coin set.
The ancestor data, median time and deployment states must describe that prefix.
At genesis use the genesis block, empty view and initial state.
The revision must state any invariant on private state and show that each successful step preserves it.

For every input in that domain, every flag pair and either activation value, require

```text
R(active, f, c, s, b) = ok(t, changes)
  ⇒ B(f, c, P(s), M(b)) = ok({ coins := P(t), changes := changes })
```

The proof must derive success of the header, transaction and contextual checks before it uses section 5.1.
Preserve finality, the coinbase height prefix and the base size bound.
Show that the projected body has no nonempty stack and satisfies the baseline weight limit.
The revised validator must check its own resource limits on the original block.
A projection alone does not justify those limits.

This block-level soft-fork contract adapts record 0007, section 8.
It needs a separate predicate because `SoftFork` takes a single baseline check for all comparisons.

| Obligation | Target |
| --- | --- |
| Inactive equality | For every input and flag pair, require `R(false, f, c, s, b) = embed(s, f, c, b, B(f, c, P(s), b))` on the original block. |
| Restriction | For every flag pair and either activation value, prove the implication above on `M(b)`, including the successor and ordered changes. |
| Strictness | Exhibit success of `B(f, c, P(s), b)` and rejection by `R(true, f, c, s, b)`. A predicate on the error must identify the proposed rule as the cause. |
| Use | Exhibit success of `R(true, f, c, s, b)` and prove that the rule ran on an ordinary spend with witness data. |

The embedding preserves each baseline error and each unsupported result under the declared error maps.
On baseline success `ok(r)`, it returns `ok(t, r.changes)` with `P(t) = r.coins`.
The revision must specify its inactive transition on private state independently of the validator.
The embedding applies that transition to the private state of `s` to obtain the private state of `t`.
Prove that inactive success implies `M(b) = b`, since the baseline checks the contextual body even at genesis.

The two universal claims include `f = (true, true)`.
For the kernel proofs of strictness and use, take `f = (false, true)`, as in the witness pattern of records 0017 and 0018.
These witnesses establish their claims only for that pair.
Decision 1 of record 0019 keeps the compiled evidence with both flags true separate.

An unsupported result cannot serve as either witness.
Strictness on one original block cannot exclude active acceptance of another block with the same projection.

### 5.3 Bundles and paths

Decision 4 of record 0019 starts with independent tests and the identity projection.
Its removal theorem cannot justify removal of a rule that changes how another rule reads a transaction.
For each such group, prove section 5.2 for the combined validator and justify the maps for each selection claimed.
A path theorem also needs corresponding initial states, context derivation from each prefix and preservation of the conditions for the next step.

## 6. Stages and exit conditions

### Stage 1. Messages and lookup

1. Define the maps in the proposal library and prove the field, order, encoding and idempotence targets of section 3.
2. Prove preservation of each outpoint in the framework.
   Lift pointwise lookup agreement to ordered `lookupInputs` results, including absence.
   Each revision proves pointwise agreement for its own `revisedCoin` under its state invariant to complete `input_projects`.
3. Check a spend of an earlier output in the same block and a missing output.

### Stage 2. The digest interface and connection

1. Derive the vector correspondence at the call site and check the first and last valid indices.
   A test with two distinct outputs must detect a swap.
2. Prove `connect_step_projects` and the induction for `connectBlock` under the explicit local hypotheses.
3. Check the exact changes for a creation followed by a spend in the same block.

### Stage 3. Block validity

1. Prove inactive equality and conditional restriction for every flag pair, as section 5.2 specifies.
2. In a separate test package, discharge the hypotheses for a test rule.
   Prove strictness and use in the kernel with `fCheckPOW` false and `fCheckMerkleRoot` true.
   Follow record 0019, stage 6, for the package boundary.
3. Run compiled checks for strictness and use with both flags true.
   For strictness, check baseline acceptance and active rejection by the rule.
   For use, check `unexpected-witness` on the original block under the baseline and the inactive revision.
   Check active acceptance of the original block and baseline acceptance of its projection.
   Compare the successor coin sets and the complete ordered changes.

At each stage, build the affected libraries with warnings as errors.
Run their declaration, import boundary and conformance checks.
Record the hypotheses and evidence separately for the framework and for each revision.

## 7. Excluded

This record makes no claim about deployment, network convergence, historical acceptance or cryptographic security.
It specifies no particular signature rule or wire protocol.

## 8. Decisions

**Date:** 2026-12-16. **Decision maker:** Maintainer.
The maintainer adopted each proposal as written.

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | Scope | Give the projection its own record and keep decision 4 of record 0019 intact | Defer the maps to the first revision that needs them | Adopted |
| 2 | State | Preserve the baseline coin set and exact ordered changes | Admit a different representation with a separate proof of correspondence | Adopted |
| 3 | Digest | Require all spent outputs in input order and a bounded index | Give the digest a lookup function and prove the order at each use | Adopted |
| 4 | Evidence | Require a separate test package to discharge the hypotheses | Leave the first application to a revision's own record | Adopted |

## 9. Remaining risks

Two outputs can have equal amounts and different scripts.
A test of amounts alone can miss a permutation.
Even exact coin changes say nothing about which data a digest commits to.
A revision must state and prove that property separately.

A conditional implication can hold for a validator that accepts nothing.
The kernel witness alone leaves open whether the rule can run and pass with proof of work enabled.
A proof on supplied contexts also leaves open whether a chain can reach those contexts.

This record changes no pin, fixture format, baseline definition or agreed theorem statement.
It asks for no exception to the trust policy.
Adoption establishes no target theorem and does not authorize the merge of a later implementation.
