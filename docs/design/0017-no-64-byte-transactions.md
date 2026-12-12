# No transactions of 64 bytes as a proposed revision

**Status:** Adopted on 2026-12-11, with the decisions that section 13 records.
This record is frozen.
Implementation status belongs in ROADMAP.md and COVERAGE.md.

**Date:** 2026-12-11
**Companions:** [Design record 0007](0007-proposed-revisions.md), [design record 0010](0010-block-validity.md), [design record 0011](0011-mainnet-ranges.md), [design record 0012](0012-relative-lock-time.md), [design record 0015](0015-light-client-proofs.md), [sources](../../SOURCES.md), [coverage](../../COVERAGE.md), [soundness](../../SOUNDNESS.md), [the soundness of headers](../soundness/headers.md) and [DogeLib in practice](../in-practice.md).

## 1. Purpose and boundary

A transaction ID and an inner node of the Merkle tree of a block are both double SHA-256 digests.
The input of an inner node has 64 bytes.
So a transaction whose base serialization has exactly 64 bytes has the form of the input of an inner node.
A Merkle branch cannot tell the two apart.

DogeLib states this case in its branch theorems (design record 0015, section 5.4).
`branch_sound` has four statements in its conclusion, and two of them name a transaction of 64 bytes.
`branch_sound_of_length_ne_64` removes one of the two with a test that a client can run.
The other one stays, because it names a transaction of the block, which a light client does not hold.

Bitcoin's consensus cleanup, BIP 54, proposes a rule against the same case: a transaction of exactly 64 bytes is invalid.
This record states that rule as a proposed revision of the Dogecoin block rules, from an activation height.
The record uses the name `No64ByteTransactions` for the revision.

The record has four purposes:

1. It states the revision on the block level of design records 0011 and 0012. That level needs one extension for the rule.
2. It states the theorem targets, with their domains and hypotheses.
3. It states what the rule gives a client that checks a Merkle branch, and what the client must still check.
4. It states the evidence: known answers, a replay of mainnet ranges, and a count of 64-byte transactions.

The record is a design.
It adds no Lean code, and every theorem of section 9 is a target, not a result.
DogeLib is a specification library.
The record does not argue for or against the activation of this rule on Dogecoin.

The revision has this one rule.
BIP 54 has other rules, and section 12 excludes them.

## 2. Sources

### 2.1 Reference software revision

Every Core citation refers to commit `e0a1c157791544e818c901bd9341896965afbf9d`, the compatibility pin in [SOURCES.md](../../SOURCES.md).
The findings come from source inspection, without a Core run.

| Reference | Pinned source and inspected lines | Subject |
| --- | --- | --- |
| R1 | [validation.cpp, lines 527–574](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L527-L574) | `CheckTransaction`: the empty lists, the upper bound of the size and the length of a coinbase `scriptSig`. |
| R2 | [primitives/transaction.h, lines 34–38, 111–116, 151–155 and 245–272](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/primitives/transaction.h#L245-L272) | The serialization of `COutPoint`, `CTxIn` and `CTxOut`, and `SerializeTransaction`. |
| R3 | [serialize.h, lines 209–241](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L209-L241) | `GetSizeOfCompactSize` and `WriteCompactSize`. |
| R4 | [validation.cpp, lines 3121–3152](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3121-L3152) | `ContextualCheckBlock`: the loop over every transaction of the block, and the height in the coinbase from `BIP34Height`. |
| R5 | [script/script.h, lines 319–350 and 379–393](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/script/script.h#L319-L350) | `CScriptNum::serialize`, with its added sign byte, and `CScript::push_int64`. |
| R6 | [chainparams.cpp, lines 84–87](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparams.cpp#L84-L87) | `BIP34Height`, `BIP65Height` and `BIP66Height` on mainnet. |
| R7 | [validation.cpp, lines 2951–2962 and 2976–2986](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L2951-L2986) | `CheckBlock`: the Merkle root, the place of the coinbase and the call of `CheckTransaction` on each transaction. |
| R8 | [policy/policy.cpp, lines 60–75](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/policy/policy.cpp#L60-L75) | `IsStandardTx`: the only test of the total size. |

The registry records these files: D106 and D90 (`validation.cpp`, R1 and R7), D4, D1, D110, D24, D100 and D118.
This record changes no pin.

### 2.2 Proposal documents

Design record 0007, section 5, gives each external document of a proposal an identifier in the *Proposal documents* table of SOURCES.md.
Stage 1 adds these rows.
Neither of them is a pin of Core:

| ID | Document | Revision | Date |
| --- | --- | --- | --- |
| P5 | BIP 54, [`bip-0054.md`](https://github.com/bitcoin/bips/blob/8d36efb3e056bce8ad90fa2e792645ac764e979e/bip-0054.md) in `bitcoin/bips` | Commit `8d36efb3e056bce8ad90fa2e792645ac764e979e`, the last change of the file | 2026-12-04 |
| P6 | The test vectors of BIP 54 for the size rule, [`bip-0054/test_vectors/txsize.json`](https://github.com/bitcoin/bips/blob/fa608987ea064050535c72e8ddf16f0dcffc4dd4/bip-0054/test_vectors/txsize.json) in `bitcoin/bips` | Commit `fa608987ea064050535c72e8ddf16f0dcffc4dd4`, the last change of the file | 2026-03-16 |

The rule of this record is one sentence of the specification of P5:
"Transactions whose witness-stripped serialized size is exactly 64 bytes are invalid."

P5 gives this reason in its motivation.
A transaction with exactly 64 bytes of data without a witness can be read as a leaf and as an inner node of the tree.
A sender can then give a client an inclusion proof for a transaction that is not in the block.
The sender presents a 64-byte transaction of the block as an inner node.
The rationale of P5 says that the rule removes this weakness for a Merkle proof of a transaction that does not have 64 bytes.
With the rule, the user of the proof needs none of the three workarounds that footnote 13 of P5 lists.

One more public text gives background, and the record does not register it.
P5 names [pull request 35793 of `bitcoin/bitcoin`](https://github.com/bitcoin/bitcoin/pull/35793) as its reference implementation.
The pull request is open.
At its commit `58b418f85582b559ad9ac718e42251e5bc5aab3a`, `ContextualCheckBlock` tests the size of each transaction in the loop that tests finality.
A transaction of 64 bytes gives the reason `bad-txns-size`.

The published vulnerability record for this weakness in Bitcoin Core is CVE-2017-12842, which [the soundness of headers](../soundness/headers.md#transaction-lists-with-one-merkle-root) cites.

### 2.3 Which source decides

Design record 0012 took its rules from Core's own code at the pin.
This record cannot do that.
Core at the pin has no code of the rule (section 3.1), and no Dogecoin implementation of the rule is a source here.

So the Lean definition follows the sentence of P5.
It follows the reference implementation in two choices, which section 6.2 states: the level of the test and the transactions that it reads.
Where the definition differs from P5 or from that implementation, the module documentation records the difference (design record 0007, section 5).
Stage 1 starts that list with three known items:

- P5 writes "witness-stripped serialized size". The pin has the name *base serialization* for the same bytes [R2], and `Transaction` in DogeLib is the transaction without witness data. The test reads the length of `Codec.encode` of the transaction.
- P5 states its rules "for all blocks after activation" and names no mechanism. The revision has a fixed activation height (section 5).
- The reference implementation tests the size and the finality of one transaction before the next transaction. The revision tests every size after the whole body check (section 6.2). The two orders accept the same blocks. They can report another reason for a block that fails both tests.

## 3. The rule at the pin

### 3.1 Core has no rule about 64 bytes

`CheckTransaction` tests the size of a transaction only against the upper bound `MAX_BLOCK_BASE_SIZE` [R1, lines 535 and 536].
`CheckBlock` runs `CheckTransaction` on every transaction of a block, the coinbase included [R7].
`ContextualCheckBlock` reads each transaction for finality, and it reads the coinbase for the height from `BIP34Height` [R4].
Neither function has a test that rejects a size of 64 bytes.
[The soundness of headers](../soundness/headers.md#transaction-lists-with-one-merkle-root) records the same reading.

So the baseline accepts a transaction of 64 bytes that passes `CheckTransaction`, in a block that passes the other checks.
This holds for a coinbase too.

### 3.2 Which transactions can have 64 bytes

The base serialization of a transaction has these parts [R2, R3]:

| Part | Bytes |
| --- | --- |
| `nVersion` | 4 |
| The number of inputs, as a CompactSize | 1, for a number below 253 |
| Each input: the outpoint (36), the length of the `scriptSig` (1, for a length below 253), the `scriptSig`, and `nSequence` (4) | 41 and the length of the `scriptSig` |
| The number of outputs, as a CompactSize | 1, for a number below 253 |
| Each output: `nValue` (8), the length of the `scriptPubKey` (1, for a length below 253), and the `scriptPubKey` | 9 and the length of the `scriptPubKey` |
| `nLockTime` | 4 |

The parts outside the inputs and the outputs take 10 bytes.
`CheckTransaction` rejects a transaction without inputs and a transaction without outputs [R1, lines 530 to 533].
A transaction with two inputs and one output has at least 101 bytes.
A transaction with one input and two outputs has at least 69 bytes.

So a transaction that passes `CheckTransaction` has 64 bytes exactly when three conditions hold:

1. It has one input.
2. It has one output.
3. The lengths of its `scriptSig` and of its `scriptPubKey` have the sum 4.

The fixed parts of such a transaction take 60 bytes: 10, then 41 for the input and 9 for the output.

A transaction without inputs can also have 64 bytes, for example with six outputs that have empty scripts.
`CheckTransaction` rejects it, so no block that passes `CheckBlock` holds it.

**A transaction that is not a coinbase.**
The two lengths can be 0 and 4, 1 and 3, 2 and 2, 3 and 1, or 4 and 0.
No rule of the pin excludes any of the five pairs.
A `scriptPubKey` of at most 4 bytes cannot hold a public key or a hash of 20 bytes.
P5 says that such an output lets anyone spend the funds or burns them.
That sentence is a statement of P5 about Bitcoin, and no target of this record uses it.

**A coinbase.**
`CheckTransaction` requires a coinbase `scriptSig` of 2 to 100 bytes [R1, lines 562 to 564].
So a coinbase of 64 bytes has a `scriptSig` of 2, 3 or 4 bytes, and a `scriptPubKey` of 2, 1 or 0 bytes.

From `BIP34Height`, which is 1,034,383 on mainnet [R6], the coinbase `scriptSig` starts with the serialized height [R4, lines 3146 to 3152].
Core builds that prefix with `CScript() << nHeight` [R5].
For a height from 1,034,383 to 8,388,607, `CScriptNum::serialize` gives 3 bytes, and the prefix has 4 bytes.
A coinbase of 64 bytes at such a height has the prefix as its whole `scriptSig`, and an empty `scriptPubKey`.
From height 8,388,608, which is 2^23, the number takes 4 bytes and the prefix takes 5.
A coinbase then has at least 65 bytes.

So above the BIP34 height, a 64-byte coinbase is possible only below height 8,388,608.
A 64-byte transaction that is not a coinbase is possible at every height.

This section is a reading of R1 to R6.
Section 9.2 states its content as theorem targets, and stage 1 proves them or corrects this section.

### 3.3 The rule as policy

`IsStandardTx` at the pin tests the total size only against the upper bound `MAX_STANDARD_TX_WEIGHT` [R8].
It has no lower bound and no test for 64 bytes.
P5 reports that Bitcoin Core from version 0.16.1 neither relays nor mines a 64-byte transaction.
The pin has no such policy rule.

The record does not determine whether a 64-byte transaction can pass the other standardness tests of the pin.
The facts of this section describe node policy, not consensus.

## 4. What DogeLib has and what is missing

| Part | State in DogeLib at `c2283fe` |
| --- | --- |
| The base serialization | Defined. `Codec.encode` of a `Transaction` is the base serialization, and `Transaction.txid` is its double SHA-256 digest. |
| The baseline acceptance of 64 bytes | Recorded as a reading in `docs/soundness/headers.md`. The known answer `merkleInnerTransaction` of `lake test` has a made transaction of 64 bytes that `checkTransaction` accepts. |
| The Merkle case in theorems | Proved. `branch_sound`, `branch_sound_of_length_ne_64` and `checkBlock_branch_sound` in `Block.Proofs.MerkleBranchSound`. `validateBlock_branch_input` and `validateBlock_branch_input_of_length_ne_64` in `Block.Proofs.ValidatedBranch`. `EncodesInnerNode` and `transactions_eq_or_encodesInnerNode` in `Block.Proofs.MerkleLeafList`. |
| A formula for the length of the serialization | Missing. No theorem gives the length of `Codec.encode` of a transaction from its fields. |
| A revision of block rules | Defined. `BlockRevision` in `Proposals.Framework.Block` has the spend check and the extensions E1 to E3, with the results of E4 (design record 0012, section 6.3). |
| A test of every transaction | Missing. The test `txTest` of E2 runs only on a transaction that is not a coinbase, inside `connectBlockWith`. Section 6 states the extension. |
| The proposal executable and the impact tools | Defined for `RelativeLockTime`. `dogelib-proposal-oracle` answers `block.validate` with a `revision` argument. `scripts/impact_run.py` and `scripts/impact_candidates.py` run and check a range. |

## 5. Identity and activation

**Name.** The revision is `DogeLib.Proposals.No64ByteTransactions`.
The name describes the rule and names no release, as design record 0007, section 5, requires.

**A fixed height.**
The revision has one `Activation` value (design record 0007, section 7.2), and its rule-level definition takes one argument `active : Bool`.
The record proposes the fixed-height model for three reasons:

1. Core at the pin turns on BIP 34, BIP 65 and BIP 66 by heights in the chain parameters [R6]. A rule of this kind has the same form.
2. No header of mainnet or regtest can signal for a version-bits deployment at the pin (design record 0007, section 3, fact 3, and design record 0012, section 3.5). So the deployment form that Bitcoin uses does not work on Dogecoin as it is.
3. P5 names no mechanism. DogeLib has no ground to choose one for Dogecoin.

The revision is active on no network, so no default `Activation` exists.
Every theorem of section 9 holds for every `Activation`.
The fixed-height model describes one chain, as design record 0012, section 5, says.

**Mainnet only.**
`validateBlock` specifies mainnet.
The revision reads `Activation.height .mainnet` alone.

**Where the rule applies.**
The rule applies to every block at an active height, and to every transaction of the block, the coinbase included.
It reads no view, no coin and no header field.
So the revision needs no notion of an applicable block, which design record 0012 needs.
A block with the hash of the mainnet genesis block gets the test too (section 6.2).

## 6. The block level: one extension

### 6.1 Why the layer needs an extension

The layer of design records 0011 and 0012 has four ways to change a block rule.
None of them reads the size of every transaction:

| Part | Why it does not state the rule |
| --- | --- |
| `spend` | It checks the script of one input. A coinbase has no spend check. |
| `scriptFlags` (E1) | It sets flags of the interpreter. |
| `txTest` (E2) | It runs inside `connectBlockWith`, only on a transaction that is not a coinbase. A coinbase of 64 bytes passes it. `connectBlockWith` also connects no transaction of a block with the genesis hash. |
| `lockTimeArgs` (E3) | It sets two arguments of the finality test. |

### 6.2 Extension E5: a test of every transaction of the block

The extensions of design record 0012 have the numbers E1 to E4.
The record proposes the next number for this one.

**E5: a test of each transaction of a block.**
`BlockRevision` gets a field with the test.
The test takes `active`, the height of the block, the index of the transaction and the transaction.
It takes no coins.
The baseline value accepts every transaction, as the baseline value of E2 does.

`validateBlockWithActive` runs the test on each transaction of the block, in the order of the block, the coinbase first.
It runs the tests after the four checks of `checksBeforeConnect` pass, and before `connectBlockWith`.
The first transaction that fails gives the result.
The block with the genesis hash gets the tests too, because `checksBeforeConnect` has no genesis case for the body check.

This place follows the reference implementation of P5, which tests the size in `ContextualCheckBlock` (section 2.2).
`ContextualCheckBlock` is the fourth check of `checksBeforeConnect`.
`connectBlockWith` does not change, and `connectChainWith` gets no part of the rule.

**Results.**
The test returns a `BlockOutcome` with the rejections and the unsupported reasons of the revision, as E4 defines them.
`validateBlockWithActive` maps them as it maps the results of `connectBlockWith`.
So `BlockRevision` keeps its four type parameters.

`No64ByteTransactions` adds one rejection and no unsupported reason:

| Kind | Name | Meaning |
| --- | --- | --- |
| Error | `size64 index` | The base serialization of the transaction at `index` has 64 bytes. |

The rejection has no reject reason, DoS score or reject code of Core, because Core at the pin has no code of the rule.
The report of section 6.4 names the rule and the index.

The names and the exact types are proposals.
Section 9.1 fixes what the types must support.

**The existing theorems.**
With the baseline value of the field, the layer is the layer of design record 0012.
`RelativeLockTime` and the two examples of the framework set no value, so their definitions and their theorems keep their statements.
A framework theorem about two revisions gets one hypothesis for the field, which section 9.1 states.

### 6.3 The revision in Lean

The rule-level definition is one test:

```text
size64 (tx : Transaction) : Bool := (Codec.encode tx).length == 64
```

The test of the revision rejects a transaction with `size64 index` when `active` is true and `size64 tx` is true.
It accepts every other transaction.
The expression is the one in the hypothesis of `branch_sound_of_length_ne_64`, so the corollaries of section 9.4 need no conversion.

Every other field of the revision has its baseline value.
The spend check is `verifyLegacySpend`.

### 6.4 The request and the report

The proposal executable answers for this revision with its own argument:

```text
"revision": {"name": "No64ByteTransactions", "variant": null, "activation_height": 0}
```

The `revised` object of a block record names the rule `size64` and the index of the transaction for a rejection by the rule.
`dogelib-oracle` and the `Exports` library get no operation of the revision.

The activation height of the runs is 0.
The genesis block then gets the test, and its coinbase does not have 64 bytes.

### 6.5 Layout and import boundary

```text
DogeLib/Proposals/No64ByteTransactions.lean          the revision
DogeLib/Proposals/No64ByteTransactions/Proofs/       its theorems
tests/KnownAnswers/Proposals/                        its known answers
tests/proposals/no-64-byte-transactions/             its candidate lists
```

Extension E5 changes `Proposals.Framework.Block` and its proof modules.
No baseline library imports a module of the revision.
The gate *Import boundaries* and its self-test already check the prefix `DogeLib.Proposals`.

Section 9.2 has two targets about the baseline alone, with no content of the proposal.
They belong in the baseline proof library, beside the theorems that they extend.

## 7. Restriction with the extension

`validateBlockWith_restricts` of design record 0012 has four conditions (its section 6.4).
Extension E5 adds none.
The baseline value of the test accepts every transaction.
So if a revision accepts a block, each test of E5 passed, and the rest of the run is the run without E5.

The conclusion does not change.
If the revision accepts a block, the baseline accepts it with the same coin set and the same list of coin changes.
For `No64ByteTransactions` that is the whole argument: the revision is the baseline with one more test before `ConnectBlock`.

## 8. Compatibility class

The revision is a soft fork with the identity legacy projection (design record 0007, section 8.4).
It changes no encoding, and section 7 gives an equal coin set for every accepted block.

Its theorems are *block-level*, the label of design record 0012, section 8.
A block-level theorem is about `validateBlock` for one block on a supplied coin set and view.
It is not a claim about the network.
It says nothing about fork choice, convergence or liveness.

## 9. Theorem targets

The names are proposals.
Each theorem states its domain and hypotheses in its doc comment.
No target assumes a cryptographic property.
The signature verifier is a parameter of every block-level statement.

### 9.1 Framework

| Target | Statement with extension E5 |
| --- | --- |
| `validateBlockWith_baseline` | Unchanged. With the baseline value of every field, E5 included, `validateBlockWith` equals the embedded result of `validateBlock`. |
| `validateBlockWith_inactive` | The hypothesis also requires that the test of E5 accepts every transaction when `active` is false. |
| `validateBlockWith_restricts` | Unchanged in its hypotheses and its conclusion (section 7). |
| `validateBlockWith_congr` | The hypothesis also requires that the test of E5 accepts each transaction of the block. |
| `validateBlockWithActive_ok_e5` | New. If `validateBlockWithActive` accepts a block, the test of E5 accepts each transaction of the block, at its index and at the height of the context. |

The theorems of `RelativeLockTime` and of the two examples keep their statements.
Each one discharges the added hypothesis from the baseline value of the field.

### 9.2 Rule level

| Target | Statement |
| --- | --- |
| `encode_length` | The length of `Codec.encode tx` from the fields of `tx`. It is the sum of section 3.2, with the CompactSize length of each count and of each script length. In the baseline proof library. |
| `encode_length_eq_64_iff` | Let `tx` have at least one input and at least one output. Its base serialization has 64 bytes exactly when it has one input, one output, and scripts whose lengths have the sum 4. In the baseline proof library. |
| `size64_test_iff` | The test of the revision accepts `tx` exactly when `active` is false or the base serialization of `tx` does not have 64 bytes. |
| `coinbase_size64` | Let `checkTransaction` accept a coinbase of 64 bytes. Its `scriptSig` has 2, 3 or 4 bytes. |
| `coinbase_size64_bip34` | Optional. Let `checkBlock` accept a block, so its first transaction is a coinbase that `checkTransaction` accepts. Let `contextualCheckBlockBody` accept the block at a height `h` of at least 1,034,383. Let that first transaction have 64 bytes. Then `h` is below 2^23. The coinbase has one input and one output, its `scriptSig` is `coinbaseHeightPrefix h`, and its `scriptPubKey` is empty. |

The first two targets and the last two state section 3.2.

### 9.3 Block level

Write `revised active` for the revised `validateBlock` with the Boolean of the activation, and `baseline` for `validateBlock`.
The context holds the verifier, the two check flags, the view, the times, the coin set and the block.

| Target | Statement |
| --- | --- |
| `no64ByteTransactions_inactive_eq` | `revised false` equals the embedded `baseline` result, for every context. The equality covers each rejection and each result outside the model. |
| `no64ByteTransactions_restricts` | If `revised active` accepts a block with a result, `baseline` accepts it with the same result. For every `active` and context. |
| `no64ByteTransactions_eq` | The whole revision in three cases, for every context. If a check of `checksBeforeConnect` fails, `revised true` is the embedded `baseline` result. If the checks pass and a transaction has 64 bytes, `revised true` rejects with `size64 i`, where `i` is the first such index. If the checks pass and no transaction has 64 bytes, `revised true` is the embedded `baseline` result. |
| `no64ByteTransactions_eq_of_untouched` | The third case alone: for a block in which no transaction has 64 bytes, `revised true` equals the embedded `baseline` result. It is the instance of `validateBlockWith_congr`. |
| `no64ByteTransactions_enforced` | If `revised true` accepts a block, no transaction of the block has a base serialization of 64 bytes. The coinbase is a transaction of the block. |
| `no64ByteTransactions_strict` | A witness: a context where `baseline` accepts and `revised true` rejects with `size64`. The block is a made block whose coinbase has 64 bytes. |
| `no64ByteTransactions_use` | A witness: a context where `revised true` accepts and the rule runs. The predicate says that the block has at least one transaction, so the test read at least one size. The block is the mainnet block at height 1, on the genesis block as its view. |
| `no64ByteTransactions_softFork` | The framework's `SoftFork` for `revised` and `baseline`, from the four targets above it that it needs. Block-level. |
| `no64ByteTransactions_activation` | For every `Activation`: below the activation height, or with no height, the block-level revision equals `baseline`. From `Activation.isActive_lt` and `none_inactive`. |

`no64ByteTransactions_eq` is stronger than a congruence.
It says which blocks change, and not only which blocks cannot change.
A *changed block* is then exactly a block that the baseline accepts and that holds a 64-byte transaction.
So the candidate list of section 10.3 is the expected list of changed blocks, for a range whose blocks the baseline accepts.

The use witness runs with `fCheckPOW` false, so the kernel computes no scrypt digest.
The block at height 1 has one transaction, a coinbase, so the witness runs no signature check.

### 9.4 The Merkle corollaries

`branch_sound` concludes one of four statements for a transaction `t`, a branch, and the transaction list `ts` of a block (design record 0015, section 5.4):

1. `t` is the transaction of `ts` at the real position of the index.
2. `BranchCollision`: two named inputs have one digest.
3. The branch is shorter than the depth, and `EncodesInnerNode t ts`. The 64 bytes are the serialization of `t`, the transaction that the client holds.
4. The branch is longer than the depth, and `LeafEncodesBranchStep`. The 64 bytes are the serialization of a transaction `u` of the block.

The rule concerns the transactions of the block.
So it removes statement 4, and it does not remove statement 3.

Statement 3 does not say that `t` is in the block.
It says that the bytes of `t` are the two children of an inner node.
A sender can present such bytes for a block that follows the rule, so no rule about the block makes statement 3 false.
The client removes statement 3 with the length test on its own transaction, as before.

| Target | Statement |
| --- | --- |
| `not_leafEncodesBranchStep_of_length_ne_64` | Let no transaction of `ts` have a base serialization of 64 bytes. Then `LeafEncodesBranchStep ts t branch index` is false, for every `t`, branch and index. In the baseline proof library, beside `not_encodesInnerNode_of_length_ne_64`. |
| `no64ByteTransactions_branch_input` | Let `revised true` accept the block `b` with the Merkle check. Let the hash of `b` not be the mainnet genesis hash. Let the fold of the ID of `t` along the branch give `hashMerkleRoot` of the header of `b`. Then statement 1, 2 or 3 of `validateBlock_branch_input` holds. In statement 1, the base serialization of `t` does not have 64 bytes. |
| `no64ByteTransactions_branch_input_of_length_ne_64` | Take the same hypotheses, and let the base serialization of `t` not have 64 bytes. Then statement 1 or statement 2 holds. |

The second target follows from three results: the restriction, `validateBlock_branch_input`, and `no64ByteTransactions_enforced` with the first target.
Statement 1 of `validateBlock_branch_input` includes `InputsChecked` for a transaction that is not a coinbase, and the corollaries keep it.
The hypothesis about the genesis hash is that of `validateBlock_branch_input`.

**What the corollaries give a client.**
Design record 0015, section 5.5, lists three sources that remove statement 4.
Each one is outside a single branch: the block, the depth, or a second branch for the coinbase.
The rule is a fourth source.
At a height where the rule holds, the validation of the block makes the test on each transaction that the light client cannot make.

The length test of the client then has another meaning.
Under the baseline, a client that refuses a 64-byte transaction refuses a transaction that a block can hold.
Under the revision, the first corollary shows that no accepted block holds one.
So the test refuses no transaction of an accepted block.

**What the corollaries do not give.**
The client keeps the length test on its transaction.
`BranchCollision` stays in every conclusion, and DogeLib does not assume that it is false.
The corollaries take as a hypothesis that the revised rules accepted the block.
A header with enough work does not establish that hypothesis (design record 0015, section 7).
The corollaries say nothing about a block below the activation height.

The other obligations of the client do not change (design record 0015, section 5.3).
They are the bound on the index, and the position up to duplication.

### 9.5 Hypotheses and where a node enforces them

| Hypothesis | Used by | Where it is enforced |
| --- | --- | --- |
| The transaction has at least one input and one output. | `encode_length_eq_64_iff` | Core's `CheckTransaction` [R1], which `CheckBlock` runs on each transaction [R7]. `checkBlock` does the same in DogeLib. |
| The base serialization of the client's transaction does not have 64 bytes. | `no64ByteTransactions_branch_input_of_length_ne_64` | Not by a node. The client tests it on the transaction that it holds. |
| The revised rules accepted the block. | The corollaries of section 9.4 | Not by any software at the pin. It is the hypothesis that a network with the rule active would give for a block of its chain. No theorem of DogeLib states that. |
| The hash of the block is not the mainnet genesis hash. | The corollaries of section 9.4 | The client holds the header and can compare the hash. |
| The domain of design record 0010, section 3. | Every block-level target | As in that record. The revision adds no sum of amounts. |

The targets add no axiom and no trust assumption.
SOUNDNESS.md gets a subsection under *What the proofs say* for the block-level claim and the corollaries, with these hypotheses.

## 10. Evidence

Design record 0007, section 9, says that no Core behaviour exists for a proposal.
That holds here without the exception of design record 0012: the pin has no code of the rule, dormant or active.
So this record has no comparison with Core.
The evidence has three parts.

### 10.1 Known answers

Known answers run through the compiled code in `lake test`.
No expected value comes from DogeLib.

| Source | Content | Use |
| --- | --- | --- |
| P6 | 13 cases: a transaction, and whether it is valid under the rule of P5. The three valid cases have 61, 63 and 65 bytes without their witness data. Five cases are historical 64-byte transactions of Bitcoin. Four cases have witness data. | The size test on each case. The expected value is the field `valid` of the case. Stage 1 states which reader of DogeLib decodes each case, and lists a case that no reader decodes as not run. |
| Section 3.2, by hand | Made transactions of 63, 64 and 65 bytes. Each of the five pairs of script lengths for a transaction that is not a coinbase. Each of the three pairs for a coinbase. A transaction without inputs that has 64 bytes. | The size test on each transaction, and `checkTransaction` on each. The expected values come from the byte counts of section 3.2. |
| Made blocks, by hand | A block whose coinbase has 64 bytes. A block with a 64-byte transaction that is not a coinbase, which spends a made coin. The same blocks with one byte more in a script. A block at a height above 1,034,383 whose coinbase is the height prefix with an empty `scriptPubKey`. | `revised` and `baseline` on each block, in the proposal executable (section 10.2). The expected verdict of each block comes from the text of the rule. |

The cases of P6 are Bitcoin transactions.
They test the size of a serialization, which has the same form in Dogecoin.
They are no evidence about Dogecoin history.

### 10.2 The proposal executable

`dogelib-proposal-oracle` answers `block.validate` for the revision, with the argument of section 6.4.
`scripts/impact_run.py` takes the name `No64ByteTransactions` for its argument `--revision`.

The gate *Proposal oracle* gets these checks for the revision:

1. With no activation height, each `revised` object equals the baseline record.
2. The made blocks of section 10.1 give their hand-derived `revised` objects. A block with a 64-byte transaction is rejected by the rule, with the index of the transaction. The same block with one byte more is not a changed block.
3. `dogelib-oracle` refuses the argument.

The gate *Impact tools self-test* gets a planted candidate of this kind.
It is a made block in the form of a range request, with one 64-byte transaction.
The candidate script lists the block, and the executable changes it from accepted to rejected.

### 10.3 Historical impact and the count

The question is: which blocks of mainnet history get another verdict under the revision?
Design record 0011, section 10, defines the run.
Each block is judged on the historical state before it, with the revision active from height 0.

**The candidate script.**
A separate script lists the *candidate blocks* of a range before each run.
It reads the blocks of the range request and runs no DogeLib code.
A candidate is a block with a transaction whose base serialization has 64 bytes.
The script computes that size from the bytes of the block.

The script also counts.
For each range it writes the number of transactions and the number of 64-byte transactions.
It also writes the number of transactions of each size from 60 to 70 bytes.
The lane commits each list before the run of its range.
The lists of this revision are files of their own under `tests/proposals/no-64-byte-transactions/`.
The committed lists of the earlier revisions and the records of their runs keep their bytes.

The tools of the earlier runs read one path only.
`scripts/impact_run.py` takes the list of a range from `impact_candidates.list_path` and `impact_candidates.load`, which give `tests/proposals/impact/<range>.json`.
It reads the entry of the revision in the object `revisions` of that file.
So stage 3 changes both scripts:

- `impact_run.py` has `No64ByteTransactions` in `REVISIONS`, and so in the choices of `--revision`.
- The path and the loader of `impact_candidates.py` take the revision. For `No64ByteTransactions` they give the file of the range in the new directory. For each earlier revision they give the path of today.
- The file of the new directory has its own form, with the candidates and the counts of this section. The loader checks that form, and the run check of `impact_run.py` reads the candidates from it.
- `impact_run.py` still refuses a list that git does not track, in the new directory too.

`no64ByteTransactions_eq` shows that a block changes exactly when the baseline accepts it and it is a candidate.
The recorded baseline runs accept every block of the ranges.
So the expected changed blocks of a range are its candidates, all of them, and each change goes from accepted to rejected.
A range with an empty list has no changed block.

**Ranges.**
The runs use the ranges of the runs of `RelativeLockTime`:

| Range | Run | Stage |
| --- | --- | --- |
| Heights 0 to 10,000 (`genesis-10000`) | In CI, from the empty set. | 3 |
| The short range, heights 9,001 to 10,000 | In CI, from the snapshot at 9,000. | 3 |
| The ranges S, A, B, C, D, E1, E2, F and H | Recorded runs outside CI, each from its snapshot, on one core at low priority. | 4 |

The record proposes no other range.
Each recorded run has `--baseline`: the response without the `revised` objects must equal the response of `dogelib-oracle` to the same request.
Each run gets a record under `tests/proposals/impact/runs/`, as the gate *Impact run records* requires.

**Counts that the record can state today.**
A scan that is not yet in the repository gave two counts:

- Heights 0 to 155,000 hold 8,779,328 transactions. None has 64 bytes, and none has a size from 60 to 70 bytes.
- The eight ranges A, B, C, D, E1, E2, F and H and the 17 rule-change blocks hold 335,694 transactions. None has 64 bytes.

The repository cannot reproduce these counts today, so they are samples and not results.
The candidate script must reproduce them before a document other than this record states them.
Stage 3 runs the script on the 17 committed rule-change blocks.
Stage 4 runs it on the eight ranges, and on heights 0 to 155,000 when the maintainer supplies the blocks of those heights.
If a count of the script differs from a count above, the count of the script decides, and the pull request reports the difference.

If the samples hold, each candidate list of the ranges is empty, and no block of a run changes.
The record predicts no count for the chain above height 155,000 outside the ranges.
A count of the whole chain is a separate run of the maintainer.
The stage that records it states its source and its tool.

**What a result shows.**
A result is a statement about the blocks of the ranges.
The ranges above height 145,000 are a sample of the chain (design record 0011, section 10.4).
A result says nothing about unconfirmed transactions.
An empty report is not a compatibility proof. The proofs are the targets of section 9.

**Note of 2026-12-11, stage 4.**
Two details of the recorded runs differ from the text above.

First, six ranges did not run from their whole-set snapshots.
The machine of the runs no longer had the snapshots of A, B, C, D, F and H, or their requests and baseline responses.
The Core pass that writes them reads the chain from a node, and stage 4 uses no node.
So these six runs have the range request of the conformance corpus, with its *restricted coins* ([docs/conformance.md](../conformance.md#the-coins)).

The restricted coins are the coins of the snapshot whose transaction ID a block of the range names.
`validateBlock_restrict` shows that the baseline gives each block the same result on them as on the whole set.
The size test reads no coin, so `no64ByteTransactions_eq` gives the same for the revision.

The baseline of each of these runs is a response of `dogelib-oracle` to the same request.
Its results equal the committed expected results of the corpus, which the Core harness wrote.
The digest at the end of such a run is the digest of the restricted coins and their changes.
It is not the digest of the mainnet coin set.
S, E1 and E2 ran from their snapshots, as the table states.

Second, the count of 335,694 transactions is not the count of the eight ranges and the 17 rule-change blocks.
The eight ranges hold 485,456 transactions.
Fourteen of the 17 rule-change blocks are blocks of a range. The other three hold 117 transactions, so the distinct blocks hold 485,573 transactions.

335,694 is the count of those blocks without range A, plus the 24 transactions of the rule-change block at height 145,001.
Range A is part of heights 0 to 155,000, which the first count covers.
The candidate script reproduces both numbers under this reading.
It also reproduces the count of heights 0 to 155,000, from the blocks of heights 0 to 145,000 and of range A.
No transaction of any of these blocks has a size from 60 to 70 bytes.
[The recorded runs](../comparison-evidence.md#recorded-runs-of-no64bytetransactions) state each count.

## 11. Stages and exit conditions

Each stage is one lane with one pull request.
A stage that changes the statement of a framework theorem has `!` in its title.
Until stage 2 merges, COVERAGE.md labels the proposal as partial.

### Stage 1: extension E5 and the rule

The stage adds extension E5 to the layer, and the revision with its rule-level theorems.
It adds P5 and P6 to SOURCES.md, and the rows to COVERAGE.md.

1. The targets of section 9.1 are proved. The theorems of `RelativeLockTime` and of the two examples keep their statements.
2. The targets of section 9.2 are proved. `coinbase_size64_bip34` may wait for stage 2. If a target contradicts section 3.2, the pull request corrects the reading and says so.
3. `no64ByteTransactions_inactive_eq`, `no64ByteTransactions_restricts` and `no64ByteTransactions_enforced` are proved.
4. Known answers cover the first two rows of section 10.1.
5. The import check passes, and `check-decls` reaches every new module.

### Stage 2: the block-level soft fork and the Merkle corollaries

1. Every target of section 9.3 is proved. `no64ByteTransactions_softFork` has the label *block-level* in COVERAGE.md.
2. Every target of section 9.4 is proved.
3. SOUNDNESS.md has the subsection of section 9.5. The section of `docs/soundness/headers.md` on the client domain says what the revision changes for statement 4.
4. `docs/in-practice.md` has a worked example of the revision.
5. A model read of the definition against the sentence of P5 and section 3.2 is recorded under `docs/reviews/`.

### Stage 3: the executable, the candidate script and the runs in CI

1. The proposal executable answers for the revision, and the checks of section 10.2 pass.
2. The candidate script and its self-test exist. The self-test builds blocks with transactions of 63, 64 and 65 bytes, with hand-derived counts. It fails on each planted fault.
3. `impact_run.py` and `impact_candidates.py` have the changes of section 10.3. A self-test loads a tracked list of this revision from the new directory through the loader. It runs the run check on that list. It checks that the path of each earlier revision is the path of today. It also checks that no committed list under `tests/proposals/impact/` changes.
4. The script reproduces the count of the 17 rule-change blocks, or the pull request reports the difference.
5. The lists of `genesis-10000` and of the short range are committed before their runs. Both runs are CI gates. Every changed block is a candidate, every candidate is a changed block, and every change goes from accepted to rejected.

### Stage 4: the recorded runs and the counts

1. The nine ranges are S, A, B, C, D, E1, E2, F and H. The list of each range is committed before its run.
2. Each run is recorded with its builds, counts, time and memory, and with `--baseline`.
3. The counts of section 10.3 are reproduced with the candidate script, or the pull request reports each difference.
4. COVERAGE.md records each report in *Proposed revisions*, with the heights and the limits of section 10.3.

### Gates

Each stage adds its commands to the gate table of AGENTS.md and to `scripts/release_gates.json`.
The known answers run in `lake test`, and the made blocks run in the existing gates *Proposal oracle* and *Impact tools self-test*.
The record proposes these rows. The script names are proposals:

| Gate | Command | In CI | Stage |
| --- | --- | --- | --- |
| Size candidates self-test | `python3 -I scripts/test_size64_candidates.py` | `ci` / `tools` | 3 |
| Size count of the rule-change blocks | `python3 -I scripts/size64_candidates.py --blocks tests/block/mainnet-blocks/rule-changes --check` | `ci` / `tools` | 3 |
| Impact run to 10,000, `No64ByteTransactions` | The request of `genesis-10000`, then the candidate check, then `impact_run.py run --revision No64ByteTransactions --activation 0` with `dogelib-proposal-oracle` | `core` / `impact` | 3 |
| Impact run, short range, `No64ByteTransactions` | The same three steps for the range `short` | `core` / `impact` | 3 |
| Impact runs on the ranges, `No64ByteTransactions` | `impact_run.py run --revision No64ByteTransactions --activation 0 --baseline <response>` for each of S, A, B, C, D, E1, E2, F and H | No | 4 |

The gate *Impact run records* states its expected runs in the script.
Stage 4 adds the runs of this revision to that list.
In `scripts/release_gates.json`, each gate in CI goes under `run`, after the gates that make its inputs.
The gate of the recorded runs goes under `not_run`, with the reason that the runs need the snapshots of the Core pass.

## 12. Excluded

- Every other rule of P5.
- Every other proposal for the Merkle tree: a commitment to the depth, a rule on inner nodes, and another proof format.
- The choice of an activation height or mechanism, and signalling (design record 0007, section 7.4).
- The mempool, relay and mining policy. Section 3.3 reports policy facts only.
- A comparison with Core, a patched Core build, a node and a regtest network.
- A change to `branch_sound` or to any other baseline theorem statement.
- A claim about which transactions the mainnet chain holds, beyond the recorded counts of section 10.3.
- Testnet and regtest block rules, as in design record 0010.
- Fork choice, reorganization, convergence and liveness.
- An operation of the revision in `dogelib-oracle` or `Exports`.
- Rust extraction and refinement of the revision.
- The merits of the proposal.

## 13. Decisions

**Date:** 2026-12-11. **Decision maker:** Maintainer.
The maintainer adopted each proposal as its status states.

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | Form of this scope | A design record of its own, 0017, with one rule. | An amendment of design record 0012 or 0015. | Adopted |
| 2 | Name | `DogeLib.Proposals.No64ByteTransactions`. | `TransactionSizeNot64`. A name with "ConsensusCleanup", which names the whole of P5. | Adopted |
| 3 | Deciding source | The sentence of P5 for the rule. The reference implementation for the level of the test. The pin for the baseline and the serialization (section 2.3). | The reference implementation decides in every detail, with a registered identifier. | Adopted |
| 4 | Proposal documents | P5 and P6 by the commit of `bitcoin/bips` that last changed each file. The reference implementation is background and gets no identifier, because its pull request is open. | An identifier for the pull request at its head commit. | Adopted |
| 5 | Scope of the rules of P5 | The size rule alone. Another rule of P5 is another proposal with its own name. | One proposal for every rule of P5. | Adopted |
| 6 | Activation | One fixed height on mainnet through `Activation`, with no default. No notion of an applicable block (section 5). | A signalling model first. | Adopted |
| 7 | The extension | E5: a test of each transaction of the block, the coinbase included, in `validateBlockWithActive` between the four checks and `ConnectBlock` (section 6.2). | E2 widened to the coinbase inside `connectBlockWith`. It gives `connectChainWith` the rule. It does not test a block with the genesis hash, and it is not the level of the reference implementation. | Adopted |
| 8 | The order of the test | After the whole body check. A block that fails finality and the size test reports finality. | The size test inside the finality loop, as the reference implementation has it. That needs a copy of `contextualCheckBlockBody`. | Adopted |
| 9 | Result types of E5 | The rejections and reasons of the revision, as E4 has them, so that `BlockRevision` keeps its type parameters. | Two more type parameters for results at the level of `validateBlock`. Every use of `BlockRevision` then changes. | Adopted |
| 10 | The reject reason | The rule and the index, with no reason, score or code of Core. | The reason `bad-txns-size` of the reference implementation, with its score. | Adopted |
| 11 | Compatibility claim | Block-level `SoftFork` with the identity projection, one strictness witness and one use witness, and the exact form `no64ByteTransactions_eq`. | The restriction and the witnesses alone. | Adopted |
| 12 | The Merkle corollaries | The rule removes statement 4 of `branch_sound`. The length test of the client stays as a hypothesis, and the record says why (section 9.4). | A corollary without the length hypothesis. Statement 3 makes that statement false, so the record does not propose it. | Adopted |
| 13 | Baseline lemmas | `encode_length`, `encode_length_eq_64_iff` and `not_leafEncodesBranchStep_of_length_ne_64` in the baseline proof library. They have no content of the proposal. | All targets in the proposal library. | Adopted |
| 14 | Evidence | Known answers from P6 and by hand, made blocks in the proposal executable, and no comparison with Core (section 10). | A patched Core build as a second implementation. | Adopted |
| 15 | Ranges | `genesis-10000` and the short range in CI, and the nine ranges S, A, B, C, D, E1, E2, F and H as recorded runs. | A run of heights 0 to 145,000, which takes more than a day and adds no range of another kind. | Adopted |
| 16 | The counts | The two counts of section 10.3 are samples until the candidate script reproduces them. The script decides on a difference. | The counts as results of this record. | Adopted |
| 17 | Order of stages | The extension and the rule, then the block-level soft fork with the corollaries, then the executable with the runs in CI, then the recorded runs. | One lane for the Lean stages. | Adopted |

## 14. Remaining risks

| Risk | Mitigation |
| --- | --- |
| A reader concludes that a client needs no length test under the rule. | Section 9.4 and decision 12. The corollary without the client's test is not a target, and `docs/soundness/headers.md` says why in stage 2. |
| A block-level theorem is read as a soft-fork proof of the network. | The label of section 8 and its limits. Design record 0007, section 8.3, lists what a network claim adds. |
| The corollaries are read as a statement about mainnet today. | Section 9.5. The hypothesis that the revised rules accepted the block is not established by any software at the pin. |
| The extension changes the layer for `RelativeLockTime` or for the examples. | The field has a baseline value, and `validateBlockWith_baseline` is proved with it. The existing theorems keep their statements (stage 1, condition 1). |
| The reading of section 3.2 is wrong in a detail, such as a CompactSize length. | The targets of section 9.2 state it. Stage 1 proves them or corrects the section. The hand-made known answers have each pair of lengths. |
| The kernel cannot evaluate `validateBlock` on the real block of the use witness in acceptable time. | The block has one transaction and no signature check, and the witness has `fCheckPOW` false. If it is still too slow, the lane uses a made block, and the pull request says so. |
| The soft-fork theorem holds for a revision that rejects everything. | The use witness, `size64_test_iff` and `no64ByteTransactions_eq`, which gives the result of the revision on every block. |
| The Lean rule and the candidate script share a misreading of the size. | The script computes the size from the bytes of the block, without DogeLib code. P6 gives 13 cases from another project. |
| The counts of a scan that is not yet in the repository are read as results. | Section 10.3 and decision 16. No other document states a count before the script reproduces it. |
| An empty report is read as proof that activation changes nothing. | Section 10.3. The ranges are a sample above height 145,000, and unconfirmed transactions are outside every count. |
| A Dogecoin implementation of the rule later differs from the revision, in its order or its reason. | Sections 2.3 and 6.2 record the two choices. Another rule gets another name (design record 0007, section 5). |
| The record is read as support for activation. | Sections 1 and 12. The record names the proposal and its source, and it takes no position. |

This record changes no pin, and it asks for no exception to the trust policy.
It changes no baseline definition and no agreed theorem statement.

Three of its decisions need the maintainer.
Decision 7 changes the layer of design records 0011 and 0012.
Decision 13 adds theorems to the baseline proof library for a proposal's use.
Decision 14 accepts a proposal with no comparison with Core.

Adoption of the record establishes no target theorem, and it does not authorize the merge of a later implementation.
