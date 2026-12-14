# DogeLib in practice

This guide shows how to use DogeLib for security work on Dogecoin and to check a proposed revision of its rules.
Each section has a worked example.
A theorem, a known answer or a command that you can run supports each example.
[SOUNDNESS.md](../SOUNDNESS.md) states what each theorem assumes, and [COVERAGE.md](../COVERAGE.md) lists the evidence for each operation.

The guide describes methods, not a plan of work.
It does not report a new finding.

## Two questions

Security work on a consensus rule asks two different questions:

1. Does the implementation behave as the specification says?
2. Does the specified behaviour give the safety property that we want?

DogeLib answers the first question with three kinds of evidence:

- Comparisons with Dogecoin Core run the oracle and Core's own code at the pinned revision on the same requests ([docs/core-harness.md](core-harness.md#the-core-harness)).
- Known answers from independent sources run through the compiled specification (`lake test`).
- Refinement theorems relate another implementation to the specification, such as `decode_refines` for the Rust CompactSize reader ([docs/soundness/serialization.md](soundness/serialization.md#rust-bounded-compactsize-reader)).

These kinds of evidence compare two descriptions of the same rule.
So agreement between Lean and Core is a compatibility claim, not a safety property.
Lean and Core can agree on a rule that is unsafe.

The second question needs a property that you state independently of the rule.
For example, `multisigRecovery_sound_coreVerifier` states a property of the multisig-with-recovery template.
Under the hypotheses of `MultisigRecoverySpend`, an accepted spend satisfies the ordinary branch or the recovery branch ([worked property](soundness/script.md#script-worked-property-multisig-with-recovery)).
The [README](../README.md#try-it) runs one signed spend of that template through the oracle, and Core's recorded verdict for it is also `OK`.
The comparison answers the first question for that spend.
The theorem answers the second question for every spend in its domain.

The three activities give different information when they fail:

| Activity | Question | A failure means |
| --- | --- | --- |
| Comparison with Core | Do Lean and Core give the same result on this input? | A disagreement to investigate: the Lean model, the C++ code, the harness or an assumption can be wrong |
| Property check | Does this behaviour satisfy the stated property? | The property is false for this input, or its input domain needs a correction |
| Lean proof | Does the property hold on every input in its domain? | Nothing by itself: a proof attempt that does not succeed is not evidence of a bug |

The sections below apply these activities to an invented revision with a planted fault, to a revision with a public proposal, to a known property of the baseline and to a comparison with Core.

## Vetting a proposed soft fork: a planted fault

A *soft fork* only restricts acceptance: every input that the revised rules accept, the baseline rules also accept.
[Design record 0007](design/0007-proposed-revisions.md) gives DogeLib's framework for this claim.
This section applies the framework to an invented rule with a deliberate fault.
The rule is in `ProposalExamples.ExampleFaultyLocktime`, a test-only library under `tests/`, and it is not a proposal for Dogecoin.

### The rule

At the pin, `OP_NOP4` (`0xb3`) does nothing.
Core's `EvalScript` gives an error for it only with the flag `SCRIPT_VERIFY_DISCOURAGE_UPGRADABLE_NOPS` (SOURCES.md D3, `src/script/interpreter.cpp`, lines 429 to 435).
`OP_CHECKLOCKTIMEVERIFY` is `OP_NOP2`, and `OP_CHECKSEQUENCEVERIFY` is `OP_NOP3`, so `OP_NOP4` is free.

The invented rule makes `OP_NOP4` a lock-time check with the checks and errors of `OP_CHECKLOCKTIMEVERIFY` (D3, lines 360 to 390).
The module has two variants of the rule:

- `Variant.faulty` pops the operand after a successful check. This pop is the planted fault.
- `Variant.corrected` keeps the operand on the stack, as `OP_CHECKLOCKTIMEVERIFY` does.

Both variants take `active : Bool`.
With `active` false, or in a branch that does not execute, `OP_NOP4` stays a NOP.

### The counterexample

The counterexample is the previous `scriptPubKey` `51 52 b3 51 87`, that is, `OP_1 OP_2 OP_NOP4 OP_1 OP_EQUAL`.
The spending transaction has `nLockTime` 2 and one input with `nSequence` `0xfffffffe` and an empty `scriptSig`.
The flags are 0, so the flag that discourages upgradable NOPs is clear.

The operand 2 and the lock time 2 both lie below 500,000,000, 2 ≤ 2, and the sequence is not final.
So the lock-time check passes.
The stacks list their items from the bottom to the top:

| Step | Baseline: `OP_NOP4` is a NOP | Faulty rule |
| --- | --- | --- |
| `OP_1`, `OP_2` | `[1, 2]` | `[1, 2]` |
| `OP_NOP4` | `[1, 2]` | The check passes and pops 2: `[1]` |
| `OP_1` | `[1, 2, 1]` | `[1, 1]` |
| `OP_EQUAL` | `[1, false]` | `[true]` |
| Result | Rejected with `EVAL_FALSE` | Accepted |

The faulty rule accepts a spend that the baseline rejects, so it is not a soft fork.

`faulty_counterexample` proves both results for the Lean definitions:

```lean
theorem faulty_counterexample :
    baselineSpend (spendArgs 2 counterexampleScript) = .rejected .evalFalse ∧
      revisedSpend .faulty true (spendArgs 2 counterexampleScript) = .accepted
```

The baseline verdict is Core's verdict too.
The commands below send the counterexample, and a lock-time spend that the next subsection uses, to the oracle and to the Core harness:

```bash
lake build dogelib-oracle
scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness
tx=0100000001$(printf '00%.0s' $(seq 32))ffffffff00feffffff0002000000
for script in 5152b35187 0102b37551; do
  printf '{"id":"%s","op":"script.verify_legacy","tx_hex":"%s","input_index":0,"prevout_script_hex":"%s","flags":0,"checker":"transaction"}\n' \
    "$script" "$tx" "$script"
done > requests.jsonl
.lake/build/bin/dogelib-oracle < requests.jsonl
build/core-harness/core-oracle < requests.jsonl
```

`tx` is the spending transaction: version 1, one input with a null outpoint, no outputs and lock time 2.
Both programs reject `5152b35187` with `EVAL_FALSE` and accept `0102b37551` with `OK`.
The oracle has no operation for a proposal (design record 0007, section 9).
The test executable `proposal-replay` runs the revised rule on the same requests, and Core never runs it:

```bash
lake build proposal-replay
.lake/build/bin/proposal-replay ExampleFaultyLocktime faulty --active < requests.jsonl
```

The active faulty rule accepts `5152b35187` and rejects `0102b37551` with `INVALID_STACK_OPERATION`.
The campaign uses this program to search for the counterexample without the hand-written case ([docs/campaign.md](campaign.md#the-planted-proposal-search)).

### The theorems that refute the claim

The framework gives the soft-fork requirement a precise form.
`RestrictsAcceptance` says that for every `active` and every input, if the revision accepts, the baseline accepts.
`SoftFork` needs that property and three more, which the next subsection lists.

These theorems in `ProposalExamples.ExampleFaultyLocktime.Proofs.Witnesses` refute the claim for the faulty rule:

- `faulty_not_restrictsAcceptance`: the faulty spend predicate does not restrict acceptance. The counterexample is the witness.
- `faulty_not_softFork`: for every use predicate, the faulty spend predicate is not a `SoftFork` of `verifyLegacySpend`.
- `faulty_incompatible`: the faulty rule is an `Incompatible` change. It also rejects a spend that the baseline accepts (`faulty_strict`), so it changes acceptance in both directions.

The fault is visible before any script runs.
`Restricts step₁ step₀` says that every successful step of `step₁` is a successful step of `step₀` with the same state.
A restricting step can reject where the baseline step succeeds, but it cannot change the state of a success.
The faulty step succeeds at `OP_NOP4` with the stack `[1]`, and the baseline step succeeds with `[1, 2]` (`faultyStep_pops`).
So `faultyStep_not_restricts` proves that the faulty step does not restrict the baseline step.

### The corrected rule

The corrected rule keeps the operand.
`correctedStep_restricts` proves that its step restricts the baseline step, for every `active`, checker and flag set.
The framework theorem `verifyScript_of_restricts` then lifts that step property through `scriptSig`, `scriptPubKey` and the P2SH redeem script.

`corrected_softFork` proves the four requirements of `SoftFork` for the corrected spend predicate.
Each requirement of a soft fork has a statement in the framework and a theorem in the example:

| Requirement | Framework statement | Theorem for the corrected rule |
| --- | --- | --- |
| Before activation, the results equal the baseline results | `InactiveEq`: with `active` false, every result equals the baseline result, including each rejection and each unsupported result | `inactiveEq .corrected` |
| If the revision accepts, the baseline accepts | `RestrictsAcceptance`, for every `active` and input | `corrected_restrictsAcceptance` |
| After activation, the rule is enforced | `StrictnessWitness`: an input that the baseline accepts and the active revision rejects | `corrected_strict`: `0102b37551` with lock time 1 gives `UNSATISFIED_LOCKTIME` |
| The intended construction works | `UseWitness`: an input that the active revision accepts, on which the redefined rule runs | `corrected_use`: `0102b37551` with lock time 2 is accepted |

The two witnesses are necessary.
A rule that rejects every input satisfies `RestrictsAcceptance`, so it is safe only because it cannot be used.
The use witness excludes that case.
The faulty rule also breaks the usual lock-time construction `<n> OP_NOP4 OP_DROP`.
It rejects `0102b37551` with lock time 2, because the pop leaves an empty stack for `OP_DROP` (a known answer in `tests/KnownAnswers/Proposals/ExampleFaultyLocktime.lean`).

Activation has two levels in the framework.
At the rule level, each theorem holds for every value of `active`, so it holds whatever the activation mechanism is.
At the block level, `Activation` gives each network one activation height or none.
`Activation.isActive_lt` and `Activation.isActive_mono` prove that the activation is false below that height and monotone above it ([docs/soundness/proposals.md](soundness/proposals.md#proposed-revisions-the-framework)).
The example defines no `Activation` value, because no network activates it.

### What the example establishes

Most theorems of the example are *Script-local*: each is about one call of `verifyScript` or `verifyLegacySpend`.
`block_inactive`, `block_congr` and `corrected_block_restricts` are block-level: each is about one block on a supplied coin set and chain view ([docs/soundness/proposals.md](soundness/proposals.md#proposed-revisions-the-block-level)).
A soft-fork claim about the network also needs a statement about a chain and a legacy projection, which DogeLib does not have (design record 0007, section 8.3).

The known answers run both variants through the compiled code on 13 `verifyScript` cases and 4 spends.
A person derived each expected result by hand from Core's rules.
`lake test` prints this line for them:

```text
ExampleFaultyLocktime: 13 verifyScript cases and 4 spend cases, 0 failures
```

The module is also a test of the framework: if a change to the framework stops it from refuting the faulty rule, the build fails.

## Vetting a public proposal: relative lock time

The planted fault is an invented rule. This section applies the same activities to rules with a public proposal for Dogecoin.
`DogeLib.Proposals.RelativeLockTime` states the three rules that Bitcoin deployed together as CSV: BIP 113, BIP 112 and BIP 68 ([design record 0012](design/0012-relative-lock-time.md)).
Discussion 3509 of `dogecoin/dogecoin` proposed their activation (SOURCES.md, P4).
DogeLib takes no position on that proposal.

Dogecoin Core 1.14.9 holds the code of the three rules.
Their version-bits deployment cannot activate on a mainnet header chain whose headers pass `checkBlockHeader` (`csv_never_lockedIn`).
So the revision defines no new rule text. It turns on Core's dormant branches:

| Rule | What the revision changes at the block level |
| --- | --- |
| BIP 113 | The lock-time cutoff of a block is the median time past of its predecessor, not the time of the block. |
| BIP 112 | The script flags of a block have `SCRIPT_VERIFY_CHECKSEQUENCEVERIFY`, so opcode `0xb2` is `OP_CHECKSEQUENCEVERIFY` and not `OP_NOP3`. |
| BIP 68 | Each transaction that is not a coinbase passes `sequenceLocks`: the sequence of an input can state a relative lock time. |

### One coin, three blocks

The witnesses of the revision use one coin script, `01 01 b2`: a push of the operand 1, then opcode `0xb2`.
Under the baseline the opcode does nothing, the script leaves the true item `01`, and any transaction can spend the coin.
Under the revision the script says: the spending input has a relative height lock of at least 1 block.

Each block below is a made block at height 145,000, and none is a block of mainnet.
Its second transaction spends the coin with an empty `scriptSig`.

| Block | Coin height | Version | Sequence | Baseline | Active revision |
| --- | ---: | ---: | ---: | --- | --- |
| `opcodeBlock 1` | 1 | 1 | 1 | Accepted | Rejected by the opcode: `UNSATISFIED_LOCKTIME`, a failure that is not mandatory |
| `opcodeBlock 2` | 1 | 2 | 1 | Accepted | Accepted |
| `lockBlock` | 144,999 | 2 | 2 | Accepted | Rejected by the sequence lock: `bad-txns-nonfinal` |

Trace the three rows through Core's code (SOURCES.md, D3 and D114):

1. **Version 1.** `CheckSequence` fails when the transaction version is below 2. The second script run, without the flags that are not mandatory, passes. So Core's reason is `non-mandatory-script-verify-flag`.
2. **Version 2, sequence 1, coin at height 1.** The opcode compares the operand 1 with the sequence 1, and passes. The sequence lock asks for `1 + 1 ≤ 145000`, and passes.
3. **Version 2, sequence 2, coin at height 144,999.** The opcode would pass, because the operand 1 is at most the sequence 2. The sequence lock runs first, and it asks for `144999 + 2 ≤ 145000`. That is false, so the lock is one block short.

The kernel checks each row: `opcode_strict`, `opcode_use` and `sequence_strict` are theorems about `validateBlock` and the revision on these blocks.

### The three activities

**A proof for every block.** `relativeLockTime_softFork` states the soft-fork claim at the level of one block, with four parts:

- With the revision inactive, the result equals the baseline result, for every block and context.
- Every block that the revision accepts, `validateBlock` accepts, with the same coin set.
- For each rule, one block that the baseline accepts and the revision rejects.
- For each rule, one block that the revision accepts and on which the rule runs.

The last two parts matter. A revision that rejects every block also restricts acceptance.

**A property that a user wants.** The soft-fork claim says nothing about what a lock achieves.
`relativeLock_enforced` states it for the coin script above, and for every script of that form.
Suppose that the active revision accepts an applicable block, and that an input of a transaction that is not a coinbase spends a coin with a script of this form:
a push of an operand of at most 5 bytes, then `0xb2`, then a script without `0xb2`.
Let the `scriptSig` of the input have no `0xb2`, and let the operand have bits 31 and 22 clear. Let `d` be the low 16 bits of the operand.
Then the block is at least `d` blocks above the coin.
The bound is `d`, and not the whole operand: the rule masks both values with `0x0040ffff`. The operand 65,537 has `d` equal to 1.

For `01 01 b2` that means: no accepted block spends the coin in the block that creates it.
The proof joins two rules. The opcode bounds the sequence of the input, and the sequence lock bounds the depth of the coin.
Neither rule gives the property alone: without BIP 68, a sequence is a number that nothing compares with the chain.
`relativeLock_enforced_time` is the property for an operand with bit 22 set, with median times past in the place of heights.

**A comparison with Core's own code.** No Core behaviour exists for an invented rule. For this revision Core's code exists, and only its activation state never occurs.
The Core harness can seed that state, and Core's own `ContextualCheckBlock` and `ConnectBlock` then run the three rules.
This evidence has its own label, and it is not a comparison of the baseline:

```bash
python3 -I scripts/compare_csv_forced.py --made-only .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle build/core-harness/core-oracle
```

```text
Core at e0a1c15 with the CSV state forced to ACTIVE, against the proposed revision RelativeLockTime (the BIP 113 cutoff, the BIP 112 opcode and the BIP 68 sequence locks).
sequence locks, made blocks: 61 agree with the hand-derived results (ancestorOutsideView 2, bad-txns-BIP30 1, bad-txns-nonfinal 23, coinAboveBlock 4, heightOutOfDomain 4, valid 27)
This state does not occur on mainnet (csv_never_lockedIn).
```

The known answers of `lake test` are a third source: a person derived each of them from the text of the BIPs and from Core's code, on each side of every boundary.

### A result outside the model

The specification does not give a verdict on every input.
`sequenceLocks` returns one of three reasons where it cannot follow Core: `ancestorOutsideView`, `coinAboveBlock` and `heightOutOfDomain`.
For example, a time lock on a coin above the block makes Core read the median time of the block itself, or dereference a null pointer.
Such a result is never a rejection. The restriction theorem reads accepted blocks alone, so it says nothing about these inputs.
In the comparison, the harness does not let Core make such a read, and both programs must name the same reason.

### What the example establishes

Every theorem here is *block-level*: it is about one block, or a supplied list of blocks, on a supplied coin set and chain view ([docs/soundness/proposals.md](soundness/proposals.md#proposed-revisions-relativelocktime)).
None is a soft-fork claim about the network, and none says anything about fork choice, convergence or liveness.
The comparison shows that the Lean rules equal Core's dormant code on its requests.
It does not show that the rules are right for Dogecoin, and it is not evidence about mainnet.
A count of changed blocks on mainnet history is another activity, with its own limits (design record 0012, section 10.3).

## Vetting a rule without Core code: no transactions of 64 bytes

The rules of the section above exist in Core's code. This section applies the activities to a rule that Core at the pin does not have.
`DogeLib.Proposals.No64ByteTransactions` states one rule of BIP 54 (SOURCES.md, P5): a transaction whose base serialization has exactly 64 bytes is invalid ([design record 0017](design/0017-no-64-byte-transactions.md)).
DogeLib takes no position on the activation of this rule.

The reason for the rule is in the Merkle tree of a block.
An inner node is the double SHA-256 digest of 64 bytes, the two digests below it.
A transaction ID is the digest of a base serialization.
So a transaction of 64 bytes has the form of the input of an inner node, and a Merkle branch cannot tell the two apart.

### Which transactions the rule concerns

The first question about a rule is its object.
`Transaction.encode_length_eq_64_iff` answers it from the serialization. Take a transaction with at least one input and at least one output. It has 64 bytes exactly when it has one input, one output, and scripts whose lengths have the sum 4.
The fixed parts take 60 bytes.

| Transaction | `scriptSig` | `scriptPubKey` | Bytes | Baseline `checkTransaction` | Active revision |
| --- | ---: | ---: | ---: | --- | --- |
| A spend | 2 | 2 | 64 | Accepted | Rejected |
| A spend | 2 | 1 | 63 | Accepted | Accepted |
| A coinbase | 4 | 0 | 64 | Accepted | Rejected |
| A coinbase | 1 | 3 | 64 | Rejected: `bad-cb-length` | Not reached in a block |

A coinbase is an object of the rule too (`coinbase_size64`).
From the height 1,034,383, the coinbase `scriptSig` starts with the height, in 4 bytes below height 2^23.
`coinbase_size64_bip34` shows that a coinbase of 64 bytes then has those 4 bytes as its whole `scriptSig` and an empty `scriptPubKey`.

### The activities

**A proof for every block.** `no64ByteTransactions_softFork` states the soft-fork claim at the level of one block, with the four parts of the section above.
`no64ByteTransactions_eq` states more: the result of the active revision on every block.
The revision rejects a block with the index of its first transaction of 64 bytes, when the checks before `ConnectBlock` pass.
On every other block it is the baseline.

So acceptance differs exactly on a block that `validateBlock` accepts and that holds a transaction of 64 bytes.
One more verdict changes: where the checks pass and `validateBlock` gives a result outside the model, the revision rejects such a block.

Both witnesses are made blocks at height 145,000, and neither is a block of mainnet:

| Block | Coinbase | Baseline | Active revision |
| --- | --- | --- | --- |
| `sizeBlock 2` | 64 bytes | Accepted | Rejected: `RevisionError.size64 0` |
| `sizeBlock 0` | 62 bytes | Accepted | Accepted |

**A property that a user wants.** The user of this rule is a client that checks a Merkle branch.
`branch_sound` gives such a client four statements, and two of them name 64 bytes ([the soundness of a Merkle branch](soundness/headers.md#soundness-of-a-merkle-branch)).
In statement 3 the 64 bytes are the transaction that the client holds.
In statement 4 they are a transaction of the block, which the client does not hold.

`no64ByteTransactions_branch_input` shows what the rule gives: for a block that the active revision accepted, statement 4 is false.
It also shows what the rule does not give.
Statement 3 stays, because it does not say that the transaction of the client is in the block.
A sender can present 64 bytes that are two nodes of the tree of a block that follows the rule.
So the client keeps its own length test, and `no64ByteTransactions_branch_input_of_length_ne_64` then leaves membership or a named collision.

A first reading of the rule can miss this point.
"No block holds a transaction of 64 bytes" does not give "a branch needs no length test".
The theorem statement shows the difference, because the transaction of the client and the transactions of the block are separate variables.

**A comparison.** No Core behaviour exists for this rule, so no comparison with Core supports a verdict of the revision.
The known answers come from two sources that are not DogeLib. They are the 13 size cases of BIP 54 (SOURCES.md, P6), and byte counts derived by hand from Core's serialization code.

```bash
lake test
```

```text
Proposals No64ByteTransactions: 13 cases of BIP 54 and 18 made transactions, 0 failures
```

The cases of BIP 54 are Bitcoin transactions.
They test the size of a serialization, and they are no evidence about Dogecoin history.

**A run on history.** Which blocks of mainnet does the rule reject?
`scripts/size64_candidates.py` answers from the bytes of the blocks, without DogeLib code.
It lists each block with a transaction of 64 bytes, and it counts the transactions of each size from 60 to 70 bytes.
This command checks its committed count of the 17 rule-change blocks:

```bash
python3 -I scripts/size64_candidates.py --blocks tests/block/mainnet-blocks/rule-changes --check
```

```text
rule-changes: heights 144998 to 3464752, 17 blocks, 674 transactions, 0 of 64 bytes, 0 candidate blocks
```

The proposal executable then runs the revision on a range, active from height 0, and `scripts/impact_run.py` compares the changed blocks with the list.
Every changed block must be a candidate, and every candidate must be a changed block.
CI runs heights 0 to 10,000 in this way.
Those heights hold 155,931 transactions, none has 64 bytes, and no block changes.
Recorded runs outside CI did the same on nine ranges up to height 5,050,000, and no block changed ([recorded runs](comparison-evidence.md#recorded-runs-of-no64bytetransactions)).

The result is a statement about those blocks.
It says nothing about a later height or about an unconfirmed transaction, and an empty list is not a compatibility proof.
The proof is `no64ByteTransactions_softFork`, and the run is evidence about history that the proof does not give.

## Vetting a rule of the header: a bound on the AuxPoW coinbase branch

The rule of the section above reads a transaction. This section applies the activities to a rule that reads the header of a block.
`DogeLib.Proposals.AuxPowCoinbaseBranchBound` states one rule: from an activation height, a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes ([design record 0018](design/0018-auxpow-coinbase-branch-bound.md)).
No public document states the rule for Dogecoin, and Core at the pin has no code of it.
DogeLib takes no position on the activation of this rule.

The header of a merge-mined block carries an auxiliary proof of work (AuxPoW).
The AuxPoW holds a parent block header, a transaction of the parent block, and two Merkle branches.
The *coinbase branch* connects that transaction to the Merkle root of the parent header.
The *chain branch* connects the hash of the Dogecoin block to a root in the script of that transaction.
Core rejects a chain branch of more than 30 hashes, and it has no bound for the coinbase branch (SOURCES.md, D55, line 90).

### The premise is a statement about the baseline

The rule has a premise: the baseline accepts a coinbase branch of every length.
A premise about the baseline can be a theorem about the baseline, with no content of the proposal.
`AuxPow.check_pad` is that theorem ([what the check does not bound](soundness/headers.md#what-the-check-does-not-bound)).
Take a payload that `AuxPow.check` accepts, and add hashes at the end of its coinbase branch.
Set the Merkle root of its parent header to the fold along the longer branch.
`AuxPow.check` accepts the changed payload.

The theorem also shows its own limit.
The changed Merkle root changes the scrypt digest of the parent header, and Core tests that digest before the check.
So the theorem is about `AuxPow.check`, and not about the acceptance of a header by a node.

### The activities

**A proof for every block.** `auxPowCoinbaseBranchBound_softFork` states the soft-fork claim at the level of one block.
`auxPowCoinbaseBranchBound_eq` states the result of the active revision on every block.
When the checks before `ConnectBlock` pass and the hash is not the genesis hash, the revision rejects a block whose coinbase branch has more than 30 hashes.
On every other block it is the baseline.

Both witnesses are made blocks at height 371,337, the first height where a mainnet header can carry an AuxPoW.
Neither is a block of mainnet:

| Block | Coinbase branch | Baseline, `fCheckPOW` false | Active revision | `AuxPow.check` on its AuxPoW |
| --- | ---: | --- | --- | --- |
| `branchBlock 31` | 31 hashes | Accepted | Rejected: `RevisionError.coinbaseBranchTooLong 31` | Accepted |
| `branchBlock 30` | 30 hashes | Accepted | Accepted | Accepted |

**The limit of a witness.** The kernel computes no scrypt digest, so both witnesses have `fCheckPOW` false.
With that flag false, `validateBlock` does not run the header check, and it accepts a block whose header has any AuxPoW.
So the first row shows a strict restriction of that baseline alone.
It does not show that the rule rejects a header that a node at the pin accepts.

The record divides the strictness evidence into three parts for this reason (section 6.6):

1. A rule-level statement: `AuxPow.check` accepts the AuxPoW of each witness, with the hash and the chain ID of its header. It is the last column of the table. The kernel evaluates the check once, on the payload with an empty branch, and `AuxPow.check_pad` gives it for 30 and for 31 hashes.
2. The block-level witness with `fCheckPOW` false: the first three columns.
3. A mined block, whose parent header has a scrypt digest that meets the target. The compiled code and the Core harness judge it with both flags true. The committed block with 31 hashes is that part: Core's code at the pin accepts it, and the active revision rejects it ([the mined AuxPoW blocks](comparison-evidence.md#the-mined-auxpow-blocks)). It is one header, and it is a made block with another predecessor than the witness.

No theorem joins the three parts, because no theorem evaluates scrypt.
A reader who needs the claim "a node at the pin accepts a header that the rule rejects" needs part 3.

**A property that a user wants.** A user of this rule is a client that checks headers on its own index.
`auxPowCoinbaseBranchBound_path_checked` gives such a client a result for a path that its call of the revised sequence added.
Each header at an active height has no AuxPoW or a coinbase branch of at most 30 hashes.
`auxPowCoinbaseBranchBound_path_folds` adds that the two branches of each such AuxPoW have at most 60 hashes together.

A first reading of the rule can miss what the client does not get.
"A long branch is invalid" does not give "a long branch costs no work".
On both paths the test runs after `AuxPow.check`, so a header with a long branch is folded before the rule rejects it.
The bound of 60 holds for an accepted header, and the theorems bound no work of a rejected call ([what the revision gives on each path](soundness/headers.md#what-auxpowcoinbasebranchbound-gives-on-each-path)).
`checkBounded` states the other place of the test, before the two folds, and `checkBounded_eq_ok_iff` shows that both places accept the same payloads.

**A comparison.** No Core behaviour exists for the rule, so no comparison with Core supports a verdict of the revision.
The known answers are eight made headers with verdicts that come from the sentence of the rule, by hand:

```bash
lake test
```

```text
Proposals AuxPowCoinbaseBranchBound: 8 made headers, 0 failures
```

They run the test alone, for both values of `active` and on both paths.
The headers are not valid Dogecoin headers, and no case runs a header check.

**A run on history.** Which headers of mainnet does the rule reject?
`scripts/auxpow_branch_counts.py` answers from the bytes of the headers, without DogeLib code.
It counts the headers for each length of the two branches, and it lists each header whose coinbase branch has more than 30 hashes.
This command checks its committed count of one full-header fixture:

```bash
python3 -I scripts/auxpow_branch_counts.py --headers tests/block/mainnet-bip65-full-headers --check
```

```text
mainnet-bip65-full-headers: heights 3464739 to 3464760, 22 headers, 22 with an AuxPoW, 0 candidates
  coinbase branch, headers by length: {"0": 1, "2": 1, "5": 5, "6": 1, "7": 7, "8": 2, "9": 5}, largest 9 at 3464740
  chain branch, headers by length: {"0": 13, "3": 1, "4": 7, "6": 1}, largest 6 at 3464756
```

The proposal executable then runs the revision on a range, active from height 0, and `scripts/impact_run.py` compares the changed blocks with the list.
CI runs range B in this way: heights 370,337 to 372,336, which hold the first mainnet headers with an AuxPoW.
959 of its 2,000 headers have an AuxPoW, the longest coinbase branch has 7 hashes, and no block changes.
Recorded runs outside CI did the same on six later ranges up to height 5,050,000, and no block changed ([recorded runs](comparison-evidence.md#recorded-runs-of-auxpowcoinbasebranchbound)).

The count needs headers alone, so the tool can also read them from a node.
One run read the 6,028,664 headers of mainnet heights 371,337 to 6,400,000 ([the count from a node](comparison-evidence.md#the-count-of-mainnet-from-height-371337)).
No coinbase branch has more than 30 hashes. The longest has 14 hashes, first at height 2,962,087.
The count is evidence about the full headers that one node returned: a block hash covers the 80 bytes of a header, and not the branches of its AuxPoW.
So the bound of 30 is above the longest branch of those heights by 16 levels of a tree.

The results are statements about past headers.
A past header does not show what the software of a miner does next.
An empty list is not a compatibility proof. The proof is `auxPowCoinbaseBranchBound_softFork`, with the limit of its witnesses above.

## A property that the baseline violates: the duplicate Merkle leaf

The first question asks whether DogeLib agrees with Core.
A safety property can fail even where the two agree.
The Merkle root of a block's transactions is an example.

A reader can expect that two different lists of transaction IDs give different Merkle roots, unless double SHA-256 has a collision.
Core's Merkle tree does not have this property.
When a level has an odd number of hashes, Core pairs the last hash with itself.
So the lists `[A, B, C]` and `[A, B, C, C]` have the same root, with no collision.

The equal roots are a known historical issue, CVE-2012-2459, and they are not a finding of DogeLib.
The comment at the top of Core's `src/consensus/merkle.cpp` describes it (D42).

### The theorem

`computeMerkleRoot_duplicate_last` in `DogeLib.Block.Proofs.Merkle` states the property for the Lean definitions:

```lean
theorem computeMerkleRoot_duplicate_last (pre : List Hash256) (last : Hash256) (ne : pre ≠ [])
    (even : pre.length % 2 = 0) :
    computeMerkleRoot (pre ++ [last, last]) = ⟨(computeMerkleRoot (pre ++ [last])).root, true⟩
```

For every nonempty prefix of even length, the list with its last leaf repeated has the same root, and it sets the mutation flag.
The proof uses two lemmas of the same module:

- `merkleLevel_duplicate_last`: the next level is the same before and after the duplication of the unpaired last leaf.
- `merkleMutated_of_equal`: an equal aligned pair of leaves sets the mutation flag.

### The known answer and the comparison

`tests/block/merkle.json` comes from the deterministic cases of Core's `merkle_tests.cpp` (D43).
Python `hashlib` computed its roots independently of DogeLib ([tests/block/README.md](../tests/block/README.md#deterministic-merkle-cases)).
Its rows with `count` 3 have 3 leaves (`mutation` 0) and 4 leaves (`mutation` 1).
Both rows have the root `967096e98e166e9f3eacbc287fdd6e177dc9de06795a47051b882abcfa35ee92` in display order.
The first row has `mutated` false, and the second has `mutated` true.
`lake test` checks both rows through the compiled code.

The oracle operation `merkle.compute` gives the same result for any leaves.
With the Core harness of the previous section, these commands send two requests to both programs:

```bash
a=$(printf '11%.0s' $(seq 32)); b=$(printf '22%.0s' $(seq 32)); c=$(printf '33%.0s' $(seq 32))
printf '{"id":"abc","op":"merkle.compute","leaves_hex":["%s","%s","%s"]}\n' "$a" "$b" "$c" > merkle.jsonl
printf '{"id":"abcc","op":"merkle.compute","leaves_hex":["%s","%s","%s","%s"]}\n' "$a" "$b" "$c" "$c" >> merkle.jsonl
.lake/build/bin/dogelib-oracle < merkle.jsonl
build/core-harness/core-oracle < merkle.jsonl
```

Both programs return the internal-order root `cacd895c5e82f37a37b6f4923c214ca6089e5f7b075b9fca7e11e782a0f3f5e6` for both requests.
They return `mutated` false for `abc` and true for `abcc`.
So Lean and Core agree, and the agreement shows nothing about the safety of the rule.

### What protects the block

Core does not make the roots different.
Instead, `CheckBlock` rejects a block whose computation sets the mutation flag, with the reason `bad-txns-duplicate` (D90, `src/validation.cpp`, lines 2951 to 2962).

`checkBlock` in `DogeLib.Block.Check` models `CheckBlock`, and `checkBlock_rejects_merkleDuplication` in `DogeLib.Block.Proofs.Check` states the property for it.
Let `checkBlock` accept a block with the Merkle check.
Let a second block have the same header.
Let its transaction IDs come from those of the first by one or more duplications of a trailing subtree (`MerkleDuplication`).
Then `checkBlock` rejects the second block with `bad-txns-duplicate` ([docs/soundness/blocks.md](soundness/blocks.md#block-codec-checktransaction-and-checkblock)).
The theorem is about the Lean definition, and it does not show that Core's `CheckBlock` has the property.

`computeMerkleRoot_duplicate_last` is about one duplicated leaf.
Core's comment gives a second shape, in which the last two leaves of six repeat.
`MerkleDuplication` covers both shapes, so `checkBlock_rejects_merkleDuplication` covers both.

`checkBlock_transactions_eq_of_merkleRoot_eq` covers every other list with the Merkle root of a block that `checkBlock` accepts with the Merkle check.
The list must start with a coinbase and must not set the mutation flag.
Then the two lists are equal, or two named inputs of the two trees collide.
Otherwise the serialization of one coinbase is the 64 bytes of two nodes of the other tree ([transaction lists with one Merkle root](soundness/headers.md#transaction-lists-with-one-merkle-root)).
The theorem assumes no property of SHA-256.

## Comparing with Core and reading a disagreement

[BUILDING.md](../BUILDING.md#comparison-with-dogecoin-core) gives the commands of the full comparison, and [docs/comparison-evidence.md](comparison-evidence.md#the-comparison) describes its streams:

```bash
lake build dogelib-oracle
scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness
python3 -I scripts/test_compare_core.py .lake/build/bin/dogelib-oracle
python3 -I scripts/compare_core.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

`scripts/compare_core.py` sends the same requests to both programs and requires their responses to agree.
`scripts/test_compare_core.py` checks that the comparison can fail.

Wrappers around the oracle stand in for the programs, and the self-test runs the comparison once for each mutation.
A mutation changes the responses or the behaviour of the wrapper on the Core side, on the oracle side or on both sides.
Some mutations change one response field, and others drop, add or corrupt a response, change the format version, exit early or stop answering.
Each mutation must fail the comparison with the failure code that it targets, such as `MISMATCH`, `EXIT` or `TIMEOUT`.
Run the self-test to see the report of a disagreement.

### What a disagreement can mean

A disagreement shows that two programs differ on one input.
It does not say which program is wrong.
Investigate each of these causes:

- The Lean model is wrong, for example because it makes a consensus quirk of Core regular. Compare the definition with the source that SOURCES.md records for it.
- Core's C++ code does something that the source review of the definition missed, for example undefined behaviour or an integer wrap.
- The harness is wrong. It converts JSON to Core's types, it builds Core's block index in memory, and for one operation it transcribes Core's code (see below).
- The request violates a precondition that Core's callers maintain. Core can assert, or behave differently, on such an input.
- The operation is unsupported in Lean. The oracle reports `unsupported`, and the comparator counts that request separately, as neither agreement nor disagreement.
- The disagreement comes from undefined behaviour or an unrelated detail of the C++ code. CONTRIBUTING.md says that such a case "is not a protocol requirement", and that you document it and "decide the intended contract explicitly" ([sources of truth](../CONTRIBUTING.md#sources-of-truth)). A correction of the model there is not automatically a proposed revision.

### Transcriptions in the harness

For most operations, the harness calls Core's own function.
That includes the two header operations, which earlier revisions answered from transcriptions (option H2 of design records 0006 and 0008):

- `block.contextual_check` calls `ContextualCheckBlockHeader` ([evidence](comparison-evidence.md#contextual-header-comparison-evidence)).
- `block.header_sequence` calls `AcceptBlockHeader`, which calls `AddToBlockIndex` ([evidence](comparison-evidence.md#header-sequence-comparison-evidence)).

For both, the harness builds the block index in memory from the request.
A mistake in that construction gives Core a context other than the one that the request describes.
So read the index construction before you report a suspected Core bug on these operations, or replay the input against a node.
For `block.validate`, the check B2 of [triage](campaign.md#b2-a-node) asks a node at the pin. It does not reach `AcceptBlockHeader`.

`block.check_version` is still a transcription: the harness copies the two version branches of `ContextualCheckBlockHeader`.
A transcription can have a mistake that the specification shares, or a mistake that Core does not have.
So a disagreement on that operation is not evidence of a Core bug.
Also check whether a later Core release changes the behaviour, because the pin is Core v1.14.9.

## What a theorem does and does not establish

A theorem establishes a claim about the Lean definitions, under its hypotheses and on its input domain:

- A theorem about a model is not a theorem about the compiled C++ code. The link to Core is source review and finite comparison ([SOUNDNESS.md](../SOUNDNESS.md#a1-a-wrong-definition)).
- A finite comparison covers its requests and no other inputs. It never becomes a proof for all inputs.
- A statement about a signature preimage, such as "the preimage commits to the lock time", is not a cryptographic security claim. A security claim also needs an assumption about the hash and the signature scheme, and DogeLib has no such theorem ([SOUNDNESS.md](../SOUNDNESS.md#a4-idealisations)).
- A Script-local theorem about a proposal is not a claim about the network (design record 0007, section 8.3).

## Searching with the campaign

`scripts/campaign.py` searches for counterexamples to stated properties, under [design record 0009](design/0009-bug-finding-campaign.md).
It also searches rejection paths, under [design record 0013](design/0013-rejection-paths.md).
[docs/campaign.md](campaign.md#campaign-runs-and-replay) gives its commands, budgets and limits:

- **Signed-spend generation.** The generator mutates a spend of the multisig-with-recovery template in two modes. One mode mutates the transaction and then signs it with Core's signer, so each signature is over the mutated transaction. The other mode signs first and keeps the signatures, so it tests what a signature commits to. Some cases also change a signature after the signer returns it. They change it to a high S value, or change its hash-type byte, the order of the signatures or the DER padding. Those cases do not keep the signer's signatures.
- **Saved failures and reduction.** The campaign saves each failure as a record that `campaign.py replay` can run again. `campaign.py reduce` reduces the plan of a saved generated failure to a smaller plan that still fails ([reduction](campaign.md#reduction)).
- **Production replay.** `campaign.py replay --level` sends a saved signed-spend failure to a harness build again, or submits the spend to a regtest node ([production replay](campaign.md#production-replay)).
- **Rejection search.** `campaign.py run --campaign rejection` changes real and made blocks, their coin sets and header sequences. It requires the oracle and Core to reject each directed case with the reason, score and code of its site ([the rejection search](campaign.md#the-rejection-search)). The checks B1 to B3 give a block failure its label ([triage](campaign.md#triage-of-a-block-failure)). B2 asks a node at the pin through `getblocktemplate` in the mode `proposal`.

The campaign of design record 0009 found no fault in Core or in DogeLib.
Its two regression fixtures come from planted faults ([fixtures](../COVERAGE.md#campaign-regression-fixtures)).
The rejection search found no disagreement between Core and DogeLib on the cases that it sent.
Fresh seeds found three faults of the search's own driver, which [#228](https://github.com/dghelm/DogeLib/pull/228) to [#230](https://github.com/dghelm/DogeLib/pull/230) fixed ([the run with a fresh seed](comparison-evidence.md#the-run-with-a-fresh-seed)).
The production replay of design record 0009 covers signed spends only.
For blocks, the check B2 replays made candidates on a node, and it cannot reach the sites of `AcceptBlockHeader` ([B2](campaign.md#b2-a-node)).

## Further directions

This direction is not implemented:

- **Resource bounds for proposals.** A proposal record could state a bound on the work of validation, such as the number of bytes hashed. The bound would be a claim beside compatibility, strictness and use.

Properties of a whole block, such as "no block spends one outpoint twice", need a model of the coin set, because per-input Script verification does not describe them.
`connectBlock` models Core's `ConnectBlock` on mainnet, over a coin set ([docs/soundness/blocks.md](soundness/blocks.md#the-coin-set-checktxinputs-and-connectblock)).
Take a block that `connectBlock` accepts, whose hash is not the mainnet genesis hash.
`connect_spends_available` states that each input of a transaction of that block other than the coinbase spends a present coin.
It also states that the inputs of one such transaction name pairwise different outpoints.
The pairwise different outpoints exclude the bug class of CVE-2018-17144 ([docs/soundness/blocks.md](soundness/blocks.md#connect_spends_available-each-input-spends-a-present-coin)).
