# A bound on the AuxPoW coinbase branch as a proposed revision

**Status:** Adopted on 2026-12-12, with the decisions that section 13 records.
This record is frozen.
Implementation status belongs in ROADMAP.md and COVERAGE.md.

**Date:** 2026-12-12
**Companions:** [Design record 0004](0004-header-proof-of-work.md), [design record 0007](0007-proposed-revisions.md), [design record 0008](0008-header-sequence-validation.md), [design record 0010](0010-block-validity.md), [design record 0011](0011-mainnet-ranges.md), [design record 0012](0012-relative-lock-time.md), [design record 0015](0015-light-client-proofs.md), [design record 0017](0017-no-64-byte-transactions.md), [sources](../../SOURCES.md), [coverage](../../COVERAGE.md), [soundness](../../SOUNDNESS.md) and [the soundness of headers](../soundness/headers.md).

## 1. Purpose and boundary

Dogecoin has accepted merge-mined blocks since height 371,337.
The header of such a block carries an auxiliary proof of work (AuxPoW).
An AuxPoW holds a parent block header, a transaction of the parent block, and two Merkle branches.

This record uses three names:

- The *parent coinbase* is the transaction of the AuxPoW.
- The *coinbase branch* connects the parent coinbase to the Merkle root of the parent header.
- The *chain branch* connects the hash of the Dogecoin block to the *chain root*, which the script of the parent coinbase holds.

Dogecoin Core at the pin rejects a chain branch of more than 30 hashes.
It has no bound for the coinbase branch.
This record states one rule as a proposed revision of the Dogecoin header rules.
From an activation height, a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes.
The record uses the name `AuxPowCoinbaseBranchBound` for the revision.

The record has five purposes:

1. It states the revision on the block level of design records 0011, 0012 and 0017. That level needs one extension for the rule.
2. It states the revision on the header index of design record 0008, so that a client that checks headers alone gets a result.
3. It states the theorem targets, with their domains and hypotheses.
4. It states where the test runs, and what a bound on the two folds of the check covers.
5. It states the evidence: known answers, one mined block, a count of branch lengths and a replay of mainnet ranges.

The record is a design.
It adds no Lean code, and every theorem of section 9 is a target, not a result.
DogeLib is a specification library.
The record does not argue for or against the activation of this rule on Dogecoin (section 12).

## 2. Sources

### 2.1 Reference software revision

Every Core citation refers to commit `e0a1c157791544e818c901bd9341896965afbf9d`, the compatibility pin in [SOURCES.md](../../SOURCES.md).
The findings come from source inspection, without a Core run.

| Reference | Pinned source and inspected lines | Subject |
| --- | --- | --- |
| R1 | [auxpow.cpp, lines 80–161 and 189–206](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/auxpow.cpp#L80-L161) | `CAuxPow::check` and `CAuxPow::CheckMerkleBranch`. |
| R2 | [auxpow.h, lines 41, 81–84, 130 and 157–160](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/auxpow.h#L157-L160) | The two branches `vMerkleBranch` and `vChainMerkleBranch`, and their serialization. |
| R3 | [dogecoin.cpp, lines 89–125](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp#L89-L125) | `CheckAuxPowProofOfWork`: the proof of work of the parent header, and then `CAuxPow::check`. |
| R4 | [validation.cpp, lines 2927–2937](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L2927-L2937) | `CheckBlockHeader`: `CheckAuxPowProofOfWork` under `fCheckPOW`, with the parameters of height 0. |
| R5 | [validation.cpp, lines 3066–3119](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3066-L3119) | `ContextualCheckBlockHeader`: the height from the predecessor, and the parameters of that height. |
| R6 | [validation.cpp, lines 3205–3267](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3205-L3267) | `AcceptBlockHeader`: the known hash, `CheckBlockHeader`, the predecessor, `ContextualCheckBlockHeader`, the failed ancestors and the new entry. |
| R7 | [validation.cpp, lines 3412–3430](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3412-L3430) | `TestBlockValidity`: `ContextualCheckBlockHeader` runs for both values of `fCheckPOW`. |
| R8 | [serialize.h, lines 26 and 271–272](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L271-L272) | `MAX_SIZE`, 33,554,432, the only bound of `ReadCompactSize` on a count. |
| R9 | [net.h, line 60](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/net.h#L60) | `MAX_PROTOCOL_MESSAGE_LENGTH`, 4,000,000 bytes. |
| R10 | [net_processing.cpp, lines 2390–2408](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/net_processing.cpp#L2390-L2408) | The `headers` handler: it reads each full header, with its AuxPoW, before any check. |

The registry records these files: D55 (R1), D54 (R2), D6 (R3), D33 (R4 to R6), D1 (R8) and D74 (R10).
Stage 1 adds the lines of R7 and R9 to the registry.
This record changes no pin.

### 2.2 The rule has no external document

Design record 0017 took its rule from one sentence of BIP 54.
No public document states this rule for Dogecoin.
So the rule of section 1 is the statement, and stage 1 adds no row to the *Proposal documents* table of SOURCES.md.
The Lean definition of section 6.4 is the object of every DogeLib claim (design record 0007, section 5).

Two public texts of other projects bound the same field.
They are background, and the record does not register them:

- [RSKIP180](https://github.com/rsksmart/RSKIPs/blob/f22d147637afd1447867ac5d675e4ccb3aa31f0d/IPs/RSKIP180.md) of RSK, "Limit the RSK merged mining merkle proof size", has the status "Draft" at that commit. It limits the Merkle proof of the Bitcoin merged mining of RSK to 960 bytes, which is the size of 30 hashes. It says that "it is unreal for a BTC block to have a height higher than 30".
- The Go node of Flokicoin has the constant `MaxChainBranchHashes = 30` in [`wire/auxpow.go`](https://github.com/flokiorg/go-flokicoin/blob/5fda59d28880f96f968c05a387d6ec615dfd7cda/wire/auxpow.go#L56-L64). Its decoder refuses a branch above that count before it reads the hashes. The decoder of the AuxPoW header uses it for the coinbase branch and for the chain branch.

Neither text is a Dogecoin rule.
The record takes one fact from them: two independent projects chose 30 hashes as the bound.
Both place the bound in another way than this record does, and section 6.3 compares the places.

### 2.3 Which source decides

The pin decides the baseline: the check of R1, its callers and the reader.
The sentence of section 1 decides the rule.
Core at the pin has no code of the rule, and no Dogecoin implementation of the rule is a source here.
So the place of the test and its error are choices of this record (sections 6.2 and 6.3).
The module documentation of the revision lists each of them.

## 3. The rule at the pin

### 3.1 The tests of the check

`CAuxPow::check` makes these tests in this order [R1]:

1. The index of the parent coinbase is 0 (line 84).
2. With `fStrictChainId`, the parent header does not have the chain ID of the block (line 87).
3. The chain branch has at most 30 hashes (line 90).
4. The fold of the parent coinbase along the coinbase branch gives the Merkle root of the parent header (lines 100 to 102).
5. The parent coinbase has at least one input (line 105).
6. The script of the first input holds the chain root, at a place that the merged-mining marker or the first 20 bytes fix (lines 116 to 138).
7. The 8 bytes after the chain root hold the size of the chain tree and a nonce, and the chain index follows from them (lines 143 to 158).

Before test 4, the function folds the hash of the block along the chain branch (lines 95 and 96).
Test 3 bounds that fold at 30 steps.
A *step* of a fold is one call of `Hash` on two 32-byte values, in `CheckMerkleBranch` [R1, lines 197 to 204].

No test reads the length of the coinbase branch.
The fold of test 4 has one step for each hash of the branch.

### 3.2 What bounds the coinbase branch today

Three limits of the pin apply to the branch.
None of them is a rule about the branch:

- The reader accepts a count of at most `MAX_SIZE`, which is 33,554,432 [R8].
- A network message has at most 4,000,000 bytes [R9]. So one header of a message can hold about 125,000 hashes of 32 bytes.
- The proof of work of the parent header comes first. `CheckAuxPowProofOfWork` calls `CAuxPow::check` only when the scrypt digest of the parent header meets the target of the block [R3, lines 118 to 122].

The third limit makes a long branch cost one proof of work.
It does not bound the length.
The Merkle root of the parent header is a field that the miner of the parent header chooses.
The miner can take any list of hashes as the branch and set the root to the fold of the parent coinbase along that list.
Section 9.2 states this fact as a theorem target about `AuxPow.check`.

The `headers` handler reads each header with its whole AuxPoW before any check runs [R10].
`AcceptBlockHeader` then runs `CheckBlockHeader`, and so the fold, before it finds the predecessor [R6, lines 3224 to 3231].

### 3.3 What a branch length means

Test 1 fixes the index 0.
A branch of `n` hashes at index 0 describes a Merkle tree of depth `n`.
A tree of depth `n` in the form of Bitcoin has more than 2^(n-1) leaves.
So a coinbase branch of 31 hashes describes a parent block of more than 2^30 transactions, which is more than 1,073,741,824.

The record does not state which parent chains exist or how many transactions their blocks can hold.
The sentence above is arithmetic about the tree alone.

### 3.4 Where the height is known

The rule starts at an activation height, so its test needs the height of the block.
The pin has the height in one of the two header checks only:

| Function | Height | Reads the AuxPoW |
| --- | --- | --- |
| `CheckBlockHeader` [R4] | None. Its comment says that it runs "without knowing the previous block". It passes the parameters of height 0. | Yes, through `CheckAuxPowProofOfWork`, under `fCheckPOW`. |
| `ContextualCheckBlockHeader` [R5] | The height of the predecessor plus 1. | No. It takes the full header, and it reads only fields of the 80 bytes. |

`AcceptBlockHeader` calls the first function before it finds the predecessor [R6].
So at the pin, the fold of test 4 runs before any code knows the height.
This order is the reason for the choice of section 6.3.

## 4. What DogeLib has and what is missing

| Part | State in DogeLib at `76510b4` |
| --- | --- |
| The check | Defined. `Block.AuxPow.check` follows R1 test by test, and `AuxPow.check_eq_ok_iff` characterizes its acceptance for every input. `AuxPow.check_ok_binding` includes the bound of 30 on the chain branch. |
| The header checks | Defined. `checkAuxPowProofOfWork` and `checkBlockHeader` follow R3 and R4. `checkBlockHeader_eq` shows that every selected parameter record gives the result of the record of height 0. |
| The block path | Defined. `validateBlock` runs `checkBlockHeader` under `fCheckPOW`, and then `contextualCheckBlockHeader` on the 80 bytes. |
| The index path | Defined. `acceptBlockHeader` and `processNewBlockHeaders` follow R6 on a model of the block index. `process_path_checked` states the checks of a path of headers (design record 0015, section 4.2). |
| A bound on the coinbase branch | Missing, as at the pin. No theorem states that the check accepts a branch of every length. |
| A revision of block rules | Defined. `BlockRevision` in `Proposals.Framework.Block` has the spend check and the extensions E1 to E3 and E5, with the results of E4. |
| A test of the full header | Missing. No field of `BlockRevision` reads the header. The contextual header check takes the 80 bytes alone. |
| A revision on the header index | Missing. The framework has no copy of `acceptBlockHeader` with a parameter. |
| The proposal executable and the impact tools | Defined for `RelativeLockTime` and `No64ByteTransactions`. `scripts/impact_run.py` runs a range, and a candidate script lists the expected changed blocks. |

## 5. Identity and activation

**Name.** The revision is `DogeLib.Proposals.AuxPowCoinbaseBranchBound`.
The name describes the rule and names no release, as design record 0007, section 5, requires.

**The constant.**
The bound is 30 hashes, the constant of Core for the chain branch [R1, line 90].
The revision has one definition of the number, and no theorem of section 9 holds for another number without a new proof.
A lower bound later is one more restriction of acceptance.
A higher bound later accepts headers that this revision rejects.

**A fixed height.**
The revision has one `Activation` value (design record 0007, section 7.2), and its rule-level definition takes one argument `active : Bool`.
The reasons are those of design record 0017, section 5.
Core at the pin turns on BIP 34, BIP 65 and BIP 66 by heights in the chain parameters.
No header of mainnet can signal for a version-bits deployment at the pin (design record 0012, section 3.5).

The revision is active on no network, so no default `Activation` exists.
Every theorem of section 9 holds for every `Activation`.

**Networks.**
`validateBlock` specifies mainnet, so the block path reads `Activation.height .mainnet` alone.
The header index of design record 0008 has a network in its context.
The index path reads the height of that network.

**Where the rule applies.**
The rule applies to a header at an active height that has an AuxPoW.
A header without an AuxPoW passes the test.
The test reads one length of the header, and no view, coin or transaction of the block.

The test has the genesis case of the contextual header check.
A block with the genesis hash of the network gets no test, on both paths (sections 6.2 and 6.5).

**No refusal before the height.**
Below the activation height the revision equals the baseline (section 9.3).
So the model refuses no header with a long branch below the height.
A node that refuses such a header before the height cannot follow a chain that the pin accepts.
A limit on resources for a header below the height is node policy, and section 12 excludes it.

## 6. The revision: one extension on two paths

### 6.1 Why the layer needs an extension

The layer of design records 0011, 0012 and 0017 has five ways to change a block rule.
None of them reads the header:

| Part | Why it does not state the rule |
| --- | --- |
| `spend` | It checks the script of one input. |
| `scriptFlags` (E1) | It sets flags of the interpreter. |
| `txTest` (E2) | It reads one transaction that is not a coinbase, with its coins. |
| `lockTimeArgs` (E3) | It sets two arguments of the finality test. |
| `blockTxTest` (E5) | It reads one transaction of the block, with the height and the index. |

The rule cannot go into the baseline header check either.
`checkBlockHeader` has no height, as `CheckBlockHeader` has none (section 3.4).
`contextualCheckBlockHeader` has the height, and it takes the 80 bytes without the AuxPoW.

### 6.2 Extension E6: a test of the full header at a height

The extensions of design records 0012 and 0017 have the numbers E1 to E5.
The record proposes the next number.

**E6: a test of the full header of a block.**
`BlockRevision` gets a field with the test.
The test takes `active`, the height of the block and the full header, which is the 80 bytes and the optional AuxPoW.
It takes no view and no coins.
The baseline value accepts every header.

**The block path.**
`validateBlockWithActive` runs the test after the four checks of `checksBeforeConnect` pass.
It runs the test before the tests of E5 and before `connectBlockWith`.
For a block with the hash of the mainnet genesis block, it runs no test of E6.
`checksBeforeConnect` and `connectBlockWith` do not change.

**The index path.**
A module of the framework copies `acceptBlockHeader` and `processNewBlockHeaders` with the test as a parameter.
The record uses the names `acceptBlockHeaderWith` and `processNewBlockHeadersWith`.
The copy follows option M2 of design record 0007: no baseline file changes.
Section 6.5 states the step.
Both paths take the same test, so one rule-level definition gives both.

**Results.**
The test returns a `BlockOutcome` with the rejections and the unsupported reasons of the revision, as E4 defines them.
`validateBlockWithActive` maps a result of the test as it maps a result of `connectBlockWith`, which E5 also does.
So `BlockRevision` keeps its four type parameters.

`AuxPowCoinbaseBranchBound` adds one rejection and no unsupported reason:

| Kind | Name | Meaning |
| --- | --- | --- |
| Error | `coinbaseBranchTooLong length` | The header has an AuxPoW, and its coinbase branch has `length` hashes, more than 30. |

The rejection has no reject reason, DoS score or reject code of Core, because Core at the pin has no code of the rule.

**The existing theorems.**
With the baseline value of the field, the layer is the layer of design record 0017.
`RelativeLockTime`, `No64ByteTransactions` and the two examples of the framework set no value.
So their definitions and their theorems keep their statements.
Section 9.1 states the framework theorems that get a hypothesis for the field.

The names and the exact types are proposals.
Section 9.1 fixes what the types must support.

### 6.3 The place of the test

The test of E6 runs after `AuxPow.check`, on each path where that check runs.
This order has a consequence that the record states plainly.

**A header with a long branch is still folded before the rule rejects it.**
On the index path, `checkBlockHeader` is step 2, and the test comes after step 6.
On the block path with `fCheckPOW` true, `checkBlockHeader` is the first check.
So `AuxPow.check` folds the whole coinbase branch at test 4 of section 3.1.
The header then passes or fails that check as at the pin.
Only a header that passes every baseline check reaches the test of the rule.

Two places are possible.
The record proposes place A and gives place B as the alternative of decision 5:

| | Place A: after the header checks | Place B: inside the check, before the folds |
| --- | --- | --- |
| The test | A test of E6, after the baseline checks of the header on each path. | A test in a revised `AuxPow.check`, between test 3 and the fold of the chain branch. |
| What it needs | The extension E6, and no change of a baseline definition or of the order of the pin. | The height before `checkBlockHeader`. On the index path the predecessor lookup, step 3, must then come before step 2. |
| The error of a header that fails a baseline test and has a long branch | The baseline error, such as `high-hash` with `merkleRootIncorrect`. | The error of the rule, if the run reaches the added test. A failure before it keeps its own error. Those failures are the checks of `CheckAuxPowProofOfWork` before `CAuxPow::check` and tests 1 to 3. The first group tests the chain ID of the header, its AuxPoW flag and the parent proof of work [R3, lines 95 to 119]. |
| The error of a header with an unknown predecessor | The baseline order: `high-hash` before `bad-prevblk`. | The other order: `bad-prevblk` before `high-hash`, because the lookup comes first. |
| The fold steps of an accepted header at an active height | At most 60. | At most 60. |
| The fold steps of a rejected header at an active height | Not bounded by the rule. The fold of test 4 has one step for each hash that the reader accepted. | At most 60. A header that passes the added test has at most 30 hashes in each branch. Both folds run before test 4 compares the Merkle root [R1, lines 95, 100 and 102], and a later test fails after both folds. |
| The fold steps of a header with a long coinbase branch at an active height | When the run reaches test 4: one step for each hash of the coinbase branch. The fold of the chain branch runs first, with at most 30 steps [R1, line 95]. | None, when the run reaches the added test. A failure before it also runs no fold. |
| The accepted headers | The same set under both places (`AuxPow.checkBounded_eq_ok_iff`, section 9.2). | |

The two places accept the same headers.
They differ in the error that a rejected header reports and in the work that a rejection costs.

The record proposes place A for three reasons:

1. The pin has no height where the fold runs (section 3.4). Place B needs a change of the order of `AcceptBlockHeader`. No Dogecoin code shows which change a node would make.
2. Place A keeps the result on every header that a baseline check rejects. The exact form of section 9.3 is then the baseline with one more test, as design record 0017 has it.
3. The consensus content is the set of accepted headers, and both places give one set.

The record does not drop place B.
Section 9.2 has a rule-level definition `AuxPow.checkBounded` with the test before the folds, and a target that it accepts what place A accepts.
An implementation that knows the height before the check can then use that definition and cite the target.
The two prior texts of section 2.2 do not decide between the places.
Flokicoin tests the count in its decoder, at every height.
RSKIP180 says that its check "should happen during the block validation step".

### 6.4 The revision in Lean

The rule-level definition is one test of the full header:

```text
maxCoinbaseBranchLength : Nat := 30

coinbaseBranchLength (h : BlockHeader) : Option Nat :=
  h.auxpow.map fun a => a.merkleBranch.val.length
```

The test of the revision rejects a header with `coinbaseBranchTooLong n` when `active` is true and `coinbaseBranchLength h` is `some n` with `n > 30`.
It accepts every other header.
`AuxPow.merkleBranch` is the list that test 4 of `AuxPow.check` folds.

Every other field of the revision has its baseline value.
The spend check is `verifyLegacySpend`.

### 6.5 The step on the header index

`acceptBlockHeaderWith` is `acceptBlockHeader` with one more step.
The steps are those of design record 0008, section 3.1:

| Case | Baseline step | With the test |
| --- | --- | --- |
| The genesis hash of the network | Steps 1 to 6 do not run. | The same. The test does not run. |
| A hash that the index holds | Step 1 returns the entry, or `duplicate` for a failed entry. | The same. The test does not run. |
| A rejection of step 2, 3, 4, 5 or 6 | The rejection, and the marks of step 6. | The same result and the same index. The test does not run. |
| Steps 1 to 6 pass | Step 7 adds the entry. | The test runs at the height of the predecessor plus 1. If it rejects, the step returns its rejection and the input index. If it accepts, step 7 adds the entry. |

So the step equals the baseline step on every header that the baseline step rejects.
It differs only where the baseline step adds an entry and the test rejects.
`active` for a header is `Activation.isActive` of the network at the height of the predecessor plus 1.

Three properties of the index path need a plain statement, because the hash of a block covers the 80 bytes alone:

- **A known hash gets no test.** The index holds the 80 bytes of each entry, and not its AuxPoW. Step 1 accepts a header whose hash the index holds, with any AuxPoW. That result says that the hash is known. It does not say that this AuxPoW passed a check. The baseline has the same property for `checkBlockHeader` (`accept_known`).
- **A rejection by the rule leaves no entry.** The rejected header is not in the index, and it has no failure flag. So the same 80 bytes with another AuxPoW get every check again.
- **Failed ancestors come first.** A header with a long branch below a failed ancestor gets the rejection of step 6 and its marks, as in the baseline.

A patch of `ContextualCheckBlockHeader` would have the test at step 5, before step 6.
The record puts the test after step 6, so that a rejection by the rule never changes the marks of the index.
The two orders accept the same headers.
They differ only for a header that fails both the test and step 6.
Decision 6 gives the alternative.

### 6.6 The flag `fCheckPOW`

`validateBlock` takes the two flags of `CheckBlock`, and it runs `checkBlockHeader` only with `fCheckPOW` true.
The test of E6 runs for both values of the flag.
The record gives two reasons:

1. The test has the height, so it belongs with the contextual header check. Core runs `ContextualCheckBlockHeader` for both values of `fCheckPOW` [R7].
2. The test reads a length. It needs no proof of work and no hash.

With `fCheckPOW` false, the baseline runs no test of the AuxPoW.
It then accepts a block whose header has any AuxPoW, also one that `AuxPow.check` rejects.
So the revision is a restriction of the baseline for each value of the flag, and the two baselines differ.

This fact limits what a block-level witness shows.
The kernel computes no scrypt digest, so a block-level witness of strictness has `fCheckPOW` false.
A block that the baseline accepts with `fCheckPOW` false, and that the revision rejects, shows a strict restriction of that baseline alone.
It does not show that the rule rejects a header that a node at the pin accepts.

So the strictness evidence has three parts, and sections 9 and 10 state them:

1. A rule-level theorem: `AuxPow.check` accepts the AuxPoW of the witness, which has a coinbase branch of 31 hashes.
2. A block-level witness with `fCheckPOW` false, on a block that carries that AuxPoW.
3. One mined block as a compiled known answer. The scrypt digest of its parent header meets the target. The baseline accepts it with both flags true, and the Core harness accepts it too.

No theorem joins the three parts, because no theorem evaluates scrypt.

### 6.7 The request and the report

The proposal executable answers `block.validate` for this revision with its own argument:

```text
"revision": {"name": "AuxPowCoinbaseBranchBound", "variant": null, "activation_height": 0}
```

The `revised` object of a block record names the rule `coinbase_branch_too_long` and the length for a rejection by the rule.
`dogelib-oracle` and the `Exports` library get no operation of the revision.

The index path has the operation `block.header_sequence` in `dogelib-oracle`.
Stage 3 decides whether the proposal executable answers that operation with a `revision` argument.
The known answers of the index path run in `lake test` without it (section 10.1).

### 6.8 Layout and import boundary

```text
DogeLib/Proposals/Framework/Header.lean                    the index path with a test
DogeLib/Proposals/AuxPowCoinbaseBranchBound.lean           the revision
DogeLib/Proposals/AuxPowCoinbaseBranchBound/Proofs/        its theorems
tests/KnownAnswers/Proposals/                              its known answers
tests/proposals/auxpow-coinbase-branch-bound/              its mined block, counts and candidate lists
```

Extension E6 changes `Proposals.Framework.Block` and its proof modules.
No baseline library imports a module of the revision.
The gate *Import boundaries* and its self-test already check the prefix `DogeLib.Proposals`.

Section 9.2 has one target about the baseline alone, with no content of the proposal.
It belongs in the baseline proof library, beside `AuxPow.check_eq_ok_iff`.

## 7. Restriction with the extension

`validateBlockWith_restricts` has the four conditions of design record 0012, section 6.4.
Extension E6 adds none, as E5 added none.
If a revision accepts a block, its test of E6 passed or did not run.
The rest of the run is the run without E6.
So the baseline accepts the block with the same coin set and the same list of coin changes.

The index path has the same argument for one step.
If `acceptBlockHeaderWith` accepts a header, `acceptBlockHeader` accepts it with the same index and the same hash.
A sequence stops at its first error, so the result carries to `processNewBlockHeadersWith` by induction on the list.

## 8. Compatibility class

The revision is a soft fork with the identity legacy projection (design record 0007, section 8.4).
It changes no encoding.

Its theorems have one of three labels:

- *Rule-level*: about `AuxPow.check` or the test, for one AuxPoW or one header.
- *Block-level*, the label of design record 0012, section 8: about `validateBlock` for one block on a supplied coin set and view.
- *Index-level*: about one call of the step or of the sequence on a supplied index.

None of them is a claim about the network.
None says anything about fork choice, convergence or liveness.

## 9. Theorem targets

The names are proposals.
Each theorem states its domain and hypotheses in its doc comment.
No target assumes a cryptographic property.
No target evaluates scrypt.

### 9.1 Framework

| Target | Statement with extension E6 |
| --- | --- |
| `validateBlockWith_baseline` | Unchanged. With the baseline value of every field, E6 included, `validateBlockWith` equals the embedded result of `validateBlock`. |
| `BlockRevision.InactiveBaseline` | One more field: with `active` false, the test of E6 accepts every header at every height. `validateBlockWith_inactive` takes this structure, so its statement gets the hypothesis. |
| `validateBlockWith_restricts` | Unchanged in its hypotheses and its conclusion (section 7). |
| `validateBlockWith_congr` | The hypothesis also requires that the test of E6 accepts the header of the block. |
| `validateBlockWithActive_ok_e5` | Unchanged. |
| `validateBlockWithActive_ok_e6` | New. Let `validateBlockWithActive` accept a block whose hash is not the mainnet genesis hash. Then the test of E6 accepts its header at the height of the context. |
| `acceptBlockHeaderWith_baseline` | New. With the test that accepts every header, the step equals the embedded result of `acceptBlockHeader`, with the same index. So does the sequence. |
| `acceptBlockHeaderWith_eq` | New. The four cases of the table of section 6.5, for every context, index, header and test. |
| `acceptBlockHeaderWith_restricts` | New. If the step with a test accepts a header, `acceptBlockHeader` accepts it with the same index and hash. |
| `processNewBlockHeadersWith_restricts` | New. If the sequence with a test succeeds on a list, `processNewBlockHeaders` succeeds on it with the same index and the same last hash. |
| `process_path_checked_with` | New. Take the setting `LinearSetting` of `process_path_checked`, and let the sequence with a test succeed. Then the conclusion of `process_path_checked` holds for each position `i`. Also the test accepts the header at position `i`, at the height `tip.height + i + 1`. |

The theorems of `RelativeLockTime`, of `No64ByteTransactions` and of the two examples keep their statements.
Each one discharges the added hypothesis from the baseline value of the field.
A stage that changes `InactiveBaseline` or `validateBlockWith_congr` has `!` in its title.

### 9.2 Rule level

| Target | Statement |
| --- | --- |
| `AuxPow.check_pad` | In the baseline proof library. Let `AuxPow.check` accept `a` for a block hash, a chain ID and a value of `fStrictChainId`. Take a list `extra` of hashes such that the longer branch is within the count bound of the reader. Let `a'` be `a` with two changes. Its coinbase branch has `extra` at its end. The Merkle root of its parent header is the fold of the parent coinbase along the longer branch. Then `AuxPow.check` accepts `a'` for the same arguments. |
| `branchTest_eq_ok_iff` | The test of the revision accepts a header exactly when one of three conditions holds. `active` is false, or the header has no AuxPoW, or its coinbase branch has at most 30 hashes. |
| `branchTest_folds_le` | Let the test accept a header with the AuxPoW `a` and `active` true. Let `AuxPow.check` accept `a`, for any arguments. Then the lengths of the chain branch and of the coinbase branch of `a` have a sum of at most 60. |
| `AuxPow.checkBounded` | A definition: `AuxPow.check` with one more argument `active` and one more test. The test of the coinbase branch stands between test 3 and the fold of the chain branch. Its error type has the errors of `AuxPowCheckError` and the error of the rule. |
| `AuxPow.checkBounded_eq_ok_iff` | `checkBounded` with `active` true accepts `a` exactly when `AuxPow.check` accepts `a` and the coinbase branch has at most 30 hashes. With `active` false it accepts exactly when `AuxPow.check` accepts. |
| `AuxPow.checkBounded_long` | Let tests 1 to 3 of `AuxPow.check` pass for `a`, and let the coinbase branch have more than 30 hashes. Then `checkBounded` with `active` true returns the error of the rule. |

`AuxPow.check_pad` states section 3.2 for the model.
It is a fact about the baseline: the check does not bound the coinbase branch.
Its proof uses `AuxPow.check_eq_ok_iff`, and it evaluates no hash.
The change of the Merkle root changes the scrypt digest of the parent header.
So the target says nothing about `checkAuxPowProofOfWork`, and the mined block of section 10.2 gives one case of that function.

**What the bound of 60 covers.**
`branchTest_folds_le` bounds two list lengths.
`checkMerkleBranch.go` calls `merklePair` once for each hash of its list, by its definition.
So the two folds of an accepted check have at most 60 steps.
No theorem counts steps, and Lean has no cost model here.

The bound holds for a header at an active height that the baseline check and the test both accept.
It does not hold for a header that the revision rejects under place A (section 6.3).
It does not hold below the activation height.
It covers the two folds and nothing else.
The read of the header, the transaction ID of the parent coinbase, the search of its script and the scrypt digest are outside it.

`AuxPow.checkBounded_long` states one fact of place B.
Its hypothesis is that tests 1 to 3 pass, so that the run reaches the added test.
A long coinbase branch then gets the error of the rule, at a test that comes before both folds in the definition.
A payload that fails test 1, 2 or 3 keeps the error of that test.
Under place B, every other rejected payload has at most 30 hashes in each branch, so its two folds have at most 60 steps.

### 9.3 Block level

Write `revised active` for the revised `validateBlock` with the Boolean of the activation, and `baseline` for `validateBlock`.
The context holds the verifier, the two check flags, the view, the times, the coin set and the block.

| Target | Statement |
| --- | --- |
| `auxPowCoinbaseBranchBound_inactive_eq` | `revised false` equals the embedded `baseline` result, for every context. The equality covers each rejection and each result outside the model. |
| `auxPowCoinbaseBranchBound_restricts` | If `revised active` accepts a block with a result, `baseline` accepts it with the same result. For every `active` and context, and so for both values of `fCheckPOW`. |
| `auxPowCoinbaseBranchBound_eq` | The whole revision in three cases, for every context. If a check of `checksBeforeConnect` fails, or the block has the mainnet genesis hash, `revised true` is the embedded `baseline` result. If the checks pass, the hash is another one and the coinbase branch has `n` hashes with `n > 30`, `revised true` rejects with `coinbaseBranchTooLong n`. In every other case `revised true` is the embedded `baseline` result. |
| `auxPowCoinbaseBranchBound_eq_of_untouched` | For a block whose header has no AuxPoW, or a coinbase branch of at most 30 hashes, `revised true` equals the embedded `baseline` result. It is the instance of `validateBlockWith_congr`. |
| `auxPowCoinbaseBranchBound_enforced` | Let `revised true` accept a block whose hash is not the mainnet genesis hash. Then its header has no AuxPoW, or a coinbase branch of at most 30 hashes. |
| `auxPowCoinbaseBranchBound_strict` | A witness: a context with `fCheckPOW` false where `baseline` accepts and `revised true` rejects with `coinbaseBranchTooLong 31`. The header has the AuxPoW flag and the mainnet chain ID. `AuxPow.check` accepts its AuxPoW with the hash and the chain ID of the header and `fStrictChainId` true. |
| `auxPowCoinbaseBranchBound_use` | A witness: a context with `fCheckPOW` false where `revised true` accepts and the rule runs. The block is the block of the strictness witness with a coinbase branch of 30 hashes. `AuxPow.check` accepts its AuxPoW in the same way. |
| `auxPowCoinbaseBranchBound_softFork` | The framework's `SoftFork` for `revised` and `baseline`, from the targets above it that it needs. Block-level. |
| `auxPowCoinbaseBranchBound_activation` | For every `Activation`: below the activation height, or with no height, the block-level revision equals `baseline`. |

`auxPowCoinbaseBranchBound_eq` says which blocks change.
A *changed block* is a block with three properties. The baseline accepts it, its hash is not the genesis hash, and its coinbase branch has more than 30 hashes.
So the candidate list of section 10.4 is the expected list of changed blocks, for a range whose blocks the baseline accepts.

The two witnesses stand at the boundary of the rule: 30 hashes pass and 31 fail.
The clause about `AuxPow.check` in each witness is the first part of the strictness evidence of section 6.6.
The witnesses get that clause from `AuxPow.check_pad` and one small accepted AuxPoW.
So the kernel does not fold a branch of 31 hashes.

Each witness is a made block at a height of at least 371,337.
The contextual header check rejects a header with the AuxPoW flag below that height.
Its view is a made view.

### 9.4 Index level

Write `revisedStep` and `revisedSequence` for the step and the sequence with the test of the revision and an `Activation`.

| Target | Statement |
| --- | --- |
| `auxPowCoinbaseBranchBound_sequence_inactive` | With no activation height on the network of the context, `revisedSequence` equals the embedded result of `processNewBlockHeaders`, for every index and list. |
| `auxPowCoinbaseBranchBound_sequence_restricts` | If `revisedSequence` succeeds on a list, `processNewBlockHeaders` succeeds on it with the same index and the same last hash. |
| `auxPowCoinbaseBranchBound_step_eq` | The instance of `acceptBlockHeaderWith_eq`. The step is the baseline step, with one exception. The baseline step adds an entry at an active height, and the coinbase branch has more than 30 hashes. There the step rejects with the rule and returns the input index. |
| `auxPowCoinbaseBranchBound_path_checked` | Take the setting `LinearSetting` of `process_path_checked`, and let `revisedSequence` succeed on `headers`. Then the conclusion of `process_path_checked` holds for each position `i`. Also, if the activation is active at the height `tip.height + i + 1`, the header `headers[i]` has no AuxPoW or a coinbase branch of at most 30 hashes. |
| `auxPowCoinbaseBranchBound_path_folds` | The same setting. For each position `i` at an active height whose header has an AuxPoW, its two branches have at most 60 hashes together. From `process_path_checked`, `checkAuxPowProofOfWork_iff` and `branchTest_folds_le`. |

**What the corollaries give a client.**
A client that holds a header index and calls the revised sequence on a path gets two results for the headers that the call added.
Each header at an active height has a coinbase branch of at most 30 hashes.
Each such header had at most 60 fold steps in its accepted check.

**What the corollaries do not give.**
The limits of `process_path_checked` stay (design record 0015, section 4.2):

- The corollaries are about the header values of the call, with the AuxPoW that the caller passed. The index holds the 80 bytes alone. A later reader of the index learns nothing about an AuxPoW that it gets from another place.
- `LinearSetting.unknown` excludes a header whose hash the index holds. Such a header gets no test (section 6.5).
- The entries of the input index are hypotheses. The corollaries do not show that `tip` is a block of any chain, or that its height is right. So they do not show that the activation height was compared with the right height.
- The corollaries bound no work of a rejected call. Under place A, a header that the sequence rejects can have a branch of any length that the reader accepts.
- A header with enough work does not show that a node with the rule accepted its block (design record 0015, section 7).

A client that reads headers from a peer still needs its own bound for the reader.
The rule gives it a number that excludes no header of an accepted path at an active height.
Below the activation height the rule gives it no such number.

### 9.5 Hypotheses and where a node enforces them

| Hypothesis | Used by | Where it is enforced |
| --- | --- | --- |
| `AuxPow.check` accepts the AuxPoW. | `AuxPow.check_pad`, `branchTest_folds_le` | Core's `CheckAuxPowProofOfWork` [R3], under `fCheckPOW`. On the index path, step 2 of `AcceptBlockHeader` [R6]. |
| The longer branch is within the count bound of the reader. | `AuxPow.check_pad` | Core's reader, which accepts a count of at most `MAX_SIZE` [R8]. In DogeLib, `readHashes` has that bound, and the type of the branch requires only fewer than 2^64 hashes. A branch within the bound of the reader is within the bound of the type. *Erratum of 2026-12-13, with stage 1: the first form of this row said that the type of the branch has the bound `MAX_SIZE`. The rule, the places of the test and the stages do not change.* |
| The hash of the block is not the genesis hash. | `validateBlockWithActive_ok_e6`, `auxPowCoinbaseBranchBound_enforced` | `AcceptBlockHeader` skips its checks for that hash [R6, line 3212]. A client that holds the header can compare the hash. |
| The setting `LinearSetting`. | The targets of section 9.4 | As for `process_path_checked`. The caller establishes it for its own index. |
| The revised rules accepted the block or the path. | `auxPowCoinbaseBranchBound_enforced` and the corollaries of section 9.4 | Not by any software at the pin. It is the hypothesis that a network with the rule active would give. No theorem of DogeLib states that. |
| The domain of design record 0010, section 3. | Every block-level target | As in that record. The revision adds no sum of amounts. |

The targets add no axiom and no trust assumption.
SOUNDNESS.md gets a subsection under *What the proofs say* for the three labels of section 8, with these hypotheses.

## 10. Evidence

Design record 0007, section 9, says that no Core behaviour exists for a proposal.
That holds for the rule: the pin has no code of it.
It does not hold for the premise of the rule.
The premise is a statement about the pin: Core accepts a header whose coinbase branch has more than 30 hashes.
The Core harness can test that statement without a patch (section 10.2).
A patched build of the harness is a second implementation of the rule itself, and section 10.5 states its limits.

### 10.1 Known answers

Known answers run through the compiled code in `lake test`.
No expected value comes from DogeLib.

| Source | Content | Use |
| --- | --- | --- |
| Made headers, by hand | A header without an AuxPoW. Headers whose coinbase branch has 0, 1, 30, 31 and 32 hashes. A header with 30 hashes in each branch. | The test on each header, for both values of `active`. The expected value comes from the sentence of the rule. |
| The full-header fixtures D80, D81 and D82 | The committed mainnet headers with their AuxPoW, at heights 371,320 to 371,340, 1,032,483 to 1,034,390 and 3,464,739 to 3,464,760. | The length that DogeLib reads for each coinbase branch, and the test on each header. The expected lengths come from the count tool of section 10.3, which reads the fixture bytes without DogeLib code. |
| Made blocks, by hand | The blocks of the two witnesses of section 9.3, with 30 and with 31 hashes. | `revised` and `baseline` on each block, in the proposal executable with `check_pow` false. |
| The mined block of section 10.2 | One block with 31 hashes and one with 30, each with a mined parent header. | `checkBlockHeader`, and then `revised` and `baseline` with both flags true. |
| A made header sequence | A path of made headers on an anchor, where one header has 31 hashes. | The revised sequence and `processNewBlockHeaders`. The revised sequence stops at that header with the rule, and the baseline sequence adds it. A second call with the same 80 bytes and a branch of 30 hashes adds the entry. |

The made header sequence needs headers that pass `checkBlockHeader`, so its headers with an AuxPoW are mined as section 10.2 describes.
Stage 3 fixes its network and its form.

### 10.2 The mined block

A mainnet node accepts a header with an AuxPoW only when the scrypt digest of the parent header meets the target.
So one case of the strictness evidence needs a real proof of work.
The block is mined once, outside CI, as the made chain of design record 0013 was.

**Network and height.**
The block follows the mainnet rules, because `validateBlock` specifies mainnet.
The contextual header check rejects a header with the AuxPoW flag below height 371,337 (`early-auxpow-block`).
So the block stands on a made view at a height of at least 371,337.
The request of `block.validate` takes the view as a list of heights, times and target values, and no block below it.

**Why it does not join the made chain.**
The committed made chain of `tests/block/made-chain` has heights 1 to 30 on the mainnet genesis block.
No block of that chain can carry an AuxPoW, for the reason above.
So the mined block lives alone, in `tests/proposals/auxpow-coinbase-branch-bound/`, with its own README and `SHA256SUMS`.
`tests/block/made-chain` keeps its bytes.

**How it is made.**
A script fixes every byte of the block except the nonce of the parent header:

- The block has one transaction, a coinbase. Its header has the AuxPoW flag, the chain ID `0x62` and the target value that the made view requires.
- The parent coinbase has one input. Its script holds the merged-mining marker, the hash of the block as the chain root, the size 1 and a nonce. The chain branch is empty.
- The coinbase branch is a fixed list of 31 hashes, or of 30 hashes for the second block. The Merkle root of the parent header is the fold of the parent coinbase along it.
- The parent header has another chain ID than `0x62`. The script searches its nonce until the scrypt digest of its 80 bytes meets the target of the block.

The made view has the target value `0x1e0ffff0`, the `nBits` of the mainnet genesis block, and times that keep the required target there.
*Erratum of 2026-12-14, with stage 2: the first form of this sentence called `0x1e0ffff0` the proof-of-work limit of mainnet. The compact form of that limit is `0x1e0fffff`. On a view with the target value `0x1e0ffff0` at height 371,336, `nextWorkRequired` gives `0x1e0ffff0` again only when the predecessor is 53 to 67 seconds after its parent. The rule, the places of the test and the stages do not change.*
Stage 3 derives the view from the DigiShield rule and checks it with `work.next`.

**Cost.**
The target of `0x1e0ffff0` is about 2^236, so one digest in about 2^20 meets it.
A header then takes about 1,050,000 scrypt digests on average.
The mining run of the made chain took 1,038 seconds for 30 headers of the same target with four workers.
So the two blocks take about one or two minutes at that rate.
The Dogecoin header itself needs no search, because the proof of work of a merge-mined block is that of its parent header.

**Provenance and checks.**
The script uses the scrypt function of the Python standard library and no DogeLib code.
The committed file records the command, the SHA-256 of the script, the date and the nonces.
A `--check` mode builds each block again from its nonce.
It compares the bytes and tests the digest against the target, with no search.
CI runs that mode and never mines.

**What the block shows.**
Four programs judge the two blocks with both flags true:

| Program | Block with 31 hashes | Block with 30 hashes |
| --- | --- | --- |
| The Core harness, unpatched, with `block.check_pow` and `block.validate` | Accepted. | Accepted. |
| `dogelib-oracle`, the baseline | Accepted, with the same block record. | Accepted, with the same block record. |
| The proposal executable with the revision active | Rejected with `coinbase_branch_too_long` and the length 31. | Accepted. |
| The patched harness of section 10.5, with the same activation height | Rejected by the added test. | Accepted. |

The first two rows are a comparison with Core's own code.
They show the premise of the rule for one header: the pin accepts it.
The expected verdicts of the third row come from the sentence of the rule.
The fourth row is a comparison with another implementation, not with Core.

The harness can refuse the made view for `block.validate`.
In that case stage 3 uses `block.check_pow` and `block.contextual_check` for the first two rows, and the pull request says so.
This fallback serves the premise alone.
`block.contextual_check` takes exactly 80 bytes, so no AuxPoW reaches the added test, and `block.check_pow` does not call the patched function.
The fourth row needs `block.validate` for every block (section 10.5).

### 10.3 The count tool

A separate script counts the lengths of the branches of the AuxPoW headers of a set of blocks or headers.
It is the work of a later lane (stage 3).
It reads the bytes of the block files and of the full-header fixtures, and it runs no DogeLib code.

For each set, the tool writes:

- The number of headers, and the number of headers with an AuxPoW.
- The number of headers for each length of the coinbase branch, and for each length of the chain branch.
- The largest length of each branch, with the first height that has it.
- The *candidates*: each height whose coinbase branch has more than 30 hashes.

The tool must give these counts from the committed data before another document states them:

| Set | Source | Stage |
| --- | --- | --- |
| The full-header fixtures D80, D81 and D82 | The committed files. | 3, in CI |
| Range B, heights 370,337 to 372,336 | The block files of the conformance corpus. The range holds the first block with an AuxPoW, at 371,337. | 3, in CI |
| The ranges C, D, E1, E2, F and H | The block files of the conformance corpus, and the range fixtures for E1 and E2. | 4 |
| Mainnet from height 371,337 to height 6,400,000 | Block files that the maintainer supplies. | 4, a run of the maintainer |

**Measurements that the record can state today.**
A scan of mainnet that is not in the repository gave these measurements:

- No coinbase branch has more than 30 hashes.
- The longest coinbase branch has 14 hashes, and its height is 2,962,087.
- 3,699 headers have a coinbase branch of 13 or 14 hashes.

The repository cannot reproduce them today, so they are measurements and not results.
The run of the count tool on heights 371,337 to 6,400,000 must reproduce the first two.
It reports its own number of headers with 13 or 14 hashes, for its own heights.
If a count of the tool differs from a measurement above, the count of the tool decides, and the pull request reports the difference.
No other document states a count of this section before the tool gives it.

If the second measurement holds, the bound of 30 is above the longest branch by 16 levels of a tree.
That is a factor of 65,536 in the number of leaves.

### 10.4 Historical impact

The question is: which blocks of mainnet history get another verdict under the revision?
Design record 0011, section 10, defines the run.
Each block is judged on the historical state before it, with the revision active from height 0.

**The candidate list.**
The candidates of the count tool are the candidate blocks of a range.
The lane commits each list before the run of its range, under `tests/proposals/auxpow-coinbase-branch-bound/`.
`scripts/impact_run.py` and the loader of `scripts/impact_candidates.py` take the name of the revision, as they do for `No64ByteTransactions`.
`auxPowCoinbaseBranchBound_eq` shows that a block changes exactly when the baseline accepts it and it is a candidate.
So the expected changed blocks of a range are its candidates, and each change goes from accepted to rejected.

**Ranges.**
The two ranges of the earlier runs in CI, `genesis-10000` and `short`, end at height 10,000.
No header of them has an AuxPoW, so a run on them tests no case of the rule.
The record names range B for the run in CI:

| Range | Run | Stage |
| --- | --- | --- |
| B, heights 370,337 to 372,336 | In CI, with the range request of the conformance corpus and its restricted coins. The range has headers without an AuxPoW below 371,337 and headers with one from that height. | 3 |
| C, D, E1, E2, F and H | Recorded runs outside CI, on one core at low priority. C, D, F and H have the range request of the corpus. E1 and E2 run from their snapshots. | 4 |

Range B has 2,000 blocks.
CI already runs range D of the corpus through `dogelib-oracle`, which takes about 175 seconds for 2,000 blocks.
Stage 3 measures the run of B.
If it does not fit its CI job, the run of B is a recorded run, and the pull request says so.

The ranges S and A, `genesis-10000` and `short` get no run.
Their blocks are below height 371,337, and `auxPowCoinbaseBranchBound_eq_of_untouched` covers a header without an AuxPoW.
The count tool reports the number of headers with an AuxPoW in a set.
So a run of the tool on a range below that height can confirm the number 0.

Each run has `--baseline`: the response without the `revised` objects must equal the response of `dogelib-oracle` to the same request.
Each recorded run gets a record under `tests/proposals/impact/runs/`, as the gate *Impact run records* requires.
The restricted coins give the baseline result of the whole set (`validateBlock_restrict`), and the test of the rule reads no coin.

**What a result shows.**
A result is a statement about the blocks of the ranges.
The ranges are a sample of the chain (design record 0011, section 10.4).
An empty report is not a compatibility proof. The proofs are the targets of section 9.

A count of history says nothing about the software of a miner today.
The parent coinbase and its branch come from the software of a mining pool.
A past block does not show what that software does next.

### 10.5 The Core harness, unpatched and patched

Design record 0017, decision 14, had no comparison with Core and no patched build.
This record has both, for two separate claims.

**The unpatched harness tests the premise.**
The premise of the rule is a behaviour of the pin, and section 10.2 compares it on the mined block.
That comparison is a Core comparison.
Design record 0017 had no such premise to compare.

**A patched build is a second implementation of the revised rule.**
The repository holds a patch of Core's source at the pin, and the harness build applies it under an option.

*The patch.*
The patch is a minimal change of `src/validation.cpp`, with a change of `src/auxpow.cpp` or its header only if the test needs one.
It adds one test to `ContextualCheckBlockHeader`, the function of the pin that has the height and the full header (section 3.4).
The test stands after every check of that function, directly before its successful return [R5, lines 3116 to 3118].
So each rejection of the function at the pin, such as `bad-diffbits`, keeps its place before the added test.

A header at or above an activation height, with an AuxPoW whose `vMerkleBranch` has more than 30 hashes, is rejected.
The rejection has a reason that only the patch has, and the harness reports it under that name.

The activation height is an argument of the request, as `force_csv_active` is, and not a chain parameter.
Without the argument, the patched code runs no test.

*The build.*
The patch is a file of the DogeLib repository.
`scripts/build_core_harness.sh` applies it to the pinned source under an option of its own, and builds a separate program beside `core-oracle`.
The unpatched programs keep their bytes and their names.
No gate of the baseline uses the patched program.
The patch is never pushed to a repository of Dogecoin Core, and it is not a proposal for Core.

*What it is compared on.*
The patched program and the proposal executable get the same requests, with the same activation height:

- The made blocks of the two witnesses, with 30 and with 31 hashes, with `check_pow` false.
- The two mined blocks of section 10.2, with both flags true.
- The same four blocks with no activation height.

On each request the two programs must give one verdict.
For a rejection, both must name the rule as the cause.
With no activation height, each response of the patched program must equal the response of the unpatched harness.
The comparison has these requests alone.
It runs no range, for the reasons of design record 0011, section 10.5, option W3.

Each of the four blocks fails no test other than the rule.
So the comparison does not depend on the order of the tests.
The patch and the revision have the test at two places, on both paths:

- On the index path, the patch has the test at step 5 of `AcceptBlockHeader`, before step 6. The revision has it after step 6 (section 6.5).
- On the block path, the harness runs the contextual header check before `CheckBlock` and `ContextualCheckBlock`. The revision runs the test of E6 after all four checks of `checksBeforeConnect`. So the patch can reject by the rule a block that fails a body check. The revision keeps the error of the body check for that block.

The two orders accept the same blocks and headers.
They can report another error for a block that fails the rule and a later check.
The comparison has no such block.

All four comparisons go through `block.validate`, with the full header in the block.
No header-level operation of the harness can replace it, for the reason that section 10.2 gives.
The harness can refuse the made view for `block.validate`.
Stage 3 then changes the view or the harness until it accepts, and the gate does not pass before that.

*What a disagreement means.*
A disagreement fails the gate.
It is not a disagreement with Core, because the pin has no code of the rule.
It shows that two implementations of one sentence differ.
The cause can be the Lean definition, the proposal executable, the patch, or the request.
The sentence of section 1 decides which side is wrong, and the pull request records the cause.

An agreement has limits too.
No theorem relates the patch to the Lean definition.
One project wrote both, so the patch is not an independent reading of the rule.
Design record 0007 calls this a comparison with another implementation, never a Core comparison.
Every document that reports the result uses that label.
An agreement does not show what a Dogecoin release with the rule would do.

**Why this differs from design record 0017.**
The record gives three reasons:

1. The rule of design record 0017 has an external document with test vectors, BIP 54, and a reference implementation in another project. This rule has neither (section 2.2). Without a patch, the only second reading of the rule is the hand-derived verdict of each made header.
2. The size test of design record 0017 reads the bytes of one transaction. This rule stands in the acceptance of a header. Its result depends on the reader of the AuxPoW, on the height from the predecessor and on the path with `fCheckPOW` false. The patched build runs Core's own reader and Core's own checks around the one added test, on the same bytes.
3. Section 3.4 is a reading of where the pin has the height and the full header. A patch that compiles and gives the verdicts tests that reading.

The patch must choose a place for the test, and the pin does not fix one (section 6.3).
The record states the choice here, so that no reader takes the patched program for the behaviour of Core.

A node implementation of the rule can later be a third program of the comparison drivers ([the third program](../core-harness.md#the-third-program)).
That needs no change of this record.

## 11. Stages and exit conditions

Each stage is one lane with one pull request.
A stage that changes the statement of a framework theorem has `!` in its title.
Until stage 2 merges, COVERAGE.md labels the proposal as partial.

### Stage 1: extension E6 and the rule

The stage adds extension E6 to the layer, the index path with a test, and the revision with its rule-level theorems.
It adds the lines of R7 and R9 to SOURCES.md, and the rows to COVERAGE.md.

1. The targets of section 9.1 are proved. The theorems of `RelativeLockTime`, of `No64ByteTransactions` and of the two examples keep their statements.
2. The targets of section 9.2 are proved. If a target contradicts section 3, the pull request corrects the reading and says so.
3. `auxPowCoinbaseBranchBound_inactive_eq`, `auxPowCoinbaseBranchBound_restricts` and `auxPowCoinbaseBranchBound_enforced` are proved.
4. Known answers cover the first row of section 10.1.
5. The import check passes, and `check-decls` reaches every new module.

### Stage 2: the soft fork on both paths

1. Every target of section 9.3 is proved. `auxPowCoinbaseBranchBound_softFork` has the label *block-level* in COVERAGE.md.
2. Every target of section 9.4 is proved, with the label *index-level*.
3. SOUNDNESS.md has the subsection of section 9.5. `docs/soundness/headers.md` says what the baseline check does not bound, and what the revision gives on each path.
4. `docs/in-practice.md` has a worked example of the revision, with the limit of section 6.6.
5. A model read of the definition against the sentence of the rule and section 3 is recorded under `docs/reviews/`.

### Stage 3: the executable, the mined block, the count tool and the run in CI

1. The proposal executable answers for the revision. With no activation height, each `revised` object equals the baseline record. `dogelib-oracle` refuses the argument.
2. The mined blocks of section 10.2 are committed with their provenance, and the `--check` mode passes in CI. The four programs give the verdicts of the table of section 10.2.
3. The patch of section 10.5 is committed, and the harness build makes the patched program under its option. The comparison of section 10.5 passes, and it fails on a planted fault of each side. Without the option, the build gives the programs of today.
4. The count tool and its self-test exist. The self-test builds headers with made branch lengths and hand-derived counts, and it fails on each planted fault.
5. The count tool gives the counts of the three full-header fixtures and of range B. The known answers of the second row of section 10.1 use them.
6. `impact_run.py` and `impact_candidates.py` take the revision. A self-test loads a tracked list of this revision, and no committed list of an earlier revision changes.
7. The list of range B is committed before its run. Every changed block is a candidate, every candidate is a changed block, and every change goes from accepted to rejected.
8. The gate *Impact tools self-test* gets a planted candidate: a made block in the form of a range request whose header has 31 hashes.

### Stage 4: the recorded runs and the counts

1. The list of each of the ranges C, D, E1, E2, F and H is committed before its run.
2. Each run is recorded with its builds, counts, time and memory, and with `--baseline`.
3. The count tool gives the distribution of each range. The run of the maintainer on heights 371,337 to 6,400,000 is recorded with its source and its tool. Without that run, COVERAGE.md says that it is not run.
4. COVERAGE.md records each report in *Proposed revisions*, with the heights and the limits of section 10.4.

### Gates

Each stage adds its commands to the gate table of AGENTS.md and to `scripts/release_gates.json`.
The known answers run in `lake test`, and the made blocks run in the existing gate *Proposal oracle*.
The record proposes these rows. The script names are proposals:

| Gate | Command | In CI | Stage |
| --- | --- | --- | --- |
| Branch count self-test | `python3 -I scripts/test_auxpow_branch_counts.py` | `ci` / `tools` | 3 |
| Branch count of the full-header fixtures | `python3 -I scripts/auxpow_branch_counts.py --headers tests/block/mainnet-auxpow-activation-full-headers --check`, and the same for the two other fixtures | `ci` / `tools` | 3 |
| Mined AuxPoW blocks | `python3 -I scripts/mined_auxpow_block.py --check` | `ci` / `tools` | 3 |
| Mined AuxPoW blocks in Core | The comparison of the two blocks in the harness and the oracle | `core` / `compare` | 3 |
| Patched harness and the revision | The harness build with the option of the patch, then the comparison of section 10.5 with `dogelib-proposal-oracle` | A job of the `core` workflow | 3 |
| Impact run on range B, `AuxPowCoinbaseBranchBound` | The fetch of range B, then the count with `--check`, then `impact_run.py run --revision AuxPowCoinbaseBranchBound --activation 0` with `dogelib-proposal-oracle` | A job of the `core` workflow | 3 |
| Impact runs on the ranges, `AuxPowCoinbaseBranchBound` | The same steps for each of C, D, E1, E2, F and H, with `--baseline` | No | 4 |

In `scripts/release_gates.json`, each gate in CI goes under `run`, after the gates that make its inputs.
The gate of the recorded runs goes under `not_run`, with its reason.

## 12. Excluded

- A recommendation to deploy the rule. DogeLib takes no position on the activation of this rule or of any other rule.
- The choice of an activation height or mechanism, and signalling (design record 0007, section 7.4).
- Every other rule for the AuxPoW. A rule that the parent coinbase passes `isCoinBase` is a second candidate for extension E6. It is a follow-up with its own record and its own name, and this record does not design it.
- A bundle of this rule with another revision, its order of tests and its joint activation.
- Node policy: relay, mining, block templates and a limit on resources for a header below the activation height.
- A bound in the reader of a header. The rule is a test of a decoded header, and the baseline reader does not change.
- A patched Core build on a range or as a source of the rule. The patched build of section 10.5 judges four blocks.
- A node and a regtest network.
- A claim about the cost of a check in time or memory. Section 9.2 bounds two list lengths.
- A change to `AuxPow.check`, to `acceptBlockHeader` or to any other baseline definition or theorem statement.
- A claim about which headers the mainnet chain holds, beyond the counts that the count tool gives.
- A claim about the software of mining pools.
- Testnet and regtest block rules, as in design record 0010.
- Fork choice, reorganization, convergence and liveness.
- An operation of the revision in `dogelib-oracle` or `Exports`.
- Rust extraction and refinement of the revision.
- The merits of the proposal.

## 13. Decisions

**Date:** 2026-12-12. **Decision maker:** Maintainer.
The maintainer adopted each proposal as its status states.

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | Form of this scope | A design record of its own, 0018, with one rule. | An amendment of design record 0017, or one record for every AuxPoW rule. | Adopted |
| 2 | Name | `DogeLib.Proposals.AuxPowCoinbaseBranchBound`. | `AuxPowBranchBound`, which does not say which branch. | Adopted |
| 3 | Deciding source | The sentence of section 1 for the rule, and the pin for the baseline. No row in *Proposal documents*. The two prior texts are background (section 2.2). | Identifiers for RSKIP180 and for the Flokicoin file. Neither is a Dogecoin rule, so the record does not propose it. | Adopted |
| 4 | The extension | E6: a test of the full header at a height, as a field of `BlockRevision`. A copy of the index path takes the same test (section 6.2). | A revised `contextualCheckBlockHeader` that takes the full header. It changes a baseline signature. | Adopted |
| 5 | The place of the test | Place A: after the baseline header checks, and so after `AuxPow.check` and its folds. The rule-level `AuxPow.checkBounded` states place B with a target of equal acceptance (section 6.3). | Place B on both paths: the test inside the check, before the folds. A rejected header then has at most 60 fold steps, and none when the added test rejects it. It needs the predecessor lookup before `checkBlockHeader`, and it changes the error order of the pin. | Adopted |
| 6 | The order on each path | The block path: after the four checks of `checksBeforeConnect`, before E5. The index path: after step 6, before step 7 (section 6.5). | Directly after the contextual header check on both paths, where a patch of `ContextualCheckBlockHeader` would have it. On the index path a rejection by the rule then comes before the marks of step 6. | Adopted |
| 7 | `fCheckPOW` false | The test runs for both values of the flag. The strictness evidence has the three parts of section 6.6. | The test only with `fCheckPOW` true. A block-level witness of strictness is then not possible in the kernel. | Adopted |
| 8 | The genesis hash and a known hash | No test for the genesis hash on either path, and no test for a hash that the index holds. The baseline has no check there. | A test for a known hash. The step has the full header, and the entry gives the height, so the test needs no stored AuxPoW. It judges the AuxPoW of this call. The entry stays, because another AuxPoW of the same 80 bytes can have made it. The step then differs from the baseline step on a known hash, where the baseline has no check. | Adopted |
| 9 | Result types of E6 | The rejections and reasons of the revision, as E4 has them. The error holds the length. | Two more type parameters for results at the header level. | Adopted |
| 10 | Activation | One fixed height through `Activation`, with no default. The block path reads mainnet, and the index path reads the network of its context. | A signalling model first. | Adopted |
| 11 | Compatibility claim | Block-level `SoftFork`, the exact form `auxPowCoinbaseBranchBound_eq`, two witnesses at 30 and 31 hashes, and the index-level targets of section 9.4. | The block level alone. A client that checks headers then gets no result. | Adopted |
| 12 | The baseline lemma | `AuxPow.check_pad` in the baseline proof library. It has no content of the proposal. | All targets in the proposal library. | Adopted |
| 13 | The bound of 60 | `branchTest_folds_le` as a bound on two list lengths, for a header that the baseline check and the test accept. Section 9.2 states what it does not cover. | A model of cost with a count of steps. | Adopted |
| 14 | Evidence | Known answers by hand, and the mined blocks with the unpatched Core harness for the premise. Also a patched Core build as a second implementation of the revised rule. The harness build makes it under an option, from a patch in this repository. It is compared with the proposal executable on the made and the mined blocks (section 10.5). | No patched build, as design record 0017, decision 14, had it. The first form of this record proposed that, and the maintainer chose the patched build. | Adopted |
| 15 | The mined block | Two blocks on a made mainnet view at a height of at least 371,337, mined once outside CI, in a directory of their own (section 10.2). | Blocks in `tests/block/made-chain`. That chain is below height 371,337, where no header can carry an AuxPoW. | Adopted |
| 16 | Ranges | Range B in CI, and C, D, E1, E2, F and H as recorded runs. No run below height 371,337. | A run on every range of design record 0017, which adds runs without a case of the rule. | Adopted |
| 17 | The counts | The measurements of section 10.3 are not results until the count tool gives them. The tool decides on a difference. | The measurements as results of this record. | Adopted |
| 18 | Order of stages | The extension and the rule, then the soft fork on both paths. Then the executable with the mined block, the count tool and the run in CI. Then the recorded runs. | One lane for the count tool before stage 1. | Adopted |

## 14. Remaining risks

| Risk | Mitigation |
| --- | --- |
| A reader concludes that the rule bounds the work of every header. | Sections 6.3 and 9.2. Under place A a rejected header is folded first. Decision 5 gives place B, and `AuxPow.checkBounded` states it. |
| A block-level witness with `fCheckPOW` false is read as proof that the rule rejects a header of the pin. | Section 6.6. The witness has the clause about `AuxPow.check`, and the mined block gives the case with a proof of work. |
| A known hash is read as a tested AuxPoW. | Sections 6.5 and 9.4. The index holds the 80 bytes alone, and the corollaries are about the header values of the call. |
| A theorem of one path is read as a soft-fork proof of the network. | The labels of section 8 and their limits. Design record 0007, section 8.3, lists what a network claim adds. |
| The extension changes the layer for the earlier revisions. | The field has a baseline value, and `validateBlockWith_baseline` is proved with it. The existing theorems keep their statements (stage 1, condition 1). |
| The copy of the index path differs from `acceptBlockHeader`. | `acceptBlockHeaderWith_baseline` equates the two for the accepting test, so a change of the baseline that the copy does not follow fails the build. |
| The kernel cannot evaluate the witnesses in acceptable time. | `AuxPow.check_pad` gives the clause about the check without a fold of 31 hashes. If the contextual header check on the made view is too slow, the lane reduces the view, and the pull request says so. |
| The made view does not give the target value that the mined block has. | Stage 3 derives the view from the DigiShield rule and checks it with `work.next` in both programs before it mines. |
| The Core harness refuses the made view for `block.validate`. | Section 10.2. The header-level operations `block.check_pow` and `block.contextual_check` give the comparison of the premise. The comparison with the patched program has no such fallback, and its gate needs `block.validate` (section 10.5). |
| The Lean rule and the count tool share a misreading of the AuxPoW layout. | The tool reads the bytes without DogeLib code. `scripts/check_full_headers.py` already parses both branches of the fixtures in that way. |
| The measurements of a scan that is not in the repository are read as results. | Section 10.3 and decision 17. |
| An empty report is read as proof that activation changes nothing. | Section 10.4. The ranges are a sample, and a past block does not show what the software of a pool does next. |
| A Dogecoin implementation of the rule later differs from the revision, in its place or its error. | Sections 6.3 and 6.5 record the choices, and `AuxPow.checkBounded_eq_ok_iff` covers the other place. Another rule gets another name (design record 0007, section 5). |
| The soft-fork theorem holds for a revision that rejects everything. | The use witness with 30 hashes, `branchTest_eq_ok_iff` and `auxPowCoinbaseBranchBound_eq`. |
| The patched harness is read as the behaviour of Core, or as a patch that Dogecoin should take. | Section 10.5. The label is a comparison with another implementation. The program has its own name, no baseline gate uses it, and the patch stays in this repository. |
| The patch and the Lean rule share a misreading, because one project wrote both. | Section 10.5 states it. The count tool and the hand-derived verdicts do not use the patch. |
| The record is read as support for activation. | Sections 1 and 12. The record states the rule and takes no position. |

This record changes no pin, and it asks for no exception to the trust policy.
It changes no baseline definition and no agreed theorem statement.

Five of its decisions need the maintainer.
Decision 4 changes the layer of design records 0011, 0012 and 0017, and it adds a copy of the index path of design record 0008.
Decisions 5 and 6 fix the place of the test, which the pin does not fix.
Decision 12 adds a theorem to the baseline proof library for a proposal's use.
Decision 14 uses the Core harness for the premise of a proposal, and a patched build as a second implementation of the rule.

Adoption of the record establishes no target theorem, and it does not authorize the merge of a later implementation.
