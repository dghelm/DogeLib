# Soundness: Block Validation, Subsidy, and Coin Sets

This file states what the subsidy, `CheckTransaction`, `CheckBlock`, version-bits, contextual-body, `ConnectBlock`, and block-restriction proofs establish.
See [SOUNDNESS.md](../../SOUNDNESS.md) for the trust model and Gaps A to D, and [docs/coverage/blocks.md](../coverage/blocks.md) for per-operation evidence.

- **Scope**: Block subsidy, block codec, `CheckTransaction`, `CheckBlock`, version bits, `ContextualCheckBlock`, `ConnectBlock`, `validateBlock`, issuance bounds, and coin-set restriction.
- **Specification modules**: `DogeLib.Block.Subsidy`, `Block`, `Check`, `VersionBits`, `ContextualBody`, `Coins`, `TxInputs`, `SigOpCost`, `Connect`, `Validate`, and `DogeLib.Transaction.Check` and `SigOps`.
- **Proof modules**: `DogeLib.Block.Proofs.*` (`Subsidy`, `Block`, `Check`, `VersionBits`, `ContextualBody`, `SigOpCost`, `Connect`, `ConnectProperties`, `Restrict`, `Malleability`), `DogeLib.Transaction.Proofs.Check`, and `SigOps`.
- **Key boundaries**: `ContextualCheckBlock`, `ConnectBlock`, `validateBlock`, and `getDogecoinBlockSubsidy` model mainnet rules only, with random subsidies pinned to Boost 1.70.0 (A5, D2).
  No theorem proves that the real mainnet chain satisfies `csv_never_lockedIn` or that C++ signed sums never overflow outside `connect_fits`.

## Block subsidy

`getDogecoinBlockSubsidy` in `DogeLib.Block.Subsidy` follows Core's `GetDogecoinBlockSubsidy` (D104, lines 127 to 149) with the mainnet records, design record 0010, stage 0010a.
Below height 145,000 the subsidy is `(1 + rand) * COIN`, and `rand` is one value of `boost::uniform_int<>(1, maxReward)` from a `boost::mt19937`.
`subsidySeed` reads the seed from characters 7 to 13 of the display form of the previous block hash.
From 145,000 the subsidy is `(500000 * COIN) >> (nHeight / 100000)`, and from 600,000 it is `10000 * COIN`.
The source review, not a theorem, connects these definitions to Core and to Boost.

Core's text does not contain the random value.
It comes from Boost, which is no part of the Core pin: Core accepts Boost 1.60 or later.
`Mt19937` and `uniformInt` follow Boost 1.70.0 (BO1 to BO3), the release that the Core harness builds.
A Core built with a Boost release that draws in another way can pay other subsidies, and no claim here covers it.
[SOURCES.md](../../SOURCES.md#reference-pins) records the Boost pin.

`uniformInt` covers one branch of Boost's `generate_uniform_int`: `int` bounds, a 32-bit engine and `2 ≤ maxValue ≤ 2^31 - 1`.
On mainnet `maxReward` is 999,999 or 499,999, so `getDogecoinBlockSubsidy` stays in that branch.
The definitions use natural numbers where Boost uses 32-bit unsigned values.
On the stated domain no step of Boost's arithmetic wraps. That statement is a comment in the source, not a theorem.

The domain of `getDogecoinBlockSubsidy` is a height from 0 to `2^31 - 1`.
It has the mainnet records only.

Boost's rejection loop has no bound, and the library has no proof that it ends.
So `uniformInt` takes fuel, and `getDogecoinBlockSubsidy` returns `fuelExhausted` when the draw rejects that many words.
`fuelExhausted` is no result of Core.
The oracle uses `subsidyFuel`, 624 words.
A run outside CI compares all `2^28` seeds for both ranges, and the oracle returns a value for each ([COVERAGE.md](../../COVERAGE.md#operations), *Block subsidy*).
That run is test evidence for the compiled code, not a theorem about `uniformInt`.

`uniformInt_preimages` is about one word of the draw, `uniformIntAccept`, on the two mainnet ranges.
The bucket sizes are 4,294 and 8,589, and `maxReward * bucket ≤ 2^32`.
A word gives `value` exactly when `1 ≤ value ≤ maxReward` and the word lies in `[(value - 1) * bucket, value * bucket)`.
A word is rejected exactly when it is at least `maxReward * bucket`.
So each value has exactly `bucket` words, and a draw by remainder or with another bucket size fails the statement.

The theorem does not relate `uniformIntAccept` to Boost's code.
It says nothing about the generator or about the number of words that a draw reads.

`Mt19937.output_seed_10000` shows that output 10,000 of the default seed 5489 is 4123659995, the value that the C++11 draft requires of `mt19937` (S3).
It is one output of one seed.
The kernel evaluates the array updates of `seed` and `twist` slowly, so the proof evaluates a list evaluator in their place.
`Mt19937.output_seed_eq` proves that the evaluator gives the outputs of `seed`, `twist` and `next` for every seed and every output number.
The evaluator is in the proof library, and no compiled code runs it.

No theorem states a distribution of the subsidy, and none bounds its value.
`getDogecoinBlockSubsidy` does not read a coinbase.
`connectBlock` adds the fees to the subsidy and compares the sum with the coinbase value (D101, line 1996).
[`connect_value_bound`](#connect_value_bound-a-block-adds-at-most-its-subsidy) bounds the value that an accepted block adds by its subsidy, on a coin set whose amounts are in range.

The comparison evidence is in [COVERAGE.md](../../COVERAGE.md#operations).
`lake test` runs Core's three subsidy tests (D105) through the compiled code.
The oracle operation `block.subsidy` compares the definition with Core's own function ([B4](../../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).
Its cases include every mainnet height from 1 to 145,000.
[docs/reviews/subsidy.md](../reviews/subsidy.md) records a model read of the definitions against Core and Boost.

By `#print axioms` with Lean `v4.36.0`, `Mt19937.output_seed_eq` and `Mt19937.output_seed_10000` depend on `propext`, `Classical.choice` and `Quot.sound`.
`uniformInt_preimages` depends on `propext`, `Classical.choice` and `Quot.sound`.

## Block codec, `CheckTransaction` and `CheckBlock`

`Block.read` and `Block.encode` in `DogeLib.Block.Block` follow `CBlock::SerializationOp` (D108): a full header, a CompactSize count and the transactions.
`checkTransaction` in `DogeLib.Transaction.Check` follows Core's `CheckTransaction`, and `checkBlock` in `DogeLib.Block.Check` follows `CheckBlock` (D106).
`Transaction.getLegacySigOpCount` in `DogeLib.Transaction.SigOps` follows `GetLegacySigOpCount` with `CScript::GetSigOpCount(false)` (D106, D107).
They are the second part of design record 0010, stage 0010a.
The source review, not a theorem, connects these definitions to Core.

Each check returns Core's first failure in source order.
An error has the reject reason, the denial-of-service score and the reject code that Core's `CValidationState` holds, and `checkBlock` also gives `CorruptionPossible`.
`checkBlock` reports each failure of the header check as `high-hash`, as `CheckBlockHeader` does.

The definitions differ from the C++ in these places:

- `CheckBlock` returns true at once when the memory-only member `fChecked` is set. `checkBlock` has no such state. It is the check of a block with `fChecked` false. A block that Core reads into a new `CBlock` has that state. The reader does not clear the member, so a read into an object with `fChecked` set is outside the definition.
- `checkOutputs` adds the output amounts in the integers. Core adds in `int64_t`, and the sum there is at most `2 * MAX_MONEY`, below `2^63`. That bound is an argument in the module documentation, not a theorem.
- The counts of signature operations are natural numbers. Core counts in `unsigned int`. `checkBlock` reduces the product with `WITNESS_SCALE_FACTOR` modulo `2^32` before the comparison, so the two agree for every count.
- `hasDuplicate` inserts a numeric key of each outpoint into a `Std.TreeSet`, where Core inserts the outpoints into a `std::set`. The order of the keys is not Core's order of outpoints, and the test does not depend on the order. `hasDuplicate_eq_hasDuplicateScan` proves it equal to `hasDuplicateScan`, which compares every pair, and `hasDuplicate_eq_not_nodup` proves that it is true exactly when two inputs have the same outpoint.
- The instruction reader of the sigop count covers a script of fewer than `2^31` bytes, the domain of `readOp`. The count reads with `nextOp`, and `nextOp_view` proves that `nextOp` reads the instructions that `readOp` reads.
- `checkBlock` takes the network of its header check as a parameter. The oracle and the comparison use mainnet, and testnet and regtest have no comparison evidence here.

No statement of `CheckTransaction` or `CheckBlock` reads a witness stack, so the definitions take the base fields of each transaction.
A block with witness data can pass `checkBlock`. `ContextualCheckBlock` rejects such a block on main and test, and DogeLib defines that function for mainnet only ([the contextual block body](#the-contextual-block-body)).

`Block.read_encode_allowWitness` and `Block.read_encode_base` are round trips over encoder output, under the conditions `Block.RoundTripsAllowWitness` and `Block.RoundTripsBase`.
Those conditions bound every count by `MAX_SIZE` and require a payload exactly when the AuxPoW flag is set.
In the witness-allowed mode each transaction must also have witness data, or an input, or no output.
The base-mode reader returns the base projection of the block, without witness stacks.
Neither theorem says that an accepted byte string is the encoding of its result, and neither says which error the reader reports.

`MerkleDuplication.root_eq_and_mutated` is about `merkleRoot` and `merkleMutated`.
`MerkleDuplication xs ys` holds when `ys` comes from `xs` by one or more duplications of a trailing subtree.
One step appends a copy of the last `2^k` hashes of a list of `2^k * c` hashes, for an odd `c` of at least 3.
The theorem shows that `ys` has the root of `xs` and sets the mutation flag.
It assumes nothing about SHA-256.

`checkBlock_rejects_merkleDuplication` carries that result to blocks.
Let `checkBlock` accept a block with the Merkle check, and let a second block have the same header and a `MerkleDuplication` of its transaction IDs.
Then `checkBlock` rejects the second block with `duplicateTransactions`, the reject reason `bad-txns-duplicate`.
A definition that compared only the root would accept both blocks, which is the fault of CVE-2012-2459.
The theorem does not cover two lists with one root for another cause, such as a hash collision.
It is a statement about `checkBlock`, and it does not show that Core's `CheckBlock` has the property.

`checkBlock_transactions_eq_of_merkleRoot_eq` and `checkBlock_transactions_unique` cover every other list with the root of an accepted block.
Each has two further cases in its conclusion.
One is a collision between two inputs of the two trees.
The other is a coinbase whose serialization is the 64 bytes of two nodes of the other tree.
[Transaction lists with one Merkle root](headers.md#transaction-lists-with-one-merkle-root) states them.

`Script.getSigOpCount_le` bounds the count of a script by 20 times the number of its bytes.
It does not bound the count of a block, and no theorem shows that Core's `unsigned int` count never wraps.
`checkBlock` needs no such theorem, because it takes the product modulo `2^32`.

No theorem relates `checkTransaction` to a property of the outputs, and none states which failure comes first.
The comparison with Core tests the order of the failures ([COVERAGE.md](../../COVERAGE.md#operations)).

The comparison evidence is in [COVERAGE.md](../../COVERAGE.md#operations).
`lake test` runs Core's corpus, Core's sigop test and the genesis block through the compiled code.
Two records of `tx_invalid.json` have comments that name `MAX_MONEY`, with amounts near the bound of Bitcoin, 2,100,000,000,000,000.
Dogecoin's bound is `10^18`, so `CheckTransaction` accepts both records, and they fail Core's test for another reason.
The oracle operations `tx.check` and `block.check` compare the definitions with Core's own functions ([B4](../../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).

`block.check` also runs on 11,018 real mainnet blocks with both flags: 11,001 with `--mainnet-blocks` and the 17 rule-change blocks of the full run.
[D3](../../SOUNDNESS.md#d3-wrong-fixtures) states how each block is authenticated.
It also states what the comparison shows for a block with no pinned hash.
[docs/reviews/blockcheck.md](../reviews/blockcheck.md) records a model read of the definitions against Core.

By `#print axioms`, `MerkleDuplication.root_eq_and_mutated` and `Script.getSigOpCount_le` depend on `propext` and `Quot.sound`.
`Script.getSigOpCount_eq_scanOps`, `nextOp_view` and `foldOps_eq` depend on `propext` and `Quot.sound`.
`OutPoint.key_inj` depends on `propext` and `Quot.sound`, and `hasDuplicateScan_eq_not_nodup` on `propext` only.
`hasDuplicateFrom_iff`, `hasDuplicate_eq_not_nodup` and `hasDuplicate_eq_hasDuplicateScan` depend on `propext`, `Classical.choice` and `Quot.sound`.
`checkBlock_rejects_merkleDuplication`, `Block.read_encode_allowWitness` and `Block.read_encode_base` depend on `propext`, `Classical.choice` and `Quot.sound`.

## Version bits

`DogeLib.Block.VersionBits` models Core's `VersionBitsState`, as `AbstractThresholdConditionChecker::GetStateFor` computes it (D102).
A deployment has a start time, a timeout, a signalling bit, a confirmation window and an activation threshold.
`versionBitsCondition` is Core's `Condition`: a block signals a deployment when the top three version bits are `001` and the deployment's bit is set.
`versionBitsWalk` folds `thresholdStep` over the period boundaries from the genesis period.
`thresholdStep` folds the reset of Core's backward walk into one step: a boundary whose median time is below the start time gives `DEFINED` whatever the state before it.
So the fold over every boundary equals `GetStateFor` at the last boundary.
The source review, not a theorem, connects the fold to the imperative algorithm of Core, and the run outside continuous integration gives the empirical evidence.
That run of 2026-11-13 compared the full walk with Core at 11 period boundaries through the CSV window on the real mainnet header chain, and agreed at each for CSV and SegWit, across `DEFINED`, `STARTED` and `FAILED`.

`csv_never_lockedIn` takes a chain of full headers from the mainnet genesis in which every header passed `checkBlockHeader .mainnet`.
On mainnet `checkBlockHeader` runs `CheckAuxPowProofOfWork` with a strict chain ID of `0x62`.
That check accepts a header only if it is legacy, with version 1 or 2, or has the chain ID `0x62`.
Both leave the top three version bits `000`, so `versionBitsCondition_false_of_checkBlockHeader` shows that no such header signals.
With no signals every period has a zero count, and a walk with no signals never leaves `DEFINED`, `STARTED` or `FAILED`.
So the CSV and SegWit states are never `LOCKED_IN` or `ACTIVE`.

The hypothesis is about a genesis-rooted chain whose headers pass the check, and an arbitrary supplied index does not meet it.
No theorem shows that the real mainnet chain meets the hypothesis.
The median time of each boundary comes from the chain, so the conclusion holds whatever the times are.
The theorem does not cover testnet, where `fStrictChainId` is false, or regtest.

`versionBits_shortcut` takes a positive threshold, a boundary list with no signals and the shortcut's result at the last boundary.
When the median is below the start time the state is `DEFINED`, and when it is at or after the timeout the state is `FAILED`.
The `FAILED` case uses `walk_notLockedIn`: with a positive threshold, a walk over boundaries with no signals is never `LOCKED_IN` or `ACTIVE`.
So the state before the last boundary is `DEFINED`, `STARTED` or `FAILED`, and each goes to `FAILED` at or after the timeout.
The threshold hypothesis is necessary: with a threshold of 0, a period with no signals can enter `LOCKED_IN`.

`versionBitsWalk_reset` shows that a boundary whose median time is below the start time resets the walk.
Take any boundaries before such a boundary and any boundaries after it.
Then the walk over all of them gives the state of the walk over the boundaries after it, from `DEFINED`.
The theorem holds for every threshold and every signal count.
`versionBitsStateFull_of_reset` applies it to the boundaries of a chain from the genesis block.
The reset is the stop of Core's backward walk: Core walks forward only over the boundaries above the latest boundary below the start time.

`block.validate` uses this walk at every aligned boundary whose median time is at or after the CSV start (design record 0011, stage 4, and [issue 288](https://github.com/dghelm/DogeLib/issues/288)).
Its adapter `csvWindowState` walks back from the aligned boundary to the latest boundary whose median time is below the CSV start.
When the walk passes the first boundary, it stops at Core's null boundary below the first period, whose state is `DEFINED`.
For each boundary above that one, it reads the median time and the CSV signal count from the request's chain view and versions.
Then it returns `versionBitsWalk` over those boundaries.

No theorem shows that these boundaries are those of `chainBoundaries` of the chain from the genesis block.
The adapter computes them from a finite view, and the request supplies that view, as for every other context of `block.validate`.
A comparison gives the evidence for the adapter.
In `scripts/test_core_pass.py`, the oracle and the harness report the same state in `block.validate` at 30 boundaries of seven synthetic chains.
The states cover all five, and each equals both full walks.
Four of the chains have states derived by hand.
They are a lock-in and then the timeout, one signal below the threshold and then the timeout, and a first boundary in the window and past the timeout.

The made chain of `scripts/made_signalling_chain.py` starts at the genesis block and runs with `check_pow` false.
It locks CSV in and reaches `ACTIVE` past the timeout, and both programs report the same states and records.
The ranges E1 and E2 compare the states on mainnet ([recorded runs](../comparison-evidence.md#the-csv-window-ranges-e1-and-e2)). Both programs report `DEFINED` and `STARTED` in E1, and `STARTED` and `FAILED` in E2.
The walk can give `ACTIVE` on a made chain that signals. `block.validate` then returns the error `outside_model` before the checks of the block, because its context holds the aligned boundary's median time and not the predecessor's.

On mainnet the walk changes no verdict.
`block.validate` reads the state only to test whether CSV is active, and `csv_never_lockedIn` shows that it is not, on a chain that meets its hypothesis.
The walk lets a request whose boundary is in the gap get a result in the place of an adapter error.

By `#print axioms`, `csv_never_lockedIn` and `versionBitsCondition_false_of_checkBlockHeader` depend on `propext`, `Classical.choice` and `Quot.sound`, and `versionBits_shortcut` depends on `propext` and `Quot.sound`.
With Lean `v4.36.0`, `versionBitsWalk_reset` depends on `propext` and `Quot.sound`, and `versionBitsStateFull_of_reset` on `propext`, `Classical.choice` and `Quot.sound`.

## The contextual block body

`DogeLib.Block.ContextualBody` models Core's `ContextualCheckBlock` on mainnet (D110), the third part of design record 0010, stage 0010a.
`contextualCheckBlockBody` checks the finality of every transaction, the BIP34 coinbase height from 1,034,383, the absence of witness data, and the block weight, in Core's order.
The source review, not a theorem, connects the definition to Core.

The body takes the CSV and SegWit states as inputs, where Core calls `VersionBitsState`, and reads only whether each state is `ACTIVE`.
`csv_never_lockedIn` and `segwit_never_active` show that neither is active on a header chain from the mainnet genesis in which every header passed `checkBlockHeader .mainnet`.
No theorem shows that the real mainnet chain meets this hypothesis.
On a chain that meets it, the lock-time cutoff is always the block time, and the witness-commitment branch never runs.
So on such a chain the two reasons behind that branch, `bad-witness-nonce-size` and `bad-witness-merkle-match`, are unreachable.
This body returns the adapter error `segwitActive` on an active SegWit state, which the mainnet comparison never sends, and it never returns those two reasons.

The harness builds the block's predecessor and the aligned version-bits boundary from the request's chain, and lets Core compute `VersionBitsState`.
At a boundary whose median time is at or after the CSV timeout, the harness installs `THRESHOLD_FAILED` for CSV and SegWit in this operation.
It writes the state into `versionbitscache` for that request only.
The seed lets the harness answer without the dense block history that Core's walk would otherwise read.

For `block.contextual_check_body`, a boundary in the gap between the CSV start and timeout is an adapter error, outside the comparison domain.
So no continuous-integration request depends on the seed in that gap.
`block.validate` walks from the CSV start on in both programs, from a chain with versions. The harness installs no seed when the chain reaches the base of the walk (see *Version bits* above). With a short history past the timeout it installs the same seed ([the assumed state of a short history](#the-assumed-state-of-a-short-history)).
This seed is a harness input, so the comparison trusts it.

`csv_never_lockedIn` shows that the state is never `LOCKED_IN` or `ACTIVE` on a chain that meets its hypothesis.
With Core's positive threshold, `versionBits_shortcut` then shows that the full walk gives `FAILED` at a boundary at or after the timeout.
The source review connects the walk to Core's `GetStateFor`, so on such a chain `FAILED` is Core's own result.

No theorem shows that the real mainnet chain meets the hypothesis.
The version-bits walk outside continuous integration gives finite evidence for the real chain.
On 2026-11-13 it agreed with Core's `VersionBitsState`, which ran on the full chain without the seed, at 11 period boundaries through the CSV window.
The boundaries include some at or after the timeout, and the run compared both CSV and SegWit.
The run checks the links and the pinned checkpoints of the fetched headers.
It does not run `checkBlockHeader` on them, and it compares only those 11 boundaries.

`bad-blk-weight` is reachable when the body runs alone, because the body has no base-size check.
`contextualBody_badBlkWeight_unreachable_after_checkBlock` shows that `block.validate` of stage 0010b, which runs `CheckBlock` first, cannot reach it when the AuxPoW payload transaction has no witness data.

After `CheckBlock` accepts a block, the base size is at most `MAX_BLOCK_BASE_SIZE`.
If any transaction has witness data, the witness check returns `unexpected-witness` before the weight check.
Otherwise, under the hypothesis that the AuxPoW payload transaction has no witness data, the full size equals the base size, so the weight is four times the base size and at most `MAX_BLOCK_WEIGHT`.
That hypothesis excludes some real mainnet blocks: pull request #152 found that the AuxPoW parent coinbase of blocks 6,455,642, 6,456,071 and 6,456,247 carries witness data that Core accepts.
The theorem does not cover a block whose AuxPoW payload transaction has witness data.

The comparison evidence is in [COVERAGE.md](../../COVERAGE.md#operations) and [docs/comparison-evidence.md](../comparison-evidence.md#contextual-block-body-comparison-evidence).
`block.contextual_check_body` compares the verdict, the reject reason, the denial-of-service score and the reject code with Core's own `ContextualCheckBlock` ([B4](../../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).
[docs/reviews/contextualbody.md](../reviews/contextualbody.md) records a model read of the definitions against Core.

By `#print axioms`, `contextualBody_badBlkWeight_unreachable_after_checkBlock` and `segwit_never_active` depend on `propext`, `Classical.choice` and `Quot.sound`.

## The coin set, `CheckTxInputs` and `ConnectBlock`

Five modules model Core's `ConnectBlock` on mainnet and the functions that it calls: `DogeLib.Block.Coins`, `TxInputs`, `SigOpCost`, `Connect` and `Validate` (D113 to D116, design record 0010, stage 0010b).
`Validate` also gives the order of the five checks of a new block.
The source review, not a theorem, connects the definitions to Core.
[docs/reviews/connect.md](../reviews/connect.md) records a model read of the definitions against Core.

**The coin set.**
`CoinSet` has one `TxCoins` entry for each transaction ID, as Core's `CCoins`.
It leaves out `nVersion`, `Cleanup`, the cache flags and the layers of caches, and it removes an entry that becomes pruned.
Each read of validation goes through `IsAvailable` or `IsPruned`, so none of these differences changes a result that the definitions use.
No theorem states this.
The map is `Std.TreeMap` of Lean's standard library, which `lake exe check-decls` accepts as code that the kernel can unfold.

**The arithmetic domain.**
Core adds `int64_t` amounts in four places before any range check (design record 0010, section 3):

- `GetValueIn` adds the amounts of a transaction's coins.
- `ConnectBlock` adds each fee to `nFees` before `CheckInputs` runs.
- `ConnectBlock` adds the subsidy to `nFees`.
- `CheckTxInputs` adds each amount before it tests the amount and the sum.

A sum outside the `int64_t` range is undefined behaviour in C++, so Core's source does not define its result on such a block.
The definitions compute in the integers.
When one of those sums leaves the range, `connectBlock` returns `outOfDomain`.
That result is not a verdict, and it claims nothing about Core.

`connect_fits` proves that `connectBlock` never returns `outOfDomain` under two hypotheses:

1. `CoinSet.ValuesInRange`: every output that the coin set holds has an amount from 0 to `MAX_MONEY`.
2. `spentValue`, plus `MAX_MONEY` and the subsidy, is below `2^63`.

`spentValue` adds the amounts of the coins that all input occurrences of the block spend.
It values each transaction against the set just before it, with the unchecked change `applyTransaction` between transactions.
So it counts a coin that an earlier transaction of the block created.
It is defined for every block, so the bound also covers a block that `connectBlock` rejects.

Hypothesis 1 holds for the empty set, and the oracle refuses a supplied amount above `MAX_MONEY`.
`connectBlock` runs `CheckTransaction` on every transaction before it changes the set.
`applyTransaction_range` shows that the change of one such transaction keeps hypothesis 1.
`connect_valuesInRange` shows that the result of an accepted `connectBlock` keeps it.
Hypothesis 2 holds for real blocks by a wide margin.
It does not hold for the total supply, which is above `2^63` koinu, so the theorem is about one block and not about a chain.

`connect_fits` is a statement about the Lean sums.
It does not prove that Core's compiled code computes those sums, or that a compiler keeps the source order of Core's additions.

**The unreachable fee reasons.**
`checkTxInputs_ne_feeNegative` and `checkTxInputs_ne_feeOutOfRange` prove that `checkTxInputs` never returns the two fee failures.
The second holds for an output total that is not negative.
`connectBlock_ne_feeNegative` and `connectBlock_ne_feeOutOfRange` prove that `connectBlock` never rejects a block with either reason.
They hold for every verifier, context, coin set and block.

**The sequence-lock reason.**
The reason `bad-txns-nonfinal` of `ConnectBlock` has no theorem, and `connectBlock` has no such test.
The module `DogeLib.Block.Connect` cites the argument.
Without an active CSV state, Core's lock pair is (-1, -1), and no height or median time past is below 0.
With an active CSV state `connectBlock` returns `csvActive`, which is outside the model.
`csv_never_lockedIn` shows that this state does not occur on a mainnet header chain whose headers pass the header checks.

**Results outside the model.**
`connectBlock` returns six results that are not Core's: `outOfDomain`, `csvActive`, `scriptUnsupported`, `subsidy`, `newCoinsExist` and `contextBounds`.
`newCoinsExist` marks a transaction that is not a coinbase and has the ID of an entry that is not pruned.
Core's `ModifyNewCoins` then throws `std::logic_error` or replaces the entry, by the state of its cache.

With BIP30 enforced, an earlier transaction of the same block made that entry, so two transactions of the block have one ID.
Two equal transactions do not reach the result, because the second finds its inputs spent.
So only a collision of double SHA-256 reaches it.
With BIP30 skipped, an entry of an earlier block also reaches it.
No theorem states this, and no comparison request reaches the result.

**Script verification.**
`connectBlock` takes the elliptic-curve check as the parameter `verify`, as `verifyLegacySpend` does.
The oracle passes `coreVerifier`.
The agreement of `coreVerifier` with Core is the A1 claim of [Secp256k1 public-key parser and Core's verifier](cryptography.md#secp256k1-public-key-parser-and-cores-verifier).
The theorems of `DogeLib.Block.Proofs.Malleability` state that the script loop accepts three changes of a `scriptSig` under `connectScriptFlags` ([malleability of a `scriptSig`](script.md#script-worked-property-malleability-of-a-scriptsig)).

The definition describes Core with no script-check threads and no assumed-valid block, where Core checks every script in input order.
With check threads, the reject reason is that of the first failing check that a thread reports.
With an assumed-valid block, Core skips the scripts.
Neither configuration is modelled.

**The readers of the signature-operation cost.**
`getSigOpCountAccurate` and `p2shSigOpCount` read scripts with `nextOp`, in steps linear in the length of the script (issue #149).
`getSigOpCountAccurate_eq_scanOps` proves the accurate count equal to `accurateSigOps` over the opcodes of `scanOps`.
`p2shSigOpCount_eq_lastPushFrom` proves the P2SH count equal to the same count with the loop `lastPushFrom`, which reads with `readInstruction`.
By `#print axioms`, `getSigOpCountAccurate_eq_scanOps` depends on `propext` and `Quot.sound`.
`lastPushFrom_eq_lastPushLoop` and `p2shSigOpCount_eq_lastPushFrom` depend on `propext`, `Classical.choice` and `Quot.sound`.

**Block validation.**
`validateBlock` is the composition of the five checks in the order of `AcceptBlockHeader`, `AcceptBlock` and `ConnectBlock`.
It is not Core's `AcceptBlock` or `ProcessNewBlock`: it has no block index, it chooses no chain, and it writes nothing.
The caller supplies the view of the predecessor and establishes that `hashPrevBlock` names it.

The comparison evidence is in [COVERAGE.md](../../COVERAGE.md#operations) and [docs/comparison-evidence.md](../comparison-evidence.md#block-validation-comparison-evidence).
`block.validate` compares each block's verdict, reason, score and code with Core's own functions, and compares the digests of the coins ([B4](../../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).

By `#print axioms` with Lean `v4.36.0`, `connect_fits`, `connectBlock_ne_feeNegative` and `connectBlock_ne_feeOutOfRange` depend on `propext`, `Classical.choice` and `Quot.sound`, and `checkTxInputs_ne_feeNegative` and `checkTxInputs_ne_feeOutOfRange` depend on `propext` and `Quot.sound`.

## `connect_spends_available`: each input spends a present coin

`connect_spends_available` (in `DogeLib.Block.Proofs.ConnectProperties`) is the first property of design record 0010, section 6.
Suppose that `connectBlock` accepts a block on a coin set, and that the block's hash is not the hash of the mainnet genesis block.
Let `tx` be a transaction of the block that is not a coinbase.
`coinsBefore` is the set just before `tx`: the first set after the changes of the earlier transactions of the block.
So a coin that an earlier transaction of the block created is in `coinsBefore`, unless a transaction between them spent it.
The theorem has three conclusions:

1. The outpoints of the inputs of `tx` are pairwise different.
2. Every input of `tx` has a coin in `coinsBefore`.
3. After the spends of `tx`, no input of `tx` has a coin.

Conclusion 1 is the part that excludes the bug class of CVE-2018-17144, in which one transaction of a block names an outpoint twice.
Without it, conclusion 2 holds for two inputs that name one present coin.
The proof takes conclusion 1 from the duplicate-input check of `checkTransaction`, which `checkBlock` runs inside `connectBlock`.

The theorem holds for every verifier, both values of `fJustCheck`, every context and every coin set.
It does not need `CoinSet.ValuesInRange`.
`connectBlock_ok_coins` shows that `coinsBefore` at the end of the block is the new set of the result.

**The genesis hash.**
`connectBlock` accepts a block with the hash of the mainnet genesis block after `checkBlock` accepts it and before the transaction loop.
Core's `ConnectBlock` does the same (D114, lines 1804 and 1821 to 1825).
`connectBlock_genesis` states that case: the result is the unchanged set, with no change.

Conclusions 2 and 3 describe the transaction loop, which does not run in that case.
So the theorem has the hypothesis that the hash is another one.
The hypothesis follows Core's own special case.

**Coins as created, not outpoints.**
Conclusion 3 is about the set after the spends of `tx` and before the outputs of `tx` enter.
A later transaction with the same ID can create another coin at an outpoint that was spent.
That can occur when every coin of the earlier entry is spent, or for a coinbase with BIP30 skipped.
The theorem does not exclude a spend of the later coin, because it is another coin at the same outpoint.

The theorem does not say that the scripts of the inputs pass, that a coinbase coin is mature, or that the amounts suffice.
`connectBlock` tests those conditions, and `connect_inputs_checked` states them ([next section](#connect_inputs_checked-what-an-accepted-block-checked-for-each-input)).

## `connect_inputs_checked`: what an accepted block checked for each input

`connect_inputs_checked` (in `DogeLib.Block.Proofs.Validate`) has the hypotheses of `connect_spends_available`.
`connectBlock` accepts a block on a coin set, and the block's hash is not the hash of the mainnet genesis block.
`tx` is a transaction of the block that is not a coinbase.
The theorem has four conclusions:

1. The output total of `tx` is at most `inputValue` of `coinsBefore`. That value is the sum of the amounts of the coins that the inputs name.
2. Every input of `tx` has a coin in `coinsBefore`.
3. A coin from a coinbase is mature: its height plus its `coinbaseMaturity` is at most the height of the block.
4. `inputContext?` gives a context for the input, and `verifyLegacySpend` accepted it against the script of the coin. The flags are `connectScriptFlags` of the height of the block, and the verifier is that of the call.

`inputValue` adds the amount of the coin of each input, so a coin that two inputs name would count twice.
Conclusion 1 of `connect_spends_available` excludes that case.

**The maturity.**
Core selects `nCoinbaseMaturity` with `GetConsensus(coins->nHeight)`, the height of the coin and not of the spending block (D114, lines 1431 to 1438).
`coinbaseMaturity` does the same: 30 for a coin below height 145,000, and 240 from that height.
The statement is in the natural numbers. `checkInputValues` tests the difference of the two heights in the integers, and the two forms are equivalent.

**The script checks.**
Conclusion 4 follows the model, which runs the script of every input.
Core runs the scripts only when `fScriptChecks` is true (D114, lines 1481 and 1978).
`fScriptChecks` starts true (line 1827).
Core can clear it for a block that is an ancestor of the block of `hashAssumeValid` and of the best header (lines 1828 to 1850).

The option `-assumevalid` sets that hash, and its mainnet default is not null (`src/init.cpp`, line 953, and `src/chainparams.cpp`, line 117).
So a node with the default options can accept such a block without a script check, and conclusion 4 does not describe that run.
`connectBlock` is the case of a null `hashAssumeValid`, which is also the configuration of the [Core harness](oracle-and-harness.md).

**The flags.**
`connectScriptFlags` gives `P2SH`, with `DERSIG` from height 1,034,383 and `CHECKLOCKTIMEVERIFY` from height 3,464,751.
No other flag occurs, because `connectBlock` returns `csvActive` on an active CSV state.

**The verifier.**
The verifier is a parameter, as in `connectBlock`.
Conclusion 4 says that `verifyLegacySpend` accepted with that verifier.
A statement about a signature needs a hypothesis on the verifier, or `coreVerifier` ([Script](script.md)).

The theorem holds for every verifier, both values of `fJustCheck`, every context and every coin set.
It does not need `CoinSet.ValuesInRange`.
It says nothing about the coinbase, about a block with the genesis hash, or about Core's coin database.
`validateBlock_inputs_checked` gives the same four conclusions for a block that `validateBlock` accepts, at the height of its context.
It has the same hypothesis on the hash of the block.

[`tests/downstream/Consumer.lean`](../../tests/downstream/Consumer.lean) uses that theorem in `accepted_block_recovery_spend`.
Take an input of such a block that meets the premises of the multisig template with a recovery key.
It satisfies one of the two branches of `multisigRecovery_sound_coreVerifier`.

By `#print axioms`, `connect_inputs_checked` and `validateBlock_inputs_checked` depend on `propext`, `Classical.choice` and `Quot.sound`.

## `connect_value_bound`: a block adds at most its subsidy

`connect_value_bound` is the second property of design record 0010, section 6.
`CoinSet.totalValue` is the sum of the amounts of all the outputs that the entries of a set hold, in the integers with no bound.
Suppose that the coin set has amounts in range (`CoinSet.ValuesInRange`), and that `connectBlock` accepts a block on it.
Then the total value of the new set is at most the total value of the first set plus `subsidyValue` of the context.

The total counts each coin that `CoinSet.coin` returns once.
It also counts an output that `CoinSet.coin` cannot return.
Such an output is in an entry whose key is not `txidKey` of a transaction ID, or it has an index of `2^32` or more.
`CoinSet.addTx` stores each entry under `txidKey` of its transaction ID, and no theorem states that a set has no such output.
An extra output only raises the total, so the bounds of this section also bound the coins that `CoinSet.coin` returns, for amounts that are not negative.

Design record 0010 also lists a successful subsidy and the arithmetic domain of its section 3 as assumptions.
For a block whose hash is not the genesis hash, `connectBlock_ok` derives from acceptance that the subsidy has a value.
Acceptance also means that the result is not `outOfDomain`, so each sum that the run tested was in the `int64_t` range.
Acceptance does not give the bound of `connect_fits`, which is a sufficient condition for that domain and not a necessary one.
So the theorem has `CoinSet.ValuesInRange` as its only hypothesis besides acceptance.
For a block with the genesis hash, the set does not change, and the bound holds because a subsidy is not negative.

The proof follows the fees.
A transaction that is not a coinbase removes the coins of its inputs and adds its outputs, and `nFees` grows by the difference.
`checkBlock` accepts one coinbase, in the first position, and `connectBlock` accepts it only when it pays at most `nFees` plus the subsidy.
The proof needs the pairwise different outpoints of `connect_spends_available`: a coin that two inputs name would count twice in `nFees` and leave the set once.

The bound is an upper bound only, for three reasons:

- A coinbase can pay less than `nFees` plus the subsidy.
- An unspendable output does not enter the set.
- A new entry replaces an earlier entry of the same transaction ID, whose coins leave the set. The proof uses `CoinSet.ValuesInRange` here, and only for the lower bound 0.

`connect_valuesInRange` proves that the new set has amounts in range, so the hypothesis holds again for the next block.
The theorem relates two Lean sums.
It does not show that Core's coin database has that total.
`subsidyValue` is the subsidy of the supplied context, whether or not the context belongs to the block.

## `chain_issuance_bound`: a chain holds at most the sum of its subsidies

`chain_issuance_bound` is the third property of design record 0010, section 6.
`connectChain` runs `connectBlock` on a list of blocks in order, each with its own context, and gives each block the set of the block before.

Take a block with the hash of the mainnet genesis block, and a list of blocks after it.
Suppose that `connectChain` accepts all of them from the empty set.
Suppose also that the contexts are linked (`ChainLinked`).
So the heights are 1, 2 and so on, and each previous hash is the hash of the block before.
Then the total value of the final set is at most `chainSubsidy`, the sum of the subsidies of those heights and hashes.

The genesis block adds no coin, so its subsidy is not in the sum.
The empty set has amounts in range, and `connect_valuesInRange` keeps that property, so the theorem has no hypothesis on amounts.
The sum is an integer with no `int64_t` bound, because the supply is above `2^63` koinu.
The bound is an upper bound only, for the three reasons of `connect_value_bound`.

`connectChain_issuance_bound` is the same bound for any supplied contexts, from any set with amounts in range.
In that statement a height can repeat, so it is not a statement about a chain without `ChainLinked`.

The theorem is about `connectBlock` block by block, on the Lean definitions.
It does not include the header checks or `ContextualCheckBlock`, and it does not say which chain a node selects.
`ChainLinked` does not require that `hashPrevBlock` of a header is the hash of the block before, because `connectBlock` does not read that field.
The fields `bip34Ancestor` and `csvActive` of each context are free.

`lake test` pins `CoinSet.totalValue` and `chainSubsidy` on a chain of the genesis block and one block at height 1 ([COVERAGE.md](../../COVERAGE.md#operations)).

The comparison with Core on real blocks checks the bound by execution, not by proof.
On a replay from the genesis block, `block.validate` reports `CoinSet.totalValue` at each multiple of 1,000 and at the end.
Core's harness reports the sum of its own coin view at the same points, and the two must be equal.
Each total must also be at most the sum of the subsidies from height 1 to its height ([oracle](../oracle.md#total-value)).
The comparator computes that sum from `block.subsidy`, so it checks the statement of `chain_issuance_bound` on these blocks with `getDogecoinBlockSubsidy` in the place of `subsidyValue`.
The two are equal whenever the subsidy has fuel, and a subsidy without fuel is a request error of `block.subsidy`.

By `#print axioms`, `connect_spends_available`, `connect_valuesInRange`, `connect_value_bound`, `connectChain_issuance_bound` and `chain_issuance_bound` depend on `propext`, `Classical.choice` and `Quot.sound`.

## `validateBlock_ok_iff`: an accepted block passed the five steps

`validateBlock_ok_iff` (in `DogeLib.Block.Proofs.Validate`) states an accepted `validateBlock` as five conditions.
`validateBlock` accepts a block with a result exactly when all five hold:

1. `checkBlockHeader` accepted the header, or `fCheckPOW` is false, or the header has the hash of the mainnet genesis block.
2. `contextualCheckBlockHeader` accepted the pure header with the fields of the context, or the header has the genesis hash.
3. `checkBlock` accepted the block with the two flags of the call.
4. `contextualCheckBlockBody` accepted the block at the height of the context.
5. `connectBlock` accepted the block on the same coin set with `fJustCheck` true, and gave the result.

The theorem is a characterization: it restates the definition as a predicate.
With it, a theorem about one of the five checks applies to a block that `validateBlock` accepts.
`validateBlock_inputs_checked` is an example.

The theorem does not relate the context to a chain.
The caller supplies the view, and the theorem does not show that `hashPrevBlock` is the hash of the first entry of the view.
`validateBlock` is not `AcceptBlock`: it has no block index, writes nothing and chooses no chain.

**How to prove a property of `validateBlock`.**
Use `validateBlock_ok_iff`, and do not unfold `validateBlock`.
A proof that unfolds the whole definition and then splits its first test fails in the kernel with `deep recursion detected`, after minutes.
That test compares the hash of the header with the concrete hash of the mainnet genesis block.

The hexadecimal string of the hash is not the cost: `decide` evaluates `genesisHash? .mainnet` in about one second.
With a variable in the place of the concrete hash, each step takes under a second.
`validateBlockAt` has that variable, and `validateBlockAt_ok_iff` is proved on it.

By `#print axioms`, `validateBlock_ok_iff` depends on `propext`, `Classical.choice` and `Quot.sound`.

## `validateChain`: a chain of blocks

`validateChain` (in `DogeLib.Block.ValidateChain`) runs `validateBlock` on a list of blocks in order.
`validateBlock` takes the chain view, the height and the version-bits states as supplied values.
`validateChain` derives them from the block index of [design record 0008](../design/0008-header-sequence-validation.md), which the header of each accepted block extends.

A state has the index, the coin set after the last block, the hash of that block, the *tip*, and the supplied version-bits states.
No step changes the supplied states, and `ChainState.empty` has none.
One step, `validateChainStep`, has four parts:

1. The block is linked. Its `hashPrevBlock` is the tip. A state without a tip takes only a block with the hash of the mainnet genesis block.
2. `acceptBlockHeader` accepts the header on the index.
3. `chainContext` derives the context of `validateBlock` from the index before the step and the supplied version-bits states.
4. `validateBlock` accepts the block with that context, on the coin set of the state.

`chainContext` takes the view and the last checkpoint as `acceptBlockHeader` does (`ancestorView`, `lastCheckpointInIndex`).
The median time past is that of the view, and the BIP34 ancestor is `ancestorHashAt` at height 1,034,383.
The CSV and SegWit states are [`versionBitsStateBounded`](#the-bounded-version-bits-walk): Core's `GetStateFor` on the index, with the supplied states of the chain state.
On an index that reaches height 0, with no supplied state, they are the states of the full walk `versionBitsStateInIndex` (`versionBitsStateBounded_eq_full`).

### The theorems

- `validateChainStep_ok_iff`: a step accepts with a new state exactly when the four parts passed. The new state has the index of part 2, the coin set of part 4, and the hash of the block as its tip.
- `validateChain_ok_steps`: each block of an accepted chain has an accepted step, on the state after the blocks before it.
- `validateChainStep_inputs_checked`: take an accepted step of a block whose hash is not the genesis hash. The index has an entry under `hashPrevBlock`, which is the tip. The height of the context is the height of that entry plus one. The four conclusions of [`connect_inputs_checked`](#connect_inputs_checked-what-an-accepted-block-checked-for-each-input) hold at that height, on the coin set of the state.
- `validateChain_genesis_inactive`: suppose that `validateChain` accepts a chain from the empty state, and that its first block has version 1. Then `chainContext` has a value on the final index for every header, with `csvActive` and `segwitActive` false. `validateChain_ok_inactive` states the same for the context of each block of the chain.

So for a chain from the empty state, the height and the version-bits states of each block are derived, not supplied.
The proof of the last two follows `csv_never_lockedIn`, with its lemmas.
It does not cite that theorem, which takes full headers that all passed `checkBlockHeader`.
The index keeps pure headers, and no step runs `checkBlockHeader` on a block with the genesis hash.

The version of the first block is a hypothesis for that reason. The step tests its hash alone, and a hash does not give the fields of its header without an assumption about SHA-256.
The header of the real genesis block has version 1.

### The bounded version-bits walk

`versionBitsStateBounded` is Core's `GetStateFor` on the index (D102, lines 24 to 106), for mainnet.
`versionBitsStateAt` is its recursion for a general period and threshold.
At a period boundary it reads four values in Core's order.
They are a supplied state, the median time past, the state of the boundary one period before, and the signal count of the period.
It reads the count only from `STARTED` before the timeout, as Core does.
The result is `none` when the index lacks an entry that the walk reads.

The supplied states take the place of Core's `ThresholdConditionCache`.
They are an input, as the chain work of an anchor is.
No definition tests a supplied state, and the walk never writes one.
A supplied state is *correct* for an index (`CacheCorrect`) when it is `versionBitsStateInIndex` of its entry in that index.

- `versionBitsStateBounded_eq_full`: take a well-formed index and an entry whose chain reaches height 0. The bounded walk with no supplied state is `versionBitsStateInIndex`, the full walk. `versionBitsStateBounded_eq_full_of_cache` states the same for each correct cache.
- `versionBitsStateBounded_extends`: let each entry of an index be an entry of a second, well-formed index, in which the chain of the predecessor reaches height 0. Let each supplied state be correct for the second index. If the bounded walk on the first index gives a state, that state is `versionBitsStateInIndex` on the second index.
- `versionBitsStateBounded_not_active`: on a well-formed quiet index, the bounded walk with no supplied state has a value, and the value is not `ACTIVE`.
- `versionBitsStateBounded_isSome_of_cached`: take a well-formed index and an entry. Let `ancestorHashAt` find its ancestor at the height of a period boundary, and let a state be supplied under the hash of that ancestor. Then the bounded walk has a value. The index can end at an anchor at that boundary or below it.

The first two hold for every deployment, with no condition on the versions or the times of the entries.
The first index of the extension theorem can end at an anchor and need not be well formed.
The extension theorem says nothing when the walk gives `none`, and nothing about a supplied state that is not correct.
`versionBitsStateBounded_isSome_of_cached` says that the walk has a value, and not which one.
It relates the bounded walk to the full walk of DogeLib, and no theorem relates either walk to Core's code.

`chainContext` takes the bounded walk, with the supplied states of the chain state.
The walk keeps no result.
From a boundary at or after the start time, each call visits every boundary back to the base.
Each lookup in the index reads a list.

By `#print axioms` with Lean `v4.36.0`, `versionBitsStateBounded_eq_full`, `versionBitsStateBounded_eq_full_of_cache`, `versionBitsStateBounded_extends`, `versionBitsStateBounded_not_active` and `versionBitsStateBounded_isSome_of_cached` depend on `propext`, `Classical.choice` and `Quot.sound`.

### Properties of the model

- **The version-bits walk above an anchor.** `versionBitsStateBounded` walks back as Core's `GetStateFor` does (D102, lines 36 to 51). It stops at a boundary with a supplied state, at a boundary whose median time is below the start time, or below the first period. Where the walk reads an entry that the index lacks, `chainContext` returns the adapter error `versionBitsBelowAnchor`. A chain above an anchor then needs a supplied state at a boundary that the index has, with every entry above it (`versionBitsStateBounded_isSome_of_cached`). The coin set can start at the anchor. For the BIP34 ancestor, an index that lacks the entry gives `bip34AncestorBelowAnchor`.
- **The supplied states are trusted.** A supplied version-bits state is an input, as the chain work of an anchor is. No definition checks it, and a state that is not the chain's gives the context of that state. `versionBitsStateBounded_extends` states what a correct one gives: the state of the full walk on each complete index that contains the anchored one. This trust is of the kind that *A supplied state* below describes, and the specification assumes nothing about the entries below an anchor.
- **The walk keeps no result.** Core's `GetStateFor` writes each state that it computes into its cache. The walk reads the supplied states and writes none. So each block past the start time of a deployment walks back to the base again, and each lookup in the index reads a list. The measured time of `validateChainStep` to height 2,000 is lower than with the full walk, and those heights are all below the first boundary ([the comparison](../chain-adapter.md#a-recorded-run)). No run past the CSV start time was measured.
- **The header checks run more often than in Core.** `acceptBlockHeader` skips its checks for a hash that the index already has, so the step also runs `validateBlock`. Take a block with a new hash other than the genesis hash. With `fCheckPOW` true, `checkBlockHeader` runs three times: in `acceptBlockHeader`, at the start of `validateBlock`, and inside `checkBlock`. With `fCheckPOW` false it runs once, in `acceptBlockHeader`. `contextualCheckBlockHeader` runs twice, on the same view: in `acceptBlockHeader` and in `validateBlock`. Each run gives the same result. Core runs `CheckBlockHeader` twice for a new header, in `AcceptBlockHeader` and through `CheckBlock` (D33, lines 3224, 3329 and 2946 to 2949). It runs `ContextualCheckBlockHeader` once (line 3238).
- **`fCheckPOW` does not reach the header side.** `AcceptBlockHeader` has no such flag. A block with a new hash other than the genesis hash needs a valid proof of work for both values of the flag.
- **`scriptsValid` is not modelled.** Core raises the entry of a connected block to `BLOCK_VALID_SCRIPTS` (D114, line 2026). The step leaves the flag false, so step 6 of `acceptBlockHeader` walks the failed list for each next header. On an index with an empty failed list the result is the same.
- **A failed step returns its error alone.** Core marks the entry of a block that fails `CheckBlock` or `ContextualCheckBlock` (D33, lines 3329 to 3334), and step 6 of `AcceptBlockHeader` marks entries. `validateChain` returns the position and the error of the first failing block, and no state.
- **No chain is chosen.** The definitions have no fork choice, no reorganization and no undo data. In Core, `ConnectBlock` runs when a block joins the active chain, and not in `AcceptBlock`.

### What the theorems do not say

- **A supplied state.** No theorem shows that a start state with an index, a coin set, a tip and supplied version-bits states is a state of any chain. `validateChain_genesis_inactive` is about `ChainState.empty` alone, which has no supplied version-bits state.
- **The oracle.** `block.validate` derives its contexts in `DogeLib.Block.Exports.Validate`, with a shortcut for the version-bits state, and no request runs `validateChain`. [`adapterRun_eq_validateChain`](#the-adapter-of-blockvalidate-and-validatechain) relates that adapter to `validateChain` for a run from the genesis block. [`adapterRun_states_eq_bounded`](#the-version-bits-states-of-the-adapter) relates the version-bits states of the two on such a run. [`adapterRun_validateChain_of_anchor`](#from-a-supplied-start) relates the two for a run from a supplied start, under conditions on that start. The test program `chain-adapter-compare` runs both on the same blocks and on made chain views, and gives finite evidence ([the comparison](../chain-adapter.md)).
- **Core.** The evidence for these definitions is their composition of compared parts and the four known answers of `lake test`. No comparison runs Core on a chain against them.
- **Proofs.** A proof uses `validateChainStep_ok_iff` or the parametrized `validateChainStepWith`. A proof that makes the kernel evaluate the genesis test of a step on a concrete state fails after minutes, as for [`validateBlock`](#validateblock_ok_iff-an-accepted-block-passed-the-five-steps).

By `#print axioms` with Lean `v4.36.0`, `chainContext_inactive`, `validateChainStep_ok_iff`, `validateChain_ok_steps`, `validateChainStep_inputs_checked`, `validateChain_genesis_inactive` and `validateChain_ok_inactive` depend on `propext`, `Classical.choice` and `Quot.sound`.

## The adapter of `block.validate` and `validateChain`

The oracle answers `block.validate` with an adapter, `validateStep` of `DogeLib.Block.Exports.Validate`.
The adapter keeps a chain view, a coin set, a tip and the hash of the BIP34 ancestor.
It derives the context of each block from them.
`validateChain` derives the context from a block index.
The theorems of `DogeLib.Block.Exports.Proofs.ChainAdapter` relate the two.
They are in the library `ExportProofs`, which `DogeLib.Proofs` does not import.

`adapterRun` is the function that the theorems describe.
It runs `validateStep` on each byte string of a list in order, and stops after a step that sets `outOfDomain`.
It returns the last run with the blocks that it accepted.
A step accepted its block when the view of its run has one entry more.
`emptyRun` is the first run of a request with an empty `chain`, no coins and no `version_bits_heights` (`validateStart_emptyRun`).
With `version_bits_heights` the first run differs from `emptyRun` in the field `versionBitsStates` alone, and the theorems are stated for `emptyRun`.

- `adapterRun_eq_validateChain`: take a run of `adapterRun` from `emptyRun` with `check_pow` true. Suppose that no two accepted blocks have the same header hash, and that each accepted block with the genesis hash has version 1. Then `validateChain` accepts the blocks that the adapter accepted, from `ChainState.empty`, with a state that `AdapterRel` relates to the last run. The tips are equal and the coin sets are equal.
- `adapterRun_first_rejection`: take such a run that accepted every block, and one more step that does not accept its block. Then `validateChain` accepts the blocks of the run, and returns an error at the position of the next block.
- `validateStep_accepted` and `validateStep_not_accepted` state the same for one step on a related state and run.
- `blockValidateWith_run_eq_adapterRun`: the loop of `blockValidateWith` over `blocks_hex` returns `validateResult` of the last run of `adapterRun`, when each entry is hexadecimal bytes.
- `validateStep_fileHeight`: a step with the height of a `blocks_file` record that returns a run returns the same run without the height.
- `validateStart_emptyRun`: on a request with an empty `chain`, no coins and no `version_bits_heights`, a first run of `validateStart` is `emptyRun`.

`validateChain` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the adjusted time of the request, and checkpoints disabled.
`AdapterRel` also says that the view of the run is the whole chain of the tip's entry in the index.
The index has no failed entry.

### Why the hypotheses are there

- **`check_pow` true.** `acceptBlockHeader` checks the proof of work for both values of `fCheckPOW`. With `check_pow` false the adapter can accept a block that `validateChain` rejects.
- **Distinct header hashes of the accepted blocks.** For a known hash, `acceptBlockHeader` keeps the old entry, and the adapter adds a view entry. The hypothesis is about the accepted blocks alone. A rejected block leaves the tip unchanged, so a request can hold a block with a changed transaction and then the real block with the same header, and the theorem covers it. Among the accepted blocks, each block after the first names the block before it. Two of them with one hash and equal headers would lead down to a later block with the genesis hash, for which the adapter gives no run. So the hypothesis excludes only two different headers with one hash.
- **Version 1 for an accepted block with the genesis hash.** As in `validateChain_genesis_inactive`, the step tests the hash alone.
- **The empty run.** A supplied `chain` has no index behind it. [From a supplied start](#from-a-supplied-start) states the relation for a start with an index that the caller supplies.

### What the theorems do not say

- **A request that the adapter does not answer.** When a step returns an error, the adapter gives no run, and the theorems say nothing. Examples are `short_boundary_window`, `outside_model`, `file_height`, `not_linked` and a block that does not decode.
- **A supplied start.** The recorded runs of `block.validate` from the genesis block are in the domain of these theorems: heights 0 to 10,000 and the replay to height 145,000. The ranges from a snapshot, the conformance corpus and the negative corpus supply a `chain` and coins. The theorems of [the next section](#from-a-supplied-start) are about such a start, and its table says which of these requests they cover.
- **The version-bits states where `runStates` returns an error.** `adapterRun_states_eq_bounded` covers the states that the adapter derives and reports ([below](#the-version-bits-states-of-the-adapter)). It says nothing where `runStates` returns an error.
- **The error.** At a block that the adapter rejects, `validateChain` returns an error, which need not be the adapter's: `acceptBlockHeader` can fail first.
- **The file loop and the response.** `validateFileRun` is `IO` code. A known answer of `lake test` runs it, the loop over `blocks_hex` and `adapterRun` on one accepted and one rejected block, and requires one response. No theorem is about the records or the digests of the response.
- **Core.** The theorems relate two Lean definitions. They add no evidence that either agrees with Core.

The step of the adapter has the stages `stepLink`, `runStates`, `stepContext`, `stepBlock` and `stepRecord`.
`validateStepWith` has the genesis hash of the link test as a parameter.
`validateStep` is `validateStepWith` at the hash of mainnet.
The stages run the tests of the step in one fixed order, and the hook of a request runs before `validateBlock`.
The oracle tests and the Core comparison of CI run the adapter in this form.

By `#print axioms` with Lean `v4.36.0`, `adapterRun_eq_validateChain`, `adapterRun_first_rejection`, `validateStep_accepted`, `validateStep_not_accepted`, `blockValidateWith_run_eq_adapterRun`, `validateStep_fileHeight` and `validateStart_emptyRun` depend on `propext`, `Classical.choice` and `Quot.sound`.

### From a supplied start

`DogeLib.Block.Exports.Proofs.ChainAdapterAnchor` states the relation for a run that starts from a supplied `chain`, coins and `bip34_ancestor_hex`.
On the side of `validateChain`, the start is a `ChainState` above an anchor: an index, a coin set, a tip and supplied version-bits states.
`AnchorRel st run t e` relates such a state to a run. `t` is the tip of the state, and `e` is the entry of `t` in the index.

- `anchorRel_start`: the relation holds for a state and a run that meet the conditions below.
- `adapterRun_validateChain_of_anchor`: take a related state and run, with `check_pow` true, and a run of `adapterRun` from that run. Suppose that the run has a tip, or that the block of the first byte string names `t` as its predecessor. Suppose that no two accepted blocks have the same header hash, and that the index has none of their hashes. Then `validateChain` accepts the blocks that the adapter accepted, from the state, with a state that `AnchorRel` relates to the last run. The coin sets are equal, and after a first accepted block the tips are equal.
- `adapterRun_first_rejection_anchor`: take such a run that accepted every block, and one more step that does not accept its block. Then `validateChain` accepts the blocks of the run, and returns an error at the position of the next block. With no block before it, the statement has no hypothesis on a block.
- `validateStep_accepted_anchor` and `validateStep_not_accepted_anchor` state one step.
- `AdapterRel.toAnchorRel`: a state and a run that `AdapterRel` relates, with a tip, meet `AnchorRel`. So the relation also holds on a chain from the genesis block, after its first block.
- `anchorIndex_ok` and `anchorRel_of_headers`: the index of an anchor above height 0 and of headers above it meets the conditions on the index. The headers must link in order, with hashes that all differ and versions that do not signal.
- `validateStart_ok_fields`: a first run of `validateStart` has no tip. Its view is the entries of `chain`, and its coin set is that of `coins`. Its BIP34 ancestor is a hash exactly when the predecessor is at height 1,034,383 or above.

`validateChain` runs with `coreVerifier`, `fCheckPOW` true, the Merkle flag and the adjusted time of the request, and checkpoints disabled.

#### The conditions on the start

`anchorRel_start` takes these hypotheses on the state `st` and the run `run`:

1. `st` has the tip `t`, and the index has the entry `e` under `t`.
2. The index is well formed (`WellFormed`), its failed list is empty, and no entry has a failure flag.
3. No entry of the index has a version that signals CSV or SegWit (`QuietVersions`).
4. The view of the run is a prefix of `ancestorChain` of `e`. It is the whole chain, or it has at least `contextualViewDepth` entries: 241 below candidate height 145,000, and 11 from that height.
5. The coin sets are equal.
6. The BIP34 ancestor of the run is `ancestorHashAt` of `e` at height 1,034,383. For `e` at that height or above it is a hash, so the index holds every entry down to that height.
7. The run has no tip, or its tip is `t`.
8. Each supplied version-bits state is `DEFINED`, `STARTED` or `FAILED` (`CacheNotLockedIn`).
9. `versionBitsStateBounded` has a value for the block after `e`, for CSV and for SegWit.

A caller can compute each condition on its index, its supplied states and the run.
`checkWellFormed` is the executable form of condition 2. On a large index it is slow, because each lookup reads a list, and `anchorIndex_ok` gives conditions 1 to 3 from tests on the headers.
Headers that pass `checkBlockHeader .mainnet` meet condition 3 (`versionBitsCondition_false_of_checkBlockHeader`).

`versionBitsStateBounded_isSome_of_cached` gives condition 9 from one supplied state at a period boundary of the index.
Below height 10,079 condition 9 holds with no supplied state. It also holds without one when the index reaches the base of the walk.
The index can hold entries below the view. Conditions 6 and 9 can need them.

The conditions are hypotheses, not trust assumptions: the theorems hold for every start that meets them.
The trust is where it was. No definition tests that a supplied index, coin set or version-bits state is a state of a chain ([above](#what-the-theorems-do-not-say)).
The theorems add no evidence that a start state is a state of Core.

#### The supplied version-bits states

`validateBlock` reads only whether a state is `ACTIVE`.
So the theorems compare no state of the adapter with a state of the index. They need an inactive state on both sides.
Conditions 3 and 8 give that on the index side (`versionBitsStateAt_notLockedIn`): with no signal and no supplied `LOCKED_IN` or `ACTIVE`, the walk gives neither.
Condition 8 accepts each of `DEFINED`, `STARTED` and `FAILED`, also a state that is false for the chain.

On a request with a short history at or after the CSV timeout, the adapter assumes `FAILED` ([below](#the-assumed-state-of-a-short-history), PR 301).
The conformance ranges F and H and the negative groups F-3464751 and H-5049002 are such requests.
The index side has a value there only with a supplied state.
The theorems hold for each supplied state that condition 8 accepts: each gives the same verdicts on both sides.
That an inactive state is the state of Core there rests on the conditional assumption of PR 301.
The theorems neither discharge nor test that assumption.
No theorem relates the reported states to `versionBitsStateBounded` from a supplied start ([issue 303](https://github.com/dghelm/DogeLib/issues/303)).

#### Which requests the theorems cover

`blockValidateWith_run_eq_adapterRun` relates a request with `blocks_hex` to `adapterRun`.
The loop over `blocks_file` is `IO` code, which a known answer of `lake test` runs against `adapterRun`.
The table uses the request families of [docs/conformance.md](../conformance.md).

| Request | BIP34 ancestor (condition 6) | Covered |
| --- | --- | --- |
| Negative corpus, a case with `check_pow` true and a predecessor at height 1,034,383 or below, whose `replace` does not change `chain`. Such a case is a control, a block mutation, or a state mutation of `coins` or of `adjusted_time`. Examples are in the groups A-145002, B-371337, C-599001 and D-1034384 | `none`, or the hash of the tip itself | Yes, with an index of the real headers of the entries of `chain`. The request holds no header and no hash, so the headers come from outside the request |
| A case whose `replace` changes `chain` | | No. The first block names the real predecessor, and a changed entry is not the entry of a header that links to it, unless two headers have one hash. So no index meets condition 4 |
| A case as in the first row with a predecessor above 1,034,383, as in the groups F-3464751 and H-5049002 | An index down to height 1,034,383 | Only with that index, which no request holds |
| Conformance ranges `short`, A, B, C and D | `none` at the start. In D the run adds the entry at 1,034,383 | `adapterRun` on the same start and blocks. The requests use `blocks_file`, and no theorem covers that loop |
| Conformance ranges E1, E2, F and H | An index down to height 1,034,383 | Only with that index, and then `adapterRun` alone |
| A case with `check_pow` false | | No |
| A request with `coins_file`, such as the snapshot range S | | No. The restricted run is `IO` code ([oracle](../oracle.md#coin-set-snapshots)) |

For a tip far above height 1,034,383, a caller cannot build the index of condition 6 from the request.
`chainContext` needs the entry at that height, and returns `bip34AncestorBelowAnchor` without it.
[Issue 302](https://github.com/dghelm/DogeLib/issues/302) tracks a supplied ancestor in `ChainState`, and [issue 292](https://github.com/dghelm/DogeLib/issues/292) stays open for the requests of the table that are not covered.
The mode `anchor` of `chain-adapter-compare` runs `validateChainStep` and the adapter from a supplied start, on the control block of four groups.
The `chain` of each request is cut to the committed headers, and the program computes the conditions on that start ([the comparison](../chain-adapter.md#a-supplied-start)).

#### What these theorems do not say

- **The first block.** A run with a supplied `chain` starts with no tip, and takes `hashPrevBlock` of its first block as its tip. The view holds no hash, so the adapter does not test that the first block extends the supplied chain. It can accept a first block that names another predecessor, and `validateChain` returns `notLinked` for that block. The hypothesis on the first block excludes such a run, and a request does not meet it by construction ([issue 304](https://github.com/dghelm/DogeLib/issues/304)).
- **The reported states.** Nothing about `version_bits_states` of a request with a supplied `chain`.
- **A request that the adapter does not answer**, and a request with `check_pow` false, as [above](#what-the-theorems-do-not-say-1).
- **The error.** At a block that the adapter rejects, the error of `validateChain` need not be the adapter's.
- **Core.** The theorems relate two Lean definitions, and add no evidence that either agrees with Core.

By `#print axioms` with Lean `v4.36.0`, `adapterRun_validateChain_of_anchor`, `adapterRun_first_rejection_anchor`, `validateStep_accepted_anchor`, `validateStep_not_accepted_anchor`, `anchorRel_start`, `AdapterRel.toAnchorRel`, `anchorIndex_ok`, `anchorRel_of_headers`, `validateStart_ok_fields` and `versionBitsStateAt_notLockedIn` depend on `propext`, `Classical.choice` and `Quot.sound`.

### The version-bits states of the adapter

`runStates` derives the CSV and SegWit states for the next block of a run, and the adapter reports them in `version_bits_states`.
`chainContext` derives them with `versionBitsStateBounded`.
The theorems of `DogeLib.Block.Exports.Proofs.ChainAdapterStates` relate the two.

- `adapterRun_states_eq_bounded`: take a run of `adapterRun` from `emptyRun`, under the hypotheses of `adapterRun_eq_validateChain`. Let `st` be the state of `validateChain` on the accepted blocks, with the entry `e` of its tip. If `runStates` returns two states on the last run, they are `versionBitsStateBounded` of CSV and of SegWit for `e`, with no supplied state.
- `runStates_eq_bounded` states the same for one call, on a state and a run that `AdapterRel` and `AdapterStatesRel` relate.
- `adapterRun_statesRel_of_rel`: both relations hold after a run. So the first theorem covers each call of `runStates` of a later step, and each reported state.

`AdapterStatesRel` says that no version of the run signals CSV, and that a cached state is the state of the full walk at its boundary.
The theorems cover each way of `runStates` to a state. The ways are below the first boundary, below the CSV start, the walk of the CSV window and a cached state. The walk ends at a base or at the null boundary.

They say nothing where `runStates` returns an error.
On a run of the theorems the view reaches height 0. So the walk of the CSV window reaches its base or the null boundary, and the assumed state is never taken.
They say nothing about a supplied `chain` or about `check_pow` false. [From a supplied start](#from-a-supplied-start) is about the accepted blocks and the coin set, and not about these states.
With a supplied `chain` that does not reach the base, at or after the CSV timeout, the adapter assumes `FAILED` ([the CSV window](#the-assumed-state-of-a-short-history)).
On the runs of the theorems no block signals, so the proofs compare no signal count: both sides have the count 0.

By `#print axioms` with Lean `v4.36.0`, `adapterRun_states_eq_bounded`, `runStates_eq_bounded` and `adapterRun_statesRel_of_rel` depend on `propext`, `Classical.choice` and `Quot.sound`.

### The assumed state of a short history

`block.validate` walks the CSV window as Core's `GetStateFor` does.
The walk ends at a boundary below the CSV start, or at the null boundary below the first period.
A supplied `chain` can end above that base.
Inside the window such a request is a request error.
At or after the CSV timeout the oracle and the harness both assume the state `FAILED` at the aligned boundary, without the walk.

The assumption is that no boundary of the history of the chain is `LOCKED_IN` or `ACTIVE`.
`csv_never_lockedIn` proves it for a mainnet header chain from the genesis block whose headers pass `checkBlockHeader .mainnet` (design record 0010, decision 3).
No theorem shows that a supplied `chain` is such a chain: a user trusts that the supplied history is mainnet's.
On another chain the assumed state can differ from Core's walk on the whole chain.
`scripts/test_core_pass.py` shows such a chain: a lock-in, then the timeout, with the chain cut above its base.
The comparison with the harness then shows only that both programs make the same assumption.

The assumption is never taken for a missing median at the aligned boundary: that stays an error.
A missing version is an error when the walk reaches its base.
A short history past the timeout reads no version, so an entry without one there gets the assumed state.
`block.contextual_check_body` keeps the shortcut of design record 0010, section 4, with the same assumption at or after the timeout.

## `validateBlock_branch_input`: a Merkle branch to a validated block

`Block.Proofs.ValidatedBranch` is stage 8 of [design record 0015](../design/0015-light-client-proofs.md) (section 9).
It joins two results: the soundness of a Merkle branch, and the facts of the inputs of an accepted block.
It is for a party that validates blocks and also holds a branch for one transaction.

`InputsChecked verify ctx s b index tx` names the four facts of `validateBlock_inputs_checked` for the transaction `tx` at the position `index` of the block `b`.
`inputsChecked_iff` unfolds it:

1. The value of the outputs of `tx` is at most the value of the coins that its inputs spend.
2. Each input has a coin under its `prevout` in `coinsBefore s ctx.height b.transactions index`, the coin set before that position.
3. A coinbase coin has its maturity at the height of the context.
4. `verifyLegacySpend` accepted the input on the `scriptPubKey` of the coin, with `connectScriptFlags` of that height and the verifier `verify`.

`validateBlock_branch_input` has these hypotheses:

- `validateBlock` accepted the block `b` on the coin set `s`, with `fCheckMerkleRoot` true.
- The hash of `b` is not the mainnet genesis hash.
- The fold of the ID of `t` along a branch with an index is `hashMerkleRoot` of the header of `b`.

It concludes one of four statements:

1. The branch has the depth of the transaction list, and `t` is the transaction of `b` at `realPosition`.
   If `t` is not a coinbase, `InputsChecked` holds for `t` at that position.
2. `BranchCollision` holds.
3. The branch is shorter than the depth, and `EncodesInnerNode` holds.
4. The branch is longer than the depth, and `LeafEncodesBranchStep` holds.

The proof is a composition.
`validateBlock_ok_iff` gives an accepted `checkBlock` with the Merkle check.
`checkBlock_branch_sound` gives the four statements ([soundness of a Merkle branch](headers.md#soundness-of-a-merkle-branch)).
In the first, `validateBlock_inputs_checked` at that position gives the facts.

The position is part of statement 1, because the coin set of `InputsChecked` is the set before that position.
It is `realPosition`, which can differ from the index.
With `fCheckMerkleRoot` false, `checkBlock` does not compare the root, and the theorem has no such form.

The companions change one part each:

- `validateBlock_branch_input_of_length_ne_64`: for a transaction whose base serialization is not 64 bytes, statement 3 is not a case.
- `validateBlock_branch_input_exact`: let the index be below `2 ^ branch.length`, and let `branchCopyStep` be false.
  Then the position of statement 1 is the index itself.
- `validateChainStep_branch_input`: the same four statements for a block that `validateChainStep` accepted on a state.
  The context is the context of `chainContext` on the index of the state, at the height of the entry of the tip plus one.
  The coin set is the coin set of the state.
- `validateChain_branch_input`: the same for the block at position `i` of a list that `validateChain` accepted.
  The state is the state after the first `i` blocks.

The two chain theorems have the base form only, without the two variants.

The theorems do not give these facts:

- **A chain.** They are about a block that one party validated, on a coin set and a context that the party supplied.
  No theorem says that the coin set is the coin set of a chain.
  For `validateBlock`, no theorem says that the view is the chain of the block.
  For `validateChain`, the first state is supplied. Only a chain from `ChainState.empty` has every entry from a step of the chain.
- **Anything for a light client by itself.** The client did not run `validateBlock`, and a branch is no evidence that another party did.
- **Fewer alternatives.** No alternative of `branch_sound` goes away. `BranchCollision` stays as a named collision, and `LeafEncodesBranchStep` stays in every form.
- **A later state.** The facts of the inputs are at the height of the context, with the flags of that height and the verifier of the call.
  They say nothing about a later spend of an output of the transaction.
- **Core's acceptance.** `validateBlock` is not `AcceptBlock`, as [the five steps](#validateblock_ok_iff-an-accepted-block-passed-the-five-steps) state.

The theorems add no executable definition and no fixture.
By `#print axioms` with Lean `v4.36.0`, `inputsChecked_iff`, `validateBlock_inputsChecked`, `validateBlock_branch_input`, `validateBlock_branch_input_of_length_ne_64`, `validateBlock_branch_input_exact`, `validateChainStep_branch_input` and `validateChain_branch_input` depend on `propext`, `Classical.choice` and `Quot.sound`.

## `validateBlock_restrict`: a block on the coins that it names

`validateBlock_restrict` (in `DogeLib.Block.Proofs.Restrict`) is the theorem target of design record 0011, section 3.3 and decision 2.
A block *names* a transaction ID when the ID is the ID of one of its transactions, or the ID in the outpoint of one of its inputs.
`validateBlock` reads and changes the coin set only at the IDs that the block names.

A coin set stores the entry of an ID under `txidKey` of the ID, and `txidKey_inj` shows that different IDs have different keys.
The theorem is about keys.
Let `keep` be a predicate on keys that holds for the key of every ID that the block names (`NamesWithin`).
`s.restrict keep` has the entries of the set `s` whose key satisfies `keep`.
Then `validateBlock` returns the same error on `s` and on `s.restrict keep`, or it accepts the block on both.
When it accepts, four statements hold:

1. The two results have the same coin changes.
2. The two new sets have equal entries at every key that satisfies `keep`.
3. The new set of the restriction has no entry at any other key.
4. The new set of `s` has the entries of `s` at every other key.

So the restricted run and the old set together determine the new set of `s`.

The theorem holds for every verifier, both flags, every context and every coin set.
The design record expected a hypothesis that each entry is under the key of its own ID.
The theorem needs no such hypothesis: the restriction selects an entry by its key, and `validateBlock` reads no `TxCoins.txid` field of an entry.
An equal error includes the results outside the model, such as `outOfDomain`.

`validateBlock_agree` is the general form of statements 1 and 2, for any two sets with equal entries at the keys of `keep`.
Its conclusion repeats its hypothesis on the sets, so it applies again to the next block when `keep` also holds the keys of that block.
`validateBlock_frame` is statement 4 for any accepted block and any key that the block does not name.

The theorems do not cover these parts of a `block.validate` request with `coins_file` ([oracle](../oracle.md#coin-set-snapshots)):

- **A list of blocks.** No theorem here is about a range. The oracle keeps the coins of the IDs that all blocks of the request name. Before each block, it checks that the kept IDs hold the names of that block. An induction over `validateBlock_agree` and `validateBlock_frame` would state the claim for the range, and it is not written.
- **The adapter.** `validateStep` also carries the chain view, and no theorem relates its two runs.
- **The files.** The reads of the snapshot, the choice of the kept coins and the merge that gives the last digest are `IO` code ([B4](../../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)). The comparison of the two forms of the request is their evidence.
- **Core.** The theorems are about the Lean definitions. The harness loads the whole snapshot.

The proofs use `validateBlockAt`, which is `validateBlock` with the hash of the genesis block as a parameter.
`validateBlock_eq_at` shows that `validateBlock` is that function at the hash of mainnet, by reflexivity.
The definition exists because a proof that unfolds the whole of `validateBlock` with the concrete hash fails in the kernel after minutes ([above](#validateblock_ok_iff-an-accepted-block-passed-the-five-steps)).

By `#print axioms`, `validateBlock_restrict`, `validateBlock_agree` and `validateBlock_frame` depend on `propext`, `Classical.choice` and `Quot.sound`.
