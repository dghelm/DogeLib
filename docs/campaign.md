# Bug-finding campaign and replay

This document describes the differential campaign driver, the signed-spend generator, the planted proposal search, the reducer, L1 and L3 production replay and campaign regression fixtures.
It also describes the rejection search of design record 0013 and the triage of a block failure.
See [docs/oracle.md](oracle.md) for the `dogelib-oracle/1` wire format and [docs/core-harness.md](core-harness.md) for the Core harness build.
See [design record 0009](design/0009-bug-finding-campaign.md) for the campaign design, [design record 0013](design/0013-rejection-paths.md) for the rejection search and [COVERAGE.md](../COVERAGE.md#campaign-infrastructure) for the campaign status summary.

## Campaign runs and replay

`scripts/campaign.py --campaign generated` checks Q1 to Q7 from [design record 0009](design/0009-bug-finding-campaign.md#11-properties).
It reuses `compare` from `scripts/compare_core.py` without changing the CI comparison stream.
The default campaign checks Q6 alone.
It shuffles existing requests with the selected seed and sends fixed-size batches.
The generated campaign adds signed plans and independent property checks.

Build the oracle and the [Core harness](core-harness.md#the-core-harness), then run these commands:

```bash
python3 -I scripts/campaign.py run --seed 20261108 --cases 10000 --seconds 600 --output build/campaign/check .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
python3 -I scripts/campaign.py replay build/campaign/check/<run>/failures/<digest>.json .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
python3 -I scripts/test_campaign.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
python3 -I scripts/campaign.py run --campaign generated --signer build/core-harness/core-signer --seed 20261108 --cases 3000 --seconds 600 --batch-size 64 --output build/campaign/generated .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

`--inputs` selects `signed-spends`, `cltv`, `csv` or `signed-digests`.
The default selects the first three groups.
The digest group uses the existing recovery transactions, redeem scripts and hash types.
The timelock groups retain their original construction seed `20261107`.
The campaign seed selects the order, and `--cases` limits the prefix without repeating inputs.

`--campaign generated` selects the signed recovery-family generator and requires `--signer`.
Other names select existing requests and record the supplied name.

The generated stream starts with the 25 recovery fixtures and the targeted CLTV stream, including its boundary cases.
It then enumerates shuffled boundaries and draws plans with `random.Random(seed)`.
Plans cover both branches, signer pairs, mixed hash types, input positions, counts, selectors, supported flags and signature encodings.
The preserve mode mutates a plan before signing it.
The commitment mode signs first, then changes the spend while keeping its signatures.

The explicit `FIELDS` table in `scripts/campaign_generator.py` follows pinned `interpreter.cpp`, lines 1054 to 1143 and 1225 to 1246 (D3).
It records the committed and open fields of [section 6.3](design/0009-bug-finding-campaign.md#63-committed-and-open-fields).
SINGLE output-count changes stay above the input index, except in separate fixed-digest cases.

Before constructing a spend, the driver checks every signing digest against both programs through `sighash.legacy`.
Q1 to Q5 and Q7 derive expectations from the plan and field table, without using a program's verdict.
Q6 still checks agreement on every request, including the before and after digests.
Q4 checks Lean preimages as well as both digests and rejection.
Its security assumptions remain those of [section 11](design/0009-bug-finding-campaign.md#11-properties).
These finite checks add no theorem.

`core-signer --sign` reads JSONL requests with `id`, `tx_hex`, `input_index`, `script_code_hex`, `hash_type` and `key_ids`.
It accepts base transactions of at most 100,000 bytes, with 1 to 4 inputs, 0 to 5 outputs and an existing input index.
Script code has at most 10,000 bytes, and the hash type is a byte.
The 1 to 3 key identifiers select public test scalars 1 to 4.
A response echoes `id` and supplies `ok` with `digest_hex`, `signatures_hex`, `CORE_SIGNER_BLOB` and `request_source_blob`.
The digest uses wire byte order, and each DER signature includes its hash-type byte.

A refusal supplies `error` with `kind: "refusal"` and a `reason` string.
The request mode calls Core's `SignatureHash` and deterministic `CKey::Sign`, without returning a Script verdict.
The no-argument fixture generator and `--verification-vectors` retain their byte-for-byte regeneration checks.

`--batch-size` defaults to 2,000 cases and `--timeout` to 60 seconds per program invocation.
Each generated case sends one signing request per signature and several oracle requests.
`--seconds` limits scheduling and each invocation's remaining time.
Each version probe has a fixed 0.25-second timeout.
Probe time counts against the campaign budget.
An invocation stopped by the remaining budget marks the run incomplete without recording a program timeout.

The driver bisects a failed stream until it isolates individual requests, while time remains.
Bisection assumes that responses depend only on their requests.
If one half isolates a crash, the driver does not also save the parent batch.
A separate failure that requires requests from both halves can therefore escape attribution.

A failure that disappears in smaller batches retains its original batch for replay.
A budget that interrupts isolation also retains the failed batch and marks the run incomplete.
Exit status 1 means a disagreement, a process failure or an incomplete run.

Each run creates a fresh directory below `--output` and prints its path and counts.
Its `summary.json` records revisions, versions, seed, budgets, input selection and counts for all six outcome classes.
Generated summaries also record coverage counts for branches, hash types, errors, mutations, properties, modes and transaction boundaries.
The `q6_requests` count records assessed requests separately from cases and signing preflight requests.
The per-case `counts`, including passes, sum to `completed`.

`batch_counts` records stream failures that bisection did not attribute to individual requests.
The `failures` total includes both per-case disagreements and process failures, and these separate batch failures.

`unsupported` and harness `refusal` count apart from disagreements, and each gets a saved record.
`known` counts accepted fixed-digest cases and early recovery with CLTV disabled, after the property checks pass.
The duplicate-key behaviour is registered but unreachable in this template, whose keys are distinct.
Saved `unsupported` records name Q6 and its agreement expectation, as exclusions from comparison.
Every Q6 result retains that expectation rather than the generated plan's independent property.
A Q6 disagreement has failing side `undetermined`: agreement alone cannot establish which implementation violates an independent property.

Saved records use `dogelib-campaign-failure/1`, with the fields of [section 7.3](design/0009-bug-finding-campaign.md#73-the-saved-failure).
A file name hashes the canonical request text with SHA-256, or the request array for a batch-only failure.
Records contain exact requests, full responses, process status, standard error and the raw output of failed batches before bisection.
Per-request records retain the full raw stream in `stdout`, with its request order in `stdout_requests`.
Invalid UTF-8 bytes use JSON surrogate escapes and round-trip with Python's `surrogateescape` codec.

Existing cases have an empty `signer` array and a null `CORE_SIGNER_BLOB`.
Generated failures retain exact signing requests and responses, or process evidence, together with both signer source blobs.
The adjacent `core.stamp` records the harness build provenance, or null for a wrapper without a stamp.

Replay uses the configured `timeout` from the record and reports whether the class and failing side reproduce.
It exits with status 0 for reproduction, 1 otherwise, or 2 for an invalid invocation or saved record.
Oracle and harness failures replay stored requests without signing again.
Signer failures require `replay --signer build/core-harness/core-signer <failure> <oracle> <harness>`.
This path repeats the signing requests and checks refusals, malformed responses, process failures or digest discrepancies.

Keep saved candidates private under `build/campaign/`, as [SECURITY.md](../SECURITY.md) requires.
Console output contains counts, without candidate requests or responses.
A third program can answer the campaigns `existing`, `generated` and `rejection` beside the two references ([campaigns](core-harness.md#campaigns)).
Its summary holds the messages of its failures, so `--third-summary` must also be under `build/campaign/`.
The self-test checks six outcome classes, crash attribution within a batch, malformed output, response counts and response identifiers.

It also requires semantic mutants M1 to M6 to be detected and replayed within fixed budgets.
It writes their seed, first detected case, class and timing to `build/campaign/mutant-detection.json`.
Signer checks cover repeated-request determinism, refusal replay and malformed-response replay.
[Production replay](#production-replay) replays a saved candidate through Core's production path.

The `core` workflow runs the generated campaign at seed `20261108` with 3,000 cases, the command above.
A person reviewed the results of that seed, so a CI log shows no new candidate ([design record 0009, section 9.4](design/0009-bug-finding-campaign.md#94-a-real-finding)).
A run with a fresh seed stays on a contributor's machine.
Of the other campaign commands, CI runs the rejection search, its two self-tests ([the rejection search](#the-rejection-search)) and the self-test of the node replay.
The other commands do not run in CI.

### The planted proposal search

`--campaign proposal` searches for a violation of `RestrictsAcceptance` by the planted fault of [design record 0009, section 8.1](design/0009-bug-finding-campaign.md#81-the-planted-proposal-fault).
In this campaign, the harness argument is `proposal-replay`, a test executable under `tests/`.
It is not part of `Exports`, and `dogelib-oracle` gets no proposal operation.

```bash
lake build dogelib-oracle proposal-replay
python3 -I scripts/campaign.py run --campaign proposal --variant corrected --seed 0 --cases 374480 --output build/campaign/proposal .lake/build/bin/dogelib-oracle .lake/build/bin/proposal-replay
```

`proposal-replay ExampleFaultyLocktime (faulty|corrected) [--active]` reads `script.verify_legacy` requests in [`dogelib-oracle/1`](oracle.md).
It answers each request with the revised spend predicate of the named variant, through the oracle's own request decoding and response encoding.
Without `--active`, the revised step equals the baseline step.
It answers every other operation with an unknown-operation error, and `--version` prints the format with `"program": "proposal-replay"`.

The driver enumerates every script of one to five instructions from the alphabet of section 8.1, shortest first, with no seed.
Each of the 37,448 scripts runs with five lock times and two sequences, so the space has 374,480 cases.
The spending transaction has version 1, one input with a null outpoint and an empty `scriptSig`, no outputs and flags 0.
`--variant` selects the variant, and `--cases` limits the prefix of the enumeration.

A violation is a request that `proposal-replay` accepts and `dogelib-oracle` rejects.
Its saved failure names the property `RestrictsAcceptance`, the class `verdict` and the failing side `revised`.
The record keeps the replay's arguments in `program_arguments`, so `replay` runs the same variant.
Process failures, `unsupported` results and refusals keep the classes of section 7.2.

A failure of `proposal-replay` names the side `revised`.
A response that is not an `ok` object with the result `accepted`, `rejected` or `unsupported` checks nothing.
On either side, it is a `crash` with the code `RESULT`, so a search cannot pass without verdicts.
Flags 0 make every case of the space supported, so a proposal run also exits with status 1 when its `unsupported` count is above zero.
Other differences between two verdicts are not violations of this property.

`--script` runs one script instead of the enumeration, with `--lock-time` (default 2) and `--sequence` (default `0xfffffffe`).
It accepts hex bytes, and it splits them into instructions at push boundaries.

### The rejection search

`--campaign rejection` runs the block mutations of [design record 0013](design/0013-rejection-paths.md), stage 1, the state mutations of stage 2 and the header plans of stage 3.
Its harness is the trap build `core-oracle-trap`, which ends on a signed overflow in `ConnectBlock`.

```bash
python3 -I scripts/conformance.py fetch short D
python3 -I scripts/campaign.py run --campaign rejection --signer build/core-harness/core-signer --seed 20261130 --cases 373 --seconds 600 --timeout 180 --batch-size 64 --ranges short D --output build/campaign/rejection .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap
python3 -I scripts/test_campaign_blocks.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap build/core-harness/core-signer
```

The CI run has 373 cases (section 9.3).
The block plans give 314 directed cases and the 8 free cases of the derived states.
The header plans give 35 directed and 16 free cases.
The search takes about 66 seconds on a development machine. The self-test, with the reductions of K1, K6 and K7, takes about 151 seconds.
At the base of stage 3 the two took 67 and 149 seconds on the same machine and load.

The CI step of stage 2a took 473 seconds, 2.2 times its local time.
With the triage self-test of stage 4, the step takes 230 seconds locally, about 510 of its 600 seconds at that ratio.
A run with more cases, such as `--cases 3000`, runs more free cases outside CI.

The gate *Rejection search on the nine ranges* of [AGENTS.md](../AGENTS.md#checks) derives a state in each of the nine ranges of the conformance corpus.
It reaches each moved height of the class *Supplied state* with a real block.
It fetches about 840 MB and writes about 410 MB of derived states.
Run it on one core at low priority with `--jobs 1` and `--timeout 300`, because the oracle reads the whole set of A in about 45 seconds.
`--jobs` sets how many whole-set twins of R4 run at once, 4 by default.

`scripts/campaign_blocks.py` holds the plans, the classification and the report.

A case is a block plan: a seed, a list of mutations, and in the directed mode the expected reject site (section 5.1).
The block mutations of stage 1 have two seeds: the 17 committed rule-change blocks and the made chain from the genesis block. So without `--ranges` a run needs no download.
A made block keeps the header and the chain of a real block, gets new transactions, and runs with `check_pow` false.

Its transactions spend made coins that the request supplies, such as coinbase coins at a chosen depth and P2SH coins.
After the mutations, the fix-ups set the coinbase claim, the Merkle root and the signatures (section 5.4).
`core-signer --sign` signs each made spend of a P2PK coin with key 1, after every mutation of the plan.
A mutation of a signature, such as an R that is not strict DER, changes the signer's result.
A real spend keeps its real signature.

A real block keeps its header and its proof of work, and runs with `check_pow` true.
The generator keeps each seed's AuxPoW payload unchanged, so each emitted block satisfies `Block.payloadNoWitness` as its seed does (section 4).
It drops a block that does not keep its seed's payload and AuxPoW bit, and the report counts it as "payload changed".

The run has two parts:

- **Directed cases.** Each one aims at one reject site of section 3.2, or at one condition of a site.
  Its rule gives the reason, the score and the code, and cites the lines of `src/validation.cpp` at the pin.
  A person derived each rule from that text, and no program supplies it.
  The cases also include accepted controls at each boundary, such as exactly 20,000 signature operations.
- **Free cases.** `random.Random(seed)` draws one to four mutations on a seed, and agreement is the only property.

The oracle gets each request first.
The harness gets the same request without a block that the oracle found outside the `int64_t` range, as in the full comparison.
A disagreement, a response that differs from the rule of a directed case, a nonzero exit or a timeout is a candidate.
Three results are exclusions: a request error of both programs, an `outside_model` error of the oracle, and a range end outside `int64_t`.
Each one is an exclusion only when the driver confirms its condition from the request, and otherwise it is a candidate:

- **Refusal.** Both programs refuse a request that breaks a stated rule of the argument domain, here a supplied amount above `MAX_MONEY`.
- **Unsupported.** The oracle's response is exactly the documented error `outside_model` at the candidate, with the detail `newCoinsExist`. Core's response is a well-formed result with a record for each block. A transaction of the block other than the coinbase has the ID of a supplied coin.
- **Out of domain.** The driver walks `ConnectBlock` on the request in Python, in Core's order. The steps are BIP30, the inputs, the signature operations, the sums, `CheckTxInputs` and the reward of line 1996. The walk follows the spent coins, and its size test counts every byte of line 2972, with the AuxPoW payload. It applies the blocks before the candidate only when both programs accepted each of them. It must establish that Core's execution reaches a sum outside the `int64_t` range. A step that the walk does not model exactly, such as a script other than `OP_1`, keeps the case a candidate.

`summary.json` holds the report of section 9.1.
It counts the cases that ended at each site in each mode, and the cases and the sites of each mutation class.
It also counts the constructor path of each Lean rejection.
It lists the sites and the paths that no case reached.

The key `flags` counts the cases of each operation by `check_pow` and `check_merkle_root`.
A case with `check_pow` false skips the proof-of-work test of line 2933.

`transcript.jsonl` has one line for each completed case, in order.
The line gives the SHA-256 of the requests and the responses of both programs, of the twins too.
Before the hash, the paths of the run, of its derived states and of the harness become the names `<run>`, `<derived>` and `<harness>`.
So two runs of one search with two builds of the harness give equal lines ([coverage of the rejection search](core-harness.md#coverage-of-the-rejection-search)).

The key `exit` holds the exit conditions of stage 1.
The run exits with status 1 when one of them fails:

- A site of `CheckTransaction`, `CheckBlockHeader`, `CheckBlock`, `ContextualCheckBlockHeader` or `ContextualCheckBlock` has no directed case that agrees.
- A site of `ConnectBlock`, `CheckTxInputs` or `CheckInputs` has no directed case on a made block that agrees.
- A condition of section 3.2 that a request reaches alone has no directed case that agrees. The report lists the three other conditions with their arguments.
- A case ends at a site of section 3.3.
- The exclusions are 2 percent of the cases or more.
- A candidate exists.
- A rejection names a path outside the inventory of section 9.2, or a path of its table of unreachable paths.
- A counted path of the inventory of section 9.2 has no case (condition 3 of section 9.2). The inventory has the 80 paths of six operations, with the 12 paths of `HeaderRejection`.
- A site of `AcceptBlockHeader` or `ContextualCheckBlockHeader` has no directed `block.header_sequence` case that agrees (`stage3_condition_1`).

A saved failure has the format `dogelib-campaign-failure/1`, with `plan_kind` `block` or `header` and the plan in `plan`.
It also holds `harness_requests`, the requests that the harness got.
`campaign.py replay` sends the stored requests to the oracle again, and their harness form to the harness.

`scripts/test_campaign_blocks.py` compares the inventory with the error types of the Lean source, constructor by constructor.
It checks the exclusions on requests that pass their domain checks.
It also checks that a malformed result of Core, an undocumented oracle error and an out-of-domain end where Core reaches no such sum are candidates.

Section 9.3 gives the search, its self-test and the [triage self-test](#the-triage-self-test) ten minutes together.
In CI the three commands read one deadline, in seconds since the epoch, from `DOGELIB_REJECTION_DEADLINE`.
Each run, each replay and each child process stops at it, and the command fails.
Each child gets only the time left when it starts, and no child starts after the deadline.
The children are the oracle and the harness of each batch and replay, `core-signer`, and the version queries and `git` commands of the metadata.
Without the variable, each command has its own 600 seconds.

Each child runs in its own session, which a signal to the command does not reach.
Every child starts and ends through `scripts/children.py`, inside the guard of the command.

Its handler of SIGTERM, SIGHUP and SIGINT only records the signal, and never raises.
A child is registered before any point where the command acts on a recorded signal.
The command acts on it at a checkpoint, at most 0.05 seconds into a wait for a child.
Then it kills and reaps every registered child, and exits with status 128 plus the number of the signal.
SIGTERM from the backstop `timeout` of CI gives status 143.

It also plants the mutants of section 10 on the directed cases of the CI seed:

- K1 makes the harness accept a coinbase that claims exactly one koinu above the subsidy and a fee that is not zero.
- K2 makes the oracle accept a spend of a coinbase coin at depth 239, from a coin height of 145,000.
- K3 makes the harness accept a block whose 20,001st signature operation comes from a P2SH input.
- K4 makes the oracle report a failed strict-DER signature from height 1,034,383 with the mandatory reason.
- K8 makes the harness exit on a block of exactly 1,000,001 base bytes.
- K9 makes the oracle return `outside_model` or an adapter error for a made block that spends a P2SH coin.
- K7 makes the harness report the score 10 for `bad-prevblk` at a certain header. The predecessor of that header has a member of the failed list two entries below it. K7 runs on the directed header cases alone.

Each trigger reads the request, except that of K4, which reads the oracle's reason, and that of K7, which also reads Core's `failed_at`.
The search must find each mutant, and no K9 case may be an exclusion.
Each saved failure must keep its trigger, and replay with the planted program and not with the real one.

#### Header plans

Stage 3 adds header plans of `block.header_sequence` (section 5.1), in `scripts/campaign_headers.py`.
A header plan builds the index entries, the failed list, the adjusted time, the checkpoint option and the headers of one request.
Its seeds are those of section 4: the full mainnet headers of `tests/block/mainnet-auxpow-activation-full-headers`, `mainnet-bip66-full-headers` and `mainnet-bip65-full-headers`, and the mined regtest headers of `tests/block/regtest-header-sequences`.
A real header keeps all of its bytes, so it keeps its seed's AuxPoW payload and AuxPoW bit.
The one change of a header, its nonce, is refused on a header with the AuxPoW bit.

The class *Header index* changes the index and the failed list.
It sets a failure flag or `scripts_valid` on an entry, or adds a member to the failed list.
It removes the highest entry, sets an anchor, or adds a second anchored branch.
The other mutations move the heights of the index, or set the adjusted time from a header's time.
They also clear the checkpoint option, change a nonce, and reverse or repeat the headers.

A plan with a changed nonce is kept only when each header whose nonce changed fails Core's `CheckProofOfWork` (src/pow.cpp, lines 115 to 132).
The check runs the mutations again to find those headers, because a later `reverse` or `repeat` moves them.
A compact target that line 124 refuses fails whatever the nonce: a negative, zero or overflowing target, or one above the network's `powLimit`.

Each request stays in the documented domain of the operation ([header-sequence validation](oracle.md#header-sequence-validation)).
The index is well formed, each member of the failed list has `failed_valid`, and the adjusted time is in range.
So no header case is an exclusion, and an error of either program is a candidate.

The 35 directed cases reach the four sites of `AcceptBlockHeader` and the seven of `ContextualCheckBlockHeader`, with accepted controls.
Most stand on the AuxPoW activation headers.
For example, a member of the failed list two entries below the predecessor gives `bad-prevblk` of line 3253.
The second branch holds the checkpoint 371,337 and gives `bad-fork-prior-to-checkpoint` to the header of 371,331.
Moved heights put the AuxPoW header of 371,337 at 371,336, and base versions 2 and 3 at the heights of BIP66 and BIP65.

No mainnet seed holds a legacy header with 11 entries below it, another `nBits` or an earlier time, without a new proof of work.
So `late-legacy-block`, `bad-diffbits` and `time-too-old` use the mined regtest headers.
Each rule names its position in the request, and R2 also compares `failed_at`.
The 16 free cases come from a random stream of their own, so the free block cases of a seed stay the same.

Three sites share `bad-prevblk`, and Core's site comes from Core's own result.
On a rejection, `marked_failed_child` is Core's `setDirtyBlockIndex` after the call.
Before a rejection only the loop of lines 3246 to 3250 inserts into it, and that loop visits the predecessor at least.
So a non-empty list is line 3253.

With an empty list, the score and the code name line 3231 (10 and 0) or line 3234 (100 and 16).
Any other result names no site.
Then the case stays a candidate, the report counts it at a site outside section 3.2, and the reducer refuses it.

The oracle's site comes from the constructor of its diagnostic.

`scripts/compare_core.py` compares the two header results with each other, and not their scores with the table of section 3.2.
So the search also requires each side's score and code to be those of the site that its own result names (section 6.1).
A free case that fails this check names its failing side.

#### Derived states and state mutations

Stage 2 adds seeds of the conformance corpus.
With `--ranges`, the search first makes a *derived state* at fixed heights of each named range, with `scripts/derive_states.py` (section 5.5).
The trap build of the harness runs the range request up to the block below the seed.
It writes its carried set there as a snapshot.
Every block of that run must give its line of the committed expected results, `tests/conformance/ranges/<range>/expected.jsonl`.

The state of a case has three parts: that snapshot, the chain of the range request with the headers above it, and the BIP34 ancestor.
The coins of a request are the entries of the snapshot whose transaction ID a block of the request names.
So they are Core's own entries, and no program under test makes them.

| Range | Height | Use |
| --- | ---: | --- |
| `short` | 10,000 | Most of the directed cases. A multiple of 1,000, for the control of exit condition 4 |
| `A` | 145,002 | A legacy block, moved past 371,337 |
| `B` | 371,337 | The first AuxPoW block, moved below 371,337 |
| `C` | 599,001 | An AuxPoW block of base version 2, moved past 600,000 and past 1,034,383 |
| `D` | 1,034,384 | DERSIG, the fixed subsidy, and BIP34 when moved up |
| `E1`, `E2` | 1,198,521 and 1,702,521 | The control alone, with the chain unchanged |
| `F` | 3,464,751 | CHECKLOCKTIMEVERIFY |
| `H` | 5,049,002 | The control alone |

A *state mutation* keeps the real block, with its real proof of work and both flags true, and changes the state.
It removes a coin, or adds one under the ID of a transaction of the block.
It can change the amount, the script, the height or the coinbase flag of a coin.
It can also change the times of chain entries 2 to 10, the `nBits` of the predecessor or the adjusted time.

A *move* adds a multiple of 10,080 to the heights of the chain and of the block (section 5.3).
So the block meets the rules of another height.
The coins keep their heights.
The BIP34 ancestor follows the new height: null below 1,034,383, and from it on the hash of the mainnet block at that height.
A seed of E1 or E2 keeps its chain, so it gets no move and no change of the chain.

`BIP34Hash` is the hash of block 1,032,483, so the skip of lines 1877 to 1879 never applies.
So `ConnectBlock` runs the BIP30 test on every seed ([design record 0010, section 2](design/0010-block-validity.md#2-facts-at-the-pin), and [finding 4 of the `ConnectBlock` review](reviews/connect.md)).

The rule of a directed case on a derived seed takes its facts from the real block and Core's coin entries.
Examples are the fee of a transaction and the claim of the coinbase.

The search keeps each kind of directed case on the first seed that holds it, so a run with `--ranges short D` puts most cases on short.
The controls stay on every seed.

Two block mutations change the transactions of a derived seed.
One puts a real spend before the transaction that funds it, and one adds a spend of a missing coin.
Each such request has `check_pow` false, and holds the real block of the same height after the candidate.
Eight free cases draw state mutations on the seeds of the first range.
`--free-derived N` sets their number, and `--free-headers N` sets the number of free header plans, 16 by default.
So a longer run outside CI can draw more of both, and CI keeps its cases.

Each case of `block.validate` has twin requests:

- **R4.** The same blocks on the whole carried set, through `coins_file` and `blocks_file`, for a derived seed. For a made block, the same blocks on its supplied coins whose ID a block names. If the driver's Python reader cannot read a block, the twin keeps every supplied coin. A transaction without inputs and with one output is an example. Its bytes 0 and 1 read as the marker and the flag of a witness transaction. Each program must give the same block records on both requests, under the projection of section 6.2. Both programs must also agree on the twin, under the full comparison.
- **R3.** For a candidate before the real block, the real block alone on the same coins. Each program must reach the same coins after both requests. The real block must give its line of the expected results, and so must the control of each seed.

A failure of R3 or R4 names the program that differs from itself, so the search can name the failing side of a digest difference.
The oracle reads a whole snapshot slowly: about 19 seconds for the 495,634 coins of D at 1,034,384, against 0.6 seconds for the harness.
So the twins with `coins_file` run as separate children, `--jobs` at a time, and each child gets only the time left of the deadline.
The CI search allows 180 seconds a request, because four such twins of D at once took more than 60 seconds on a runner.
A twin that passes the limit is a `timeout` candidate, and `exit` also counts it as `whole_set_twin_timeouts`.

The report adds the counts of R3, R4 and R5, the control of each derived seed and the outcome of each move.
It also lists the sites of `ConnectBlock`, `CheckTxInputs` and `CheckInputs` that a case reached on a real block with both flags true.
It also gives `sigops_1969_bound`: for each seed, the largest count of signature operations that a state mutation can give the block in `ConnectBlock`.
That bound counts every input as a P2SH spend, with the accurate count of the last push of its scriptSig.
It is far below 20,000 for each seed, so `bad-blk-sigops` of line 1969 has no case on a real block.

`exit` holds the exit conditions of stage 2 for the ranges of the run.
Each check names what it requires, so a count of zero or an empty list fails it:

- The control of each seed of `HEIGHTS` in each named range.
- A case on a real block for each site of the three functions, or for line 1969 a bound under 20,001 for every seed.
- Each move of section 5.3 whose range the run names: `late-legacy-block` from A, `early-auxpow-block` from B, `bad-version` and `bad-cb-amount` from C, and `bad-cb-height` from D.
- A case of exit condition 4, at least one R3 case of a candidate before the real block, and at least one R5 case. The controls count apart from R3.
- R4 on every case of `block.validate`, and at least one completed case.

The self-test removes each required class from a complete report, and each removal must fail the gate.

The self-test plants two more mutants on the derived state of short at 10,000:

- K5 makes the harness report one coin less, and another digest, after a rejected candidate of the class *Coins and inputs*. The search finds it through R3, as a `digest` candidate on the Core side.
- K6 makes the oracle accept a real block with an added unspent coin under the ID of its second transaction. The search finds it as a `verdict` candidate on the Lean side.

The runs of K1 to K4, K8 and K9 skip the twins, which the search itself runs on every case.

#### The request domain

A request that one program refuses as a request, or that ends in a documented adapter error, has no verdict to compare.
The search reports such a request as a candidate, but the fault is in the generator.
`scripts/request_domain.py` states the request domain of the six operations of the search, so that a sweep can find such requests without either program.

`faults` checks one request against the conditions of `CONDITIONS`.
Each condition names its source. The source is a section of [the oracle format](oracle.md), or the line of the adapter or the harness that gives the error.
The domain is the intersection of the two programs' domains, so an argument that only one program reads, such as `coins_in_memory`, is outside it.
A request of another operation, and a request that the checker cannot decide, such as `block.contextual_check` on a network other than mainnet, is a fault.

The sweep makes the cases of one seed as the search makes them, with `core-signer` and the derived states.
It checks each request and each R4 and R3 twin:

```bash
python3 -I scripts/conformance.py fetch short D
python3 -I scripts/request_domain.py sweep --signer build/core-harness/core-signer --seed 20261130 --cases 373 --ranges short D --output build/request-domain/20261130
```

The R4 twin of a derived case names a file of blocks and a snapshot.
The sweep writes them under `--output` and checks them as the oracle reads them.
An exception of `build` or `check_plan` other than the skips that `make_cases` counts is a generation error.
The sweep exits with status 1 on a generation error or a request fault, and when it made no case.
`request_domain.py check` reads a file of requests, one a line, and keeps the exact decimal value of each number, as [the oracle format](oracle.md#requests) requires.

The sweep checks the requests, not the answers of the programs.
It also leaves out the conditions that depend on a verdict or on a state that a program builds:

- The link of a block to the last accepted block. The sweep requires only that each block names the supplied predecessor or an earlier block of the request.
- The adapter errors of `block.header_sequence` after its index is read: the `work_view` errors of the oracle and the preflight of the harness (`sequencePreflight`). Both read the index as the earlier headers of the call change it.
- The `outside_model` errors of `block.validate`, which follow from the run of `validateBlock`.

`scripts/test_request_domain.py` plants one fault of each condition on a copy of a real request.
Each copy must give the fault of its own condition, and a condition without a planted fault fails the test.
The faults include one transaction ID twice in `coins`, on a made case and on its R4 twin.

### Reduction

`campaign.py reduce <failure> <oracle> <harness> [<signer>]` reduces a saved failure of one generated or proposal case.
A generated failure needs the signer.
The reducer refuses a record of existing requests, and a batch of several cases, because they have no single construction plan.
It exits with status 0 when it writes an output.
It exits with status 2 for such a record, or when the stored plan no longer reproduces its failure condition.

```bash
python3 -I scripts/campaign.py run --campaign proposal --script '51 52 b3 51 87' --seed 0 --cases 1 --output build/campaign/seed .lake/build/bin/dogelib-oracle .lake/build/bin/proposal-replay
python3 -I scripts/campaign.py reduce build/campaign/seed/<run>/failures/<digest>.json .lake/build/bin/dogelib-oracle .lake/build/bin/proposal-replay
```

The reducer changes the plan, not the bytes.
It runs each candidate plan alone through the same run path as `run`, with the record's seed and timeout.
So a preserve plan is signed again after its mutations, and a commitment plan is signed before them and keeps its signatures.
A candidate replaces the plan when that run saves a failure with the same property, class and failing side.
A candidate that the plan's construction cannot build, such as a mutation of an input that the candidate removed, is skipped.

It tries the changes of [section 7.4](design/0009-bug-finding-campaign.md#74-replay-and-the-reducer) in this order:

1. Remove one element, then two adjacent elements, then each half of four or more elements. An element is a mutation, the signature-encoding mutation or a script instruction.
2. Remove each other input and each output, then move input `n` to position 0 or one position towards it.
3. Replace the value of each push in a script with 0. Then set the version to 1, each nonfinal sequence to 0 and each output value to 0. Replace the lock time with the least value of its class.
4. Clear each flag that is not P2SH in a generated plan. Keep each result inside the assertion domain of C7.
5. Set every hash type to ALL, then each one. Then replace a true selector with `01` and a false selector with the empty push.
6. Remove one byte of each other script.

The lock-time classes are the values below 1,000,000, the values from 1,000,000 to 499,999,999, and the values from 500,000,000.
The classes are specific to the 2-of-3 recovery template of decision 1.
Its CLTV operand is 1,000,000, and 500,000,000 separates heights from times (C4).
The template has no `OP_CHECKSEQUENCEVERIFY`, so 0 represents every nonfinal sequence.
A plan for another template needs its own classes.

A candidate must also stay in the domain of its property (section 7.4).
Every property of section 11 assumes a P2SH spend, so a generated candidate keeps the P2SH flag.
The ordinary branch (Q1) needs a true selector, and the recovery branch (Q2 and Q3) needs a false one.
The reducer skips a candidate that leaves this domain, when the stored plan is inside it.

After each accepted change, the reducer starts its current step again on the new plan.
It repeats the six steps until a complete pass accepts no change, and then it gives the label `minimal`.
The output is then 1-minimal for these changes only.
`--max-candidates` (default 2,000) limits the candidates that the reducer runs.
If the limit stops the reduction before such a pass, the label is `budget`, and the output still keeps the failure condition.

The reducer caches each result by its canonical plan, so a candidate runs once.
It writes the output to `reduced/<digest>.json` beside the run's `failures/` directory.
The output is a complete saved failure with `reduced_from` set to the original file name.
Its `reduction` field records the label, the number of candidates, the limit and each accepted change with its step.
The console shows the output path, the label and the counts, without requests.

The campaign self-test needs `proposal-replay` beside the oracle, or `--proposal-replay PATH`.

It runs the faulty search over all scripts of up to three instructions and requires violations of exactly three instructions.
It runs the corrected search over the whole space and requires no violation.
It reduces `51 52 b3 51 87` and requires three instructions with the label `minimal`.
It also reduces the first saved detection of each mutant M1 to M6.
Each reduction must keep the failure condition and the mutant's trigger, and its output must replay.
Each reduced generated plan must keep the P2SH flag and a selector of its branch's truth value.

A planted Core fault flips the verdict of each spend with a hash type `0x82` signature.
The self-test reduces its first three detections, and each reduced plan must keep a `0x82` signature.
The unmodified harness must also give the expected verdict on the reduced spend, so the template runs.
A stand-in replay that answers every request with an error must fail all 200 cases of a corrected search.
It writes the labels, candidate counts and plan sizes to `build/campaign/mutant-reduction.json`.

#### Block plans

A saved failure of the rejection search has `plan_kind` `block` or `header`, and `campaign.py reduce` gives it to `scripts/campaign_reduce_blocks.py` ([design record 0013](design/0013-rejection-paths.md), section 7).
A plan with made spends needs the signer.

A candidate replaces the plan when the run saves a failure of that candidate alone with the same property, class and failing side.
Its block records must also reach the same reject sites in each program, with the same constructor path of the oracle.

Two sites can share a reason, score and code, such as `bad-blk-sigops` of lines 1969 and 2994. For the oracle, only the path separates them.
The oracle's path is no evidence of Core's site, so Core's own result must name it.
The reasons `bad-blk-sigops` and, in `block.validate`, `bad-txns-nonfinal` do not.
For `bad-prevblk` of `block.header_sequence`, Core's marks, score and code name the site, as in [header plans](#header-plans), or name none.
The reducer refuses a failure whose Core rejection names no site, and `campaign.py reduce` reports the label `refused`.

The search saves a failure of several plans only for a batch whose cases each passed alone.
The reducer neither reduces such a failure nor accepts one for a candidate.

The reducer tries these changes in order, and repeats them until no change applies:

1. Remove one mutation, then two adjacent mutations, then halves.
2. Remove the real transactions that no mutation names and no later transaction spends. Try all at once, then halves, then each one. A removal names each transaction by its ID, and applies after the mutations. Then remove the made spends of the seed, and each input and output of a made transaction.
3. Replace a real seed with a made block on the same header.
4. Restrict the coins to the IDs that the blocks of the case name.
5. Replace each number of a mutation with 0, 1 or half of it, when that is simpler.
6. Clear `check_merkle_root`, or clear `check_pow`. Each is a candidate of the current plan, so a failure that needs one check can lose the other.

For a header plan, step 2 removes the headers after Core's `failed_at`.
Then it removes each earlier header that no later header of the request names as its predecessor.
Steps 3, 4 and 6 are block-only: a header request has no made block, no coins and neither flag.

A removed real transaction changes the Merkle root, so that candidate has `check_pow` false.
`build` applies the fix-ups again for each candidate.
It refuses a candidate whose block does not keep its seed's AuxPoW payload and AuxPoW bit, and one that the plan's construction cannot build.
The reducer never shortens the chain (section 5.5).

With twins, the candidates of one step run in chunks of 1, 4, 16 and so on, until one keeps the failure condition. Without twins, they run in one chunk.
Each chunk is one run of the search.
The first such candidate is the one that a sequential search takes.
The runs reuse the revisions of the first run.

They run the twins of R3 and R4 only for a failure of R3 or R4, or a `digest` failure.
Only then can a twin decide the condition.
The output goes to `reduced/` beside the run, with the label `minimal` or `budget`.
`minimal` follows a complete pass of the six steps in which no step had a candidate left to try.
It holds the files of its twins, so it replays after the reducer's work directory is gone.

The self-test reduces the first saved failure of K1, K6 and K7.
With `--reductions all` it also reduces K2, K3, K4, K5, K8 and K9, which do not fit the ten minutes of CI with headroom.
K5 is the only one whose reduction runs the twins of R3 and R4, and the costliest, at about 22 seconds.
Each reduction must keep the mutant's trigger, and a `minimal` output must replay with the planted program and not without it.

### Production replay

Design record 0009, [section 9.1](design/0009-bug-finding-campaign.md#91-levels), counts a candidate as a finding only after a replay through Core's production path.
`campaign.py replay --level` replays one saved failure of one generated signed-spend case at level L1 or L3.
Each replay appends its evidence to the saved failure, in the `production` field.
The field is an addition to `dogelib-campaign-failure/1`, so the format name stays the same.

Build the programs at one Core commit, each in its own directory:

```bash
scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness
taskset -c 16-23 nice -n 19 scripts/build_core_node.sh --revision e0a1c157791544e818c901bd9341896965afbf9d <dogecoin-git-clone> build/core-node
```

Replay a saved failure at each level:

```bash
python3 -I scripts/campaign.py replay --level L1 <failure> .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
python3 -I scripts/campaign.py replay --level L3 --signer build/core-harness/core-signer --node build/core-node <failure> .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

`--target pin` is the default, and it needs builds at the pin `e0a1c15`.
`--target upstream` labels builds of another commit, as [section 9.2](design/0009-bug-finding-campaign.md#92-the-current-upstream-revision) requires.
`--revision COMMIT` also requires each build to name that full commit.
Every result records the commit, the build stamps and the SHA-256 of each program.

The replay refuses a program without a build stamp, such as a wrapper of the self-test.
It refuses a stamp of another commit, an L3 call without `--signer` and `--node`, and a saved failure outside `build/campaign/`.

| Exit status | Outcome |
| --- | --- |
| 0 | `reproduced` |
| 1 | `not-reproduced` |
| 2 | A refusal, SIGTERM or an unexpected error. The saved failure does not change. |
| 3 | `not-comparable` at L3, or `error` at L1. The replay decides nothing. |

SIGTERM stops the node and deletes its data directory before the replay exits.
The node also gets SIGKILL from Linux when the replay process dies by SIGKILL (`PR_SET_PDEATHSIG`).
After a SIGKILL, the data directory stays under `build/campaign/`.
The console shows the level, the commit, the outcome and the labels at the pin and at upstream, without requests.

#### Builds at another commit

`scripts/build_core_harness.sh --revision COMMIT <clone> <build-dir>` builds the harness and `core-signer` at that commit.
The directory must not be `build/core-harness`.
The first line of `core.stamp` is then `revision <commit>`, and `core.revision` holds the commit.
Both programs add `core_revision` to their `--version` output.
Without `--revision`, the build and its output do not change, and the pin in SOURCES.md and in CI stays `e0a1c15`.

For the upstream check, read the current commit of the pin's branch, and build from it:

```bash
git ls-remote https://github.com/dogecoin/dogecoin refs/heads/1.14-maint
scripts/build_core_harness.sh --revision <commit> <dogecoin-git-clone> build/core-harness-upstream
python3 -I scripts/campaign.py replay --level L1 --target upstream <failure> .lake/build/bin/dogelib-oracle build/core-harness-upstream/core-oracle
```

The clone must contain that commit.
On 2026-11-08 the branch was at the pin itself, `e0a1c157791544e818c901bd9341896965afbf9d`.

`scripts/build_core_node.sh --revision COMMIT <clone> <build-dir>` builds a `dogecoind` without a wallet, GUI, tests or ZMQ.
It exports the commit with `git archive` and writes `node.stamp` and `node.revision`.
It reuses the node when the stamp matches.

Pinned Core needs the Boost libraries system, filesystem, program_options, thread and chrono.
Recent distributions omit `boost_system`, so the script builds Boost 1.70.0 into the build directory.
It checks the SHA-256 of the archive first.
Boost 1.70.0 does not compile with glibc 2.34 or later, so the script applies the one-line change that Boost 1.78.0 made to `boost/thread/pthread/thread_data.hpp`.
`BOOST_ROOT` selects an installed Boost instead, and `BOOST_ARCHIVE` selects a local copy of the archive.
On this project's development machine, the node and its Boost built in 62 seconds with 8 jobs.

#### L1

L1 sends the stored requests, unchanged, to the oracle and to the harness build.
For the signed-spend family, `script.verify_legacy` calls `VerifyScript`, and `sighash.legacy` calls `SignatureHash` ([what the harness runs](core-harness.md#what-the-harness-runs)).
The outcome is `reproduced` when the stored class and failing side recur.
It is `error` when either program fails, crashes or times out, and `not-reproduced` otherwise.
L1 does not include the caller of [section 4, item 8](design/0009-bug-finding-campaign.md#4-behaviour-to-preserve): a node uses `CachingTransactionSignatureChecker` through `CScriptCheck`.

#### L3

L3 starts `dogecoind -regtest` in a new temporary data directory under `build/campaign/`.
The node binds RPC to 127.0.0.1 on the first free port from 24440 to 24479.
It does not listen for peers and does not connect to them.
These ports are outside the range of Core's functional test framework, 11000 to 20999, and differ from the default ports.
The replay stops the node on every exit path and deletes the data directory.

The outpoints of a saved case are random bytes, so L3 builds the same case on real outputs:

1. It mines 19 legacy blocks and 1,333 AuxPoW blocks, to height 1,352, with `generatetoaddress` (D96). Regtest starts AuxPoW at height 20, DERSIG at 1,251 and CHECKLOCKTIMEVERIFY at 1,351 (D14).
2. One funding transaction makes an output for each input. Input `n` gets the P2SH output of the redeem script, and each other input gets a bare `OP_TRUE` output. A block confirms the transaction.
3. The plan's inputs get these outpoints. In preserve mode, L3 first applies the mutations, because the signer signs the mutated transaction. In commitment mode, the mutations stay. A mutation of an outpoint or of the input count is refused, because no output can match it.
4. If the spend has no output, L3 adds one zero-value `OP_TRUE` output, because `CheckTransaction` rejects a transaction without outputs (D90). The evidence records this change.
5. `core-signer --sign` signs the same plan again: the same mode, keys, hash types, selector and signature mutation. The oracle and the harness check each signing digest, as in a run.
6. The rebuilt case must keep the saved property, verdict, error name and digest relation. Otherwise the outcome is `not-comparable`.
7. The harness that found the candidate must show the saved class and failing side on the rebuilt bytes. It is the harness of the record's replay command, or `--candidate-harness`. Otherwise the rebuilt case lost the candidate's trigger, and a node that agrees with the property gives `not-comparable`.

The node checks the spend twice:

| Path | Script flags | Source |
| --- | --- | --- |
| `sendrawtransaction` and `AcceptToMemoryPool` | The flags of the spend request, through `-promiscuousmempoolflags`. A hash-type mutation or a `hash_byte` signature clears STRICTENC from the plan's flags (`spend_flags` in `scripts/campaign_generator.py`). Regtest does not require standard transactions, so the node accepts the option. | D95, D97, D14 |
| `submitblock` with an AuxPoW block that holds the spend | The consensus flags of the block's height: P2SH, DERSIG and CHECKLOCKTIMEVERIFY, flags 517. CHECKSEQUENCEVERIFY is not active at that height, and `IsWitnessEnabled` returns false. | D96, D36 |

Both paths call `VerifyScript` through `CScriptCheck` with `CachingTransactionSignatureChecker`, the production caller.
The replay starts the node with `-par=1`, so a block's script check runs in the calling thread and its error reaches `submitblock`.
The replay maps each rejection reason to an error name through `ScriptErrorString` (D99).
Another rejection, such as `non-final` or `bad-txns-vout-empty`, makes the path `not-comparable`.

The mempool result decides the L3 outcome, because the mempool uses the flags of the spend request.
If the rebuilt request has other flags, the outcome is `not-comparable`.
After the plan's flags, the mempool checks P2SH alone again, and it reports only the first failing input (D97).
So L3 refuses a plan without P2SH or with CLEANSTACK, which the bare `OP_TRUE` inputs would fail.
The outcome is `reproduced` when the node's verdict or error name differs from the saved expectation, and `not-reproduced` when it agrees.

Core prefixes a Script rejection with `non-mandatory-script-verify-flag` when the spend passes without the flags of `STANDARD_NOT_MANDATORY_VERIFY_FLAGS` (D98).
At the pin, `MANDATORY_SCRIPT_VERIFY_FLAGS` is P2SH alone.
So that prefix does not separate policy from consensus: a block also reports a CHECKLOCKTIMEVERIFY failure with it.
The block result separates them.
The evidence sets `policy_only` when the mempool rejects the spend and the block accepts it.
For example, a high-S signature fails LOW_S in the mempool, and flags 517 accept it in a block.

After funding, the tip is at height 1,353, and `CheckFinalTx` tests the spend for the next block, height 1,354.
L3 can compare only a spend that is final in that block.
A spend is final when every sequence is `0xffffffff`.
It is also final when its lock time is a height below 1,354, or a time before the median time past.
The node rejects any other spend with `non-final`, so its outcome is `not-comparable`.

A valid recovery spend (Q2) is never final there, because the template's CLTV operand is the height 1,000,000.
The generator's acceptance cases also set lock time 1,000,000 with a nonfinal sequence on input `n`.
So most generated Q1, Q4 and Q5 cases, and every Q2 case, are `not-comparable` at L3.
Q3 cases at a lock time below 1,354 or a time lock time, and spends at lock time 0, are comparable.

#### Classification

After each replay, `production.classification` labels the candidate from the latest outcome of each level.
`label` uses the replays at the pin, and `upstream` uses the replays at upstream, or is null.
A Core-side candidate has the failing side `core`, `both` or `undetermined`.

| Candidate | Outcomes | Label |
| --- | --- | --- |
| Core-side `verdict` | L3 `reproduced` | `reproduced` |
| Core-side `verdict` | L3 `not-reproduced`, L1 `reproduced` or `not-reproduced` | `harness-fault` |
| Core-side `verdict` | L1 `reproduced`, no comparable L3 result | `reproduced-at-l1`: the candidate still needs L3 |
| Core-side `digest` | L1 `reproduced` | `reproduced` |
| Core-side `digest` | L1 `not-reproduced` with a harness whose SHA-256 differs from the harness that found the candidate | `harness-fault` |
| Any other | A `reproduced` outcome at either level | `reproduced` |
| Any | Every other combination, including an L1 `error` | `undetermined` |

The SHA-256 of the harness that found the candidate is `revisions.core_sha256` of the saved failure.
The search records it from the harness file when the run starts, so a later rebuild at that path does not change it.
For a saved failure without that value, the replay hashes the file that `--candidate-harness` names.
Without either, the hash is unknown, and a Core-side `digest` candidate that L1 does not reproduce gets the label `undetermined`.

For a `verdict`, L3 overrides L1, because only a node runs the production caller of [section 9.1](design/0009-bug-finding-campaign.md#91-levels).
Suppose that L1 reproduces the candidate and L3 does not.
Then the fault is in the harness's own code around `VerifyScript`, such as its transaction or flag handling.
For a `digest`, L1 decides: `sighash.legacy` calls `SignatureHash` itself, and L3 checks only verdicts.

`production.replays` keeps every replay in order, with its level, target, commit, build identities, requests, full responses and node rejection reasons.
L3 evidence also keeps the funding transaction, the new outpoints and the signer's requests and responses.
It keeps the end of the node's `debug.log` and the time of the replay.
Keep this evidence private under `build/campaign/`, as [SECURITY.md](../SECURITY.md) requires.

#### The self-test of design record 0009, stage 4

```bash
python3 -I scripts/test_campaign_production.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle --node build/core-node --upstream-harness build/core-harness-upstream/core-oracle
```

The self-test plants the harness fault M3 of [section 8.2](design/0009-bug-finding-campaign.md#82-planted-harness-and-model-faults), which treats lock time 500,000,000 as a height on the recovery branch.
It runs the generated campaign until it finds the fault, then reduces the first detection.
The unchanged harness must not reproduce the reduced candidate at L1, and the replay must refuse the planted wrapper.
It checks the table of labels on stated outcomes.
A stamped build that exits with status 3 must give the L1 outcome `error`.
A stamped build that contains the planted fault stands for a faulty adapter: it must reproduce at L1 and get `reproduced-at-l1`.

`--node` adds L3.
The node must reject the reduced spend with `UNSATISFIED_LOCKTIME` in its mempool and in a block, and the planted wrapper must accept the same bytes.
The candidate must then have the label `harness-fault`.
The stamped faulty build must also become `harness-fault` after L3.
With `--candidate-harness` set to the unchanged harness, the trigger is lost, and the outcome must be `not-comparable`.
`--node` also checks five other spends:

- An ordinary 2-of-3 spend, which the mempool and a block accept.
- An early recovery spend at lock time 1,000, which both reject with `UNSATISFIED_LOCKTIME`.
- A commitment-mode spend whose version changes after signing, which both reject with `mandatory-script-verify-flag-failed`.
- A spend whose first signature has bit `0x20` of its hash-type byte flipped (`hash_byte`). The node and the harness must both use flags 541, without STRICTENC.
- A high-S spend, which the mempool rejects with `SIG_HIGH_S` and a block accepts, so `policy_only` is true.

`--upstream-harness` adds L1 against another harness build, with `--target upstream`.
It sends the requests of 500 generated cases to both harness builds and reports how many responses differ.
When the node build names the same commit, it also runs L3 with `--target upstream`.

`scripts/test_campaign.py` runs the L1 part, without `--node`.
`--keep DIR` copies the first detection and its reduced output to a directory under `build/campaign/`, which the self-test otherwise deletes.
With `--node` and `--upstream-harness`, the self-test passed 17 cases in 32 seconds on the development machine.
Each L3 replay took about 1.5 seconds, and the search and reduction took about 18 seconds.

### Triage of a block failure

[Design record 0013, section 6.5](design/0013-rejection-paths.md#65-triage) gives a finding of the rejection search one of six labels.
It also gives three checks that separate a fault of the harness from a behaviour of Core.
`scripts/campaign_triage_blocks.py` implements the check B1, the check B3 and the labels.
`scripts/campaign_node_blocks.py` implements the check B2 for the made chains of design record 0013, stage 4.
Each check appends its evidence to `triage.replays` of the saved failure, and the console line shows only the level, the outcome and the counts.

```bash
python3 -I scripts/campaign.py replay --level B1 <failure> .lake/build/bin/dogelib-oracle <the harness of the failure>
python3 -I scripts/campaign.py replay --level pin <failure> .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap
python3 -I scripts/campaign.py replay --level B3 <failure> .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap
python3 -I scripts/campaign.py triage [--derivation FILE] <failure>
```

A refusal records nothing, and exits with status 2.
Every child gets only the time left before `DOGELIB_REJECTION_DEADLINE`, when it is set.

#### B1: another carrier

The harness carries the coin set of `block.validate` in a map, or in Core's `CCoinsViewDB` with `coins_db` ([block validation in the harness](core-harness.md#block-validation-in-the-harness)).
It reads the coins from `coins` or from a snapshot in `coins_file`.
B1 sends each stored `block.validate` request of the failure to the same harness build three times:

- `map-inline`: the map, with the coins in the request.
- `map-file`: the map, with the coins in a snapshot file and the blocks in a blocks file. The height of each block comes from the harness's record of the stored request.
- `db`: `CCoinsViewDB` in a new directory, with a cache of 1 MB.

B1 first requires that the build gives the stored Core response on the stored request.
Otherwise the outcome is `not-comparable`, because the build is not the build of the failure.
B1 compares the three responses under the projection of R4 ([derived states](#derived-states-and-state-mutations)).
It also records whether each projection equals the oracle's stored one, so the evidence shows which carrier makes the candidate.

B1 also asks for Core's version-bits state of the block after the predecessor, with `version_bits_heights`.
Core's text gives the state alone in two cases (`src/versionbits.cpp`, lines 44 to 108, and `src/chainparams.cpp`, lines 97 and 105 to 111):

- A median time of the last entry of the previous period below the start of a deployment gives `defined`.
- From its start, SegWit is `failed`, because its timeout is 0.

In every other case the CSV state depends on the counts of the walk, which the harness seeds, and B1 records it as `not-checked`.
A chain without the eleven entries of that median also gives `not-checked`.

The outcomes are these:

| Outcome | Condition | Exit status |
| --- | --- | ---: |
| `carrier-dependent` | Two carriers give other projections, or a version-bits state differs from the state of Core's text | 0 |
| `carrier-independent` | Each carrier gives one projection, and no state differs | 1 |
| `not-comparable` | No request carries a coin set, the build does not give the stored response, or B1 cannot build each carrier of a request | 3 |
| `error` | A carrier or the version-bits request did not run to its end, or the harness reported no version-bits state or one of another height | 3 |

#### B3: the current upstream revision

B3 replays a failure that reproduces at the pin on a harness build of the current commit of `1.14-maint` of `dogecoin/dogecoin` ([design record 0009, section 9.2](design/0009-bug-finding-campaign.md#92-the-current-upstream-revision)).
`replay --level pin` first replays it on the unchanged pin build.
B3 refuses a failure without that reproduction.

B3 reads the commit with `git ls-remote https://github.com/dogecoin/dogecoin.git refs/heads/1.14-maint`, and records it with the time of the read.
Git runs in its own process group, like each child of the campaign.
The group ends at the deadline and on a signal to the command.

B3 then requires a build of that commit, from the first line of `core.stamp` and the `--version` output.
When the commit is the pin, the pin build is that build, and B3 records `pin_build_reused`.
When the commit is another one, B3 refuses the pin build. Build that commit with `scripts/build_core_harness.sh --trap-overflow --revision <commit>` in another directory.
A replay at the pin and B3 refuse a build with a planted fault.

On 2026-12-02 `git ls-remote` gave the pin `e0a1c157791544e818c901bd9341896965afbf9d` as the commit of `1.14-maint`.

#### B2: a node

B2 asks Core's own node for the verdict on a candidate.
`getblocktemplate` in the mode `proposal` calls `TestBlockValidity` on the node's tip with `fCheckPOW` false, and returns the reject reason alone (`src/rpc/mining.cpp`, lines 326 to 339 and 454 to 481, and `src/validation.cpp`, lines 3412 to 3433).
So the node judges a candidate through its own block index and its own coin database, and the candidate needs no proof of work.
The predecessors need one, and `submitblock` gives them to the node.

```bash
python3 -I scripts/campaign_node_blocks.py build/core-node/core/src/dogecoind .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

The script starts a mainnet node and a regtest node of `scripts/build_core_node.sh` at the pin.
Each has a new data directory under `build/campaign/node-replay`, no peers, and RPC on 127.0.0.1 only, with a new password in the node's own configuration file.
The script stops each node on every exit path.

- The made mainnet chain is the 30 committed blocks of [`tests/block/made-chain`](../tests/block/made-chain/README.md) on the mainnet genesis block. The candidates are at height 31.
- The regtest chain holds legacy blocks to height 20. The script builds it, and the candidates are at heights 19 and 20.

Each candidate has the reason of its site in Core's text, and the node must give it.
On the made mainnet chain, the harness and the oracle must also give it. Each gets one `block.validate` request of the whole chain and the candidate, from the empty coin set.

The script checks each response in full before it reads the reason.
The response must have the documented fields, a Boolean verdict, and one record for each block at its height and with its hash.
Every block below the candidate must be accepted.
The regtest candidates have the node and Core's text only, because the harness and the oracle run on mainnet.

Exit condition 2 asks for a candidate of four classes on each chain, and for a control:

| Chain | Class | Candidate | Reason | Site |
| --- | --- | --- | --- | --- |
| Mainnet | Coins and inputs | A spend of the coinbase of height 2, at depth 29 | `bad-txns-premature-spend-of-coinbase` | `src/validation.cpp`, lines 1433 to 1436 |
| Mainnet | BIP30 and BIP34 | The coinbase of height 5 again, which is unspent | `bad-txns-BIP30` | Lines 1882 to 1886 |
| Mainnet | Subsidy and coinbase amount | A coinbase of 1,000,001 DOGE, above the largest random subsidy, with no fee | `bad-cb-amount` | Lines 1996 to 2001 |
| Mainnet | Time and finality | A spend with lock time 1,000 by height and sequence 0 | `bad-txns-nonfinal` | Lines 3139 to 3141 |
| Mainnet | Control | A spend of the coinbase of height 1, at depth 30 | Accepted | |
| Regtest | Header fields | A legacy block at height 20 | `late-legacy-block` | Lines 3073 to 3077 |
| Regtest | Transaction form | A spend with the same outpoint twice | `bad-txns-inputs-duplicate` | Lines 552 to 557, through line 2984 |
| Regtest | Block structure and order | A second coinbase | `bad-cb-multiple` | Lines 2978 to 2980 |
| Regtest | BIP30 and BIP34 | The coinbase of height 5 again | `bad-txns-BIP30` | Lines 1882 to 1886 |
| Regtest | Control | The made block of height 19 | Accepted | |

Exit condition 3 asks which sites of the classes of [section 5.3](design/0013-rejection-paths.md#53-mutation-classes) each chain can hold.

The inventory of the script does not come from the table.
It has a unit for each reject site of the tables of sections [3.2](design/0013-rejection-paths.md#32-reject-sites) and 3.3, with its line.
The run requires the 47 sites that the record declares, and the same sites in `scripts/campaign_blocks.py`.
Two of them have an empty reason, at lines 1420 and 2004.

A site with two conditions that a request reaches alone has a unit for each condition.
It also has the four contexts of section 5.3 that no site names.
`SITE_TABLE` of the script must have exactly one entry for each unit and each chain.

A site that the chain can reach names its candidate, and the run requires the reason of Core's text for it.
A site that the chain cannot reach gives the lines of Core's text that make it unavailable.
All citations refer to `src/` of Dogecoin Core at `e0a1c157`.
`python3 -I scripts/campaign_node_blocks.py --table` prints the table.
The run checks that the table below has a row for each unit of the inventory, and that it is the printed table:

| Site | Classes | Made mainnet chain | Regtest chain |
| --- | --- | --- | --- |
| `bad-txns-vin-empty@531` | Transaction form | Case `vin-empty` | Case `vin-empty` |
| `bad-txns-vout-empty@533` | Transaction form | Case `vout-empty` | Case `vout-empty` |
| `bad-txns-oversize@536` | Transaction form | Unavailable: a transaction above 1,000,000 base bytes makes its block larger, and CheckBlock rejects the block with bad-blk-length (src/validation.cpp:2972-2973) before CheckTransaction (line 2984) | Unavailable: a transaction above 1,000,000 base bytes makes its block larger, and CheckBlock rejects the block with bad-blk-length (src/validation.cpp:2972-2973) before CheckTransaction (line 2984) |
| `bad-txns-vout-negative@543` | Transaction form | Case `vout-negative` | Case `vout-negative` |
| `bad-txns-vout-toolarge@545` | Transaction form | Case `vout-toolarge` | Case `vout-toolarge` |
| `bad-txns-txouttotal-toolarge@548` | Transaction form | Case `txouttotal-toolarge` | Case `txouttotal-toolarge` |
| `bad-txns-inputs-duplicate@557` | Transaction form | Case `inputs-duplicate` | Case `inputs-duplicate` |
| `bad-cb-length@564: script below 2 bytes` | Transaction form | Case `cb-length-1` | Case `cb-length-1` |
| `bad-cb-length@564: script above 100 bytes` | Transaction form | Case `cb-length-101` | Case `cb-length-101` |
| `bad-txns-prevout-null@570` | Transaction form | Case `prevout-null` | Case `prevout-null` |
| `high-hash@2934` | Header fields | Unavailable: the proposal calls TestBlockValidity with fCheckPOW false (src/rpc/mining.cpp:480) | Unavailable: the proposal calls TestBlockValidity with fCheckPOW false (src/rpc/mining.cpp:480) |
| `bad-txnmrklroot@2956` | Header fields, Block structure and order | Case `merkle-root` | Case `merkle-root` |
| `bad-txns-duplicate@2962` | Block structure and order | Case `duplicate-tail` | Case `duplicate-tail` |
| `bad-blk-length@2973: no transaction` | Block structure and order | Case `no-transaction` | Case `no-transaction` |
| `bad-blk-length@2973: base size above 1,000,000 bytes` | Sizes | Case `size-1000001` | Case `size-1000001` |
| `bad-cb-missing@2977` | Block structure and order | Case `cb-missing` | Case `cb-missing` |
| `bad-cb-multiple@2980` | Block structure and order | Case `cb-multiple` | Case `cb-multiple` |
| `bad-blk-sigops@2994` | Signature operations | Case `sigops-checkblock` | Case `sigops-checkblock` |
| `late-legacy-block@3077` | Header fields | Unavailable: src/validation.cpp:3073-3077. The chain holds legacy blocks only | Case `late-legacy` |
| `early-auxpow-block@3086` | Header fields | Unavailable: src/validation.cpp:3082-3086. The chain holds legacy blocks only | Unavailable: src/validation.cpp:3082-3086. The chain holds legacy blocks only |
| `bad-diffbits@3090` | Header fields | Case `diffbits` | Case `diffbits` |
| `bad-fork-prior-to-checkpoint@3099` | Header index | Unavailable: the last checkpoint in the index is the genesis block, because the next is at height 104,679 (src/chainparams.cpp:182-183 and src/validation.cpp:3093-3099) | Unavailable: the regtest checkpoint is the genesis block alone (src/chainparams.cpp:461-463 and src/validation.cpp:3093-3099) |
| `time-too-old@3104` | Header fields, Time and finality | Case `time-too-old` | Case `time-too-old` |
| `time-too-new@3108` | Header fields, Time and finality | Case `time-too-new` | Case `time-too-new` |
| `bad-version@3115: base version below 3 from BIP66Height` | Header fields | Unavailable: BIP66 starts at height 1,034,383 (src/chainparams.cpp:87) | Unavailable: BIP66 starts at height 1,251 (src/chainparams.cpp:391) |
| `bad-version@3115: base version below 4 from BIP65Height` | Header fields | Unavailable: BIP65 starts at height 3,464,751 (src/chainparams.cpp:86) | Unavailable: BIP65 starts at height 1,351 (src/chainparams.cpp:390) |
| `bad-txns-nonfinal@3141` | Time and finality | Case `nonfinal-height-coinbase` | Case `nonfinal-height-coinbase` |
| `bad-cb-height@3151: scriptSig shorter than the height push` | BIP30 and BIP34 | Unavailable: BIP34 starts at height 1,034,383 (src/chainparams.cpp:84) | Unavailable: BIP34 starts at height 100,000,000 (src/chainparams.cpp:388) |
| `bad-cb-height@3151: scriptSig without the height push as its prefix` | BIP30 and BIP34 | Unavailable: BIP34 starts at height 1,034,383 (src/chainparams.cpp:84) | Unavailable: BIP34 starts at height 100,000,000 (src/chainparams.cpp:388) |
| `unexpected-witness@3187` | Witness data | Case `witness` | Case `witness` |
| `bad-blk-weight@3199` | Sizes | Unavailable: without witness data the weight is 4 times the base size, which CheckBlock bounds by 1,000,000 (src/validation.cpp:2972-2973). Witness data gives unexpected-witness first (lines 3184-3187 before 3198-3199), because SegWit is not active | Unavailable: without witness data the weight is 4 times the base size, which CheckBlock bounds by 1,000,000 (src/validation.cpp:2972-2973). Witness data gives unexpected-witness first (lines 3184-3187 before 3198-3199), because SegWit is not active |
| `bad-txns-BIP30@1886` | BIP30 and BIP34 | Case `bip30` | Case `bip30` |
| `bad-txns-inputs-missingorspent@1946` | Block structure and order, Coins and inputs | Case `missing-coin` | Case `missing-coin` |
| `bad-blk-sigops@1969` | Signature operations | Case `sigops-p2sh` | Case `sigops-p2sh` |
| `bad-cb-amount@2001` | Subsidy and coinbase amount | Case `cb-amount` | Case `cb-amount` |
| `bad-txns-premature-spend-of-coinbase@1436` | Coins and inputs | Case `premature-spend` | Case `premature-spend` |
| `bad-txns-inputvalues-outofrange@1443: sum of the inputs outside MoneyRange` | Coins and inputs | Unavailable: each made coin holds 1 DOGE (scripts/made_chain.py). A coin of the candidate's coinbase is immature, and CheckTxInputs rejects its spend (src/validation.cpp:1433-1436) before it adds the value (lines 1441-1443). Any other coin of the candidate holds at most the made coins that it spends, far below MAX_MONEY (src/amount.h:32) | Unavailable: each coin that a candidate can spend is a coinbase coin below depth 60 (src/chainparams.cpp:423), or comes from a spend of one. CheckTxInputs rejects such a spend at src/validation.cpp:1433-1436, before this test |
| `bad-txns-in-belowout@1448` | Coins and inputs | Case `in-belowout` | Unavailable: each coin that a candidate can spend is a coinbase coin below depth 60 (src/chainparams.cpp:423), or comes from a spend of one. CheckTxInputs rejects such a spend at src/validation.cpp:1433-1436, before this test |
| `non-mandatory-script-verify-flag@1503` | Scripts | Unavailable: the block flags are P2SH alone below the BIP66 and BIP65 heights (src/validation.cpp:1892-1904). The retry of lines 1493-1503 needs a flag of STANDARD_NOT_MANDATORY_VERIFY_FLAGS, so it never runs | Unavailable: the block flags are P2SH alone below the BIP66 and BIP65 heights (src/validation.cpp:1892-1904). The retry of lines 1493-1503 needs a flag of STANDARD_NOT_MANDATORY_VERIFY_FLAGS, so it never runs |
| `mandatory-script-verify-flag-failed@1512` | Scripts | Case `script-op-return` | Unavailable: each coin that a candidate can spend is a coinbase coin below depth 60 (src/chainparams.cpp:423), or comes from a spend of one. CheckTxInputs rejects such a spend at src/validation.cpp:1433-1436, before this test |
| `duplicate@3220` | Header index | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) |
| `bad-prevblk@3231` | Header index | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) |
| `bad-prevblk@3234` | Header index | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) |
| `bad-prevblk@3253` | Header index | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) | Unavailable: the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433) |
| `bad-witness-nonce-size@3173` | Witness data | Unavailable: these checks run only when SegWit is ACTIVE (src/validation.cpp:3164). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains | Unavailable: these checks run only when SegWit is ACTIVE (src/validation.cpp:3164). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains |
| `bad-witness-merkle-match@3177` | Witness data | Unavailable: these checks run only when SegWit is ACTIVE (src/validation.cpp:3164). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains | Unavailable: these checks run only when SegWit is ACTIVE (src/validation.cpp:3164). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains |
| `(empty reason)@1420` | Coins and inputs | Unavailable: ConnectBlock makes the same test first, and rejects with bad-txns-inputs-missingorspent (src/validation.cpp:1419-1420 and 1944-1946) | Unavailable: ConnectBlock makes the same test first, and rejects with bad-txns-inputs-missingorspent (src/validation.cpp:1419-1420 and 1944-1946) |
| `bad-txns-nonfinal@1958` | Time and finality | Unavailable: without LOCKTIME_VERIFY_SEQUENCE the sequence locks constrain nothing (src/validation.cpp:322-331). ConnectBlock sets it only for an active CSV state (lines 1905-1911). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains | Unavailable: without LOCKTIME_VERIFY_SEQUENCE the sequence locks constrain nothing (src/validation.cpp:322-331). ConnectBlock sets it only for an active CSV state (lines 1905-1911). A deployment changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains |
| `(empty reason)@2004` | Scripts | Unavailable: it follows a queued script check (src/validation.cpp:2003-2004). The node runs with -par=1, so it has no check thread (src/init.cpp:975-979), the queue is null (src/validation.cpp:1924), and CheckInputs runs each check itself (line 1492) | Unavailable: it follows a queued script check (src/validation.cpp:2003-2004). The node runs with -par=1, so it has no check thread (src/init.cpp:975-979), the queue is null (src/validation.cpp:1924), and CheckInputs runs each check itself (line 1492) |
| `bad-txns-fee-negative@1454` | Coins and inputs | Unavailable: line 1447 returns first when the inputs are below the outputs, so the fee of line 1452 is never negative (src/validation.cpp:1447-1454) | Unavailable: line 1447 returns first when the inputs are below the outputs, so the fee of line 1452 is never negative (src/validation.cpp:1447-1454) |
| `bad-txns-fee-outofrange@1457` | Coins and inputs | Unavailable: the fee is at most the sum of the inputs, which line 1442 bounds by MAX_MONEY, and it is not negative (src/validation.cpp:1441-1457) | Unavailable: the fee is at most the sum of the inputs, which line 1442 bounds by MAX_MONEY, and it is not negative (src/validation.cpp:1441-1457) |
| `bad-txns-premature-spend-of-coinbase@1436 at depth 239 and 240` | Coins and inputs | Unavailable: the maturity of 240 applies to coins from height 145,000 (src/chainparams.cpp:127 and 131) | Unavailable: the regtest maturity is 60 (src/chainparams.cpp:423) |
| `bad-cb-amount@2001 at the heights on each side of 145,000 and 600,000` | Subsidy and coinbase amount | Unavailable: the subsidy changes at those heights (src/chainparams.cpp:127-128, src/dogecoin.cpp:129-148), and the chains end below them | Unavailable: the subsidy changes at those heights (src/chainparams.cpp:127-128, src/dogecoin.cpp:129-148), and the chains end below them |
| `bad-txns-BIP30@1886 under the ancestor BIP34Hash` | BIP30 and BIP34 | Unavailable: the skip needs the ancestor at the BIP34 height (src/validation.cpp:1869-1879), above the end of the chain | Unavailable: the skip needs the ancestor at the BIP34 height (src/validation.cpp:1869-1879), above the end of the chain |
| `the sites of ConnectBlock and ContextualCheckBlockHeader on a supplied state` | Supplied state | Unavailable: TestBlockValidity judges a candidate on the node's own tip and coins (src/validation.cpp:3412-3419), so no request supplies a chain or a coin set | Unavailable: TestBlockValidity judges a candidate on the node's own tip and coins (src/validation.cpp:3412-3419), so no request supplies a chain or a coin set |

Some sites also have a control that each chain accepts.
The controls are a block of exactly 1,000,000 base bytes and a block of 20,000 legacy operations.
On regtest, a coinbase of exactly the subsidy is a third.
The run sends 67 blocks to the nodes: the candidates and the controls.

The script fails when a required candidate, a candidate of the table or a control is missing, or when an answer differs from Core's text.
It also fails when a node does not accept its chain.
It writes `build/campaign/node-replay/report.json`, and a run takes about five seconds.

The run has one deadline, 600 seconds by default (`--seconds`).
Each call to a node gets at most the time left, and no call or program starts after the deadline.
A call runs on the script's own thread over one socket, which closes on every exit.
Before each connect, send and receive, the socket gets the time left as its timeout.
So a call ends at its end time, even while its response still arrives.

The cleanup of a node also runs after the deadline, with its own end time of five seconds.
It kills the node at that time, whether or not the node answered the stop call.
A run that ends after its deadline fails.
SIGINT, SIGTERM and SIGHUP kill the process group of each running program and stop each node, and the run fails.

`scripts/test_campaign_node_blocks.py` checks the chains, the candidates, the table, each changed report and each malformed program response, without a node.
A stand-in node that answers slowly, and one that stalls and ignores SIGTERM, must each end the replay within the deadline and the cleanup bound.
So must a stand-in that sends a response one byte at a time, to a proposal or to the stop call.
So must one that sends the headers at once and the body one byte at a time.
No worker thread or socket of a call may remain, and a call must work while no thread may start.

Each unit of the inventory removed in turn must fail the table check and the docs check.
SIGINT during a program must stop the stand-in node, the program and its helper.
CI runs it.

#### Labels

`campaign.py triage` gives the label of the failure, or `undetermined`, and stores it in `triage.label`:

- `harness-fault` follows from B1 alone, when its last outcome is `carrier-dependent`.
- Every other label needs a derivation: a JSON file that a person wrote from Core's text.

A derivation has `label`, `author`, `citations` and `expected`.
`expected` gives `valid`, `reject_reason`, `dos` and `reject_code` of one block, and `request` and `block` give its position (by default 0 and -1).
Each citation has the form `src/<file>:<line>` or `harness/core/<file>:<line>`.
The tool refuses a derivation that the stored evidence contradicts:

| Label | The stored evidence must show |
| --- | --- |
| `generator-fault` | Both programs give the derived result, and the plan expects another one |
| `dogelib-model`, `dogelib-adapter` | The harness gives the derived result, the oracle does not, and B1 is `carrier-independent` |
| `core-candidate` | The harness does not give the derived result, and B1 is `carrier-independent` |
| `core-outside-model` | The text of its entry of the known behaviours, in `known_behaviour` |
| `harness-fault` | The harness does not give the derived result, the oracle does, and a citation names a line of the harness |

A failure whose requests carry no coin set needs no B1.
The choice between `dogelib-model` and `dogelib-adapter` is the person's, and the derivation records it.

#### The triage self-test

```bash
scripts/build_core_harness.sh --trap-overflow --planted-set-fault <dogecoin-git-clone> build/core-harness
python3 -I scripts/test_campaign_triage.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap build/core-harness/core-signer
```

`--planted-set-fault` builds `core-oracle-planted-set` ([the planted set-fault build](core-harness.md#the-planted-set-fault-build)).
Its map of the coin set loses the coinbase flag of each entry, and `CCoinsViewDB` does not.

The self-test runs the directed cases of the CI seed with that build.
It requires a candidate on the Core side at `bad-txns-premature-spend-of-coinbase` (line 1436), reduces the first one, and replays the reduced failure.
B1 on the reduced failure must be `carrier-dependent`.
With `db` the candidate must agree with the oracle, and with both forms of the map it must not.
The label must be `harness-fault`.

The self-test also checks the outcomes that are not a pass:

- B1 with the trap build on the planted failure is `not-comparable`.
- B1 with a carrier that exits with status 3 is `error`, and the label stays `undetermined`.
- The same requests with the trap build's own responses are `carrier-independent`, and both version-bits states agree with Core's text.
- A harness that reports another CSV state makes the outcome `carrier-dependent`.
- A harness that reports no version-bits state, or a state of another height, makes the outcome `error`.
- A request without the map with a file is `not-comparable`.
- B1 after the deadline starts no child and records nothing.
- B1 on a `block.header_sequence` request is `not-comparable`.

It checks that the tool has the six labels of section 6.5.
Each label has a case that the tool accepts and one that it refuses.

B3 must count the pin build only for the commit of the pin, and never a planted build, on stated outputs of `git ls-remote`.
A stand-in git that starts a helper and waits must end with its helper at the deadline.
The mutant K2 of section 10 then gives a failure on the Lean side.
Its case spends a coinbase coin at depth 239 from height 145,000.
That failure must reproduce at the pin and on the build of the pin's commit, and B3 must refuse it for another commit.

In CI the self-test shares the ten minutes of the rejection search.
On the development machine the CI step took 230 seconds with it, against 217 seconds before it, and the self-test took 12 seconds.

### Regression fixtures

[`tests/script/campaign/`](../tests/script/campaign/README.md) keeps each understood counterexample of the campaign as a fixture ([design record 0009, section 10](design/0009-bug-finding-campaign.md#10-regression-and-proof-follow-up)).
The fixtures reuse the format of `tests/oracle`: `script.verify_legacy` requests, and the expected response on the same line of another file.
`expected.jsonl` gives the baseline response. `expected-faulty.jsonl` and `expected-corrected.jsonl` give the responses of `proposal-replay` for each variant, with `--active`.

The README of the directory records the property, the plan, the run, both revisions, the reduction and the source of each expected value.
`lake test` checks the expected values, and `scripts/compare_core.py` sends the requests to both programs as the set `Script campaign fixtures`.
A person reviews a candidate before it becomes a fixture.
A candidate that can be a vulnerability becomes a fixture only after its report is resolved ([section 9.4](design/0009-bug-finding-campaign.md#94-a-real-finding)).

## Recorded campaign results

At seed `20261108`, the default campaign compares 1,897 requests with Core at `e0a1c15`, with zero in all six outcome classes.
The optional signed-digest group compares 25 requests at the same seed, also with zero in all six classes.
The campaign self-test also checks M1 to M6 with semantic triggers and fixed budgets, signer determinism, refusal replay and malformed-response replay.
`scripts/test_campaign.py` checks process wrappers for all six classes and replay of each saved class.
It also checks malformed output, missing responses, wrong identifiers, batch-only failures and an exhausted budget.

At seed `20261108`, the generated campaign completes 3,000 cases with 9,408 assessed Q6 requests and zero disagreements or process failures.
It records 2,930 passes, 67 known behaviours and 3 unsupported cases. The unsupported cases are labelled Q6.
The known counts are 38 fixed-digest cases and 29 early recoveries with CLTV disabled.

The 2,043 generated plans cover both branches, all eleven selected hash-type bytes, input positions 0 to 3 and output counts 0 to 5.
They reach Q1 to Q5 and Q7, both mutation modes and every operator in the field table.
The field boundaries move the signed input in all six directions among positions 0 to 2. Under SINGLE, with and without ANYONECANPAY, they change an output before and an output after the signed input.

The self-test passes 40 cases. Each mutant is detected within 3,000 cases and 120 seconds, with a three-second invocation timeout.

`campaign.py reduce` reduces the plan of a saved generated or proposal failure, in the order of design record 0009, section 7.4.
After each mutant detection, the self-test reduces the saved failure through the same wrapper.
Each of the six reductions ends with the label `minimal`, after 14 to 25 candidates.
Each keeps the property, class and failing side, keeps the mutant's trigger in its requests, and reproduces on replay.

Each reduced plan also keeps the P2SH flag and a selector of its branch's truth value.
A planted Core fault that flips the verdict of spends with a hash type `0x82` signature is detected and reduced three times.
Each reduced plan keeps a `0x82` signature, and the unmodified harness accepts its spend, so the template runs.
These results test the reducer and the campaign, and they add no theorem.

`run --campaign proposal` compares `dogelib-oracle` with the test executable `proposal-replay` on the search space of section 8.1.
It is a self-test of the campaign, not a comparison with Core.
Against the active faulty rule of `ExampleFaultyLocktime`, the first 5,840 cases give 16 violations of `RestrictsAcceptance`.
All 16 have three instructions, such as `51 00 b3`, and the 720 cases of one or two instructions give none.
The reducer takes `51 52 b3 51 87`, at lock time 2 and sequence `0xfffffffe`, to `51 00 b3` at lock time 0 and sequence 0, with the label `minimal`.

Against the active corrected rule, all 374,480 cases give no violation, as `corrected_restrictsAcceptance` requires.
A response without a Script verdict is a failure, so a stand-in replay that answers with errors fails the search.
Every case of this space is supported, so an `unsupported` result also makes the search exit with status 1.

### Production replay results

`scripts/test_campaign_production.py` runs the exit check of design record 0009, stage 4, with the planted harness fault M3.
The generated campaign at seed `20261108` detects M3 at case 1,907 as a Q3 `verdict` failure on the Core side.
The reducer reduces it with the label `minimal` to one input, no outputs, lock time 500,000,000 and flags 513.

The unchanged harness at `e0a1c15` does not reproduce it at L1.
L3 adds one zero-value output, because Core rejects a transaction without outputs.
The node at `e0a1c15` then rejects the re-signed spend with `UNSATISFIED_LOCKTIME` in its mempool and in a block.
The planted harness accepts the same bytes.
The classification is `harness-fault`.

The same check shows four production verdicts at L3 that agree with their properties.
The node accepts an ordinary 2-of-3 spend (Q1). It rejects an early recovery spend at lock time 1,000 with `UNSATISFIED_LOCKTIME` (Q3).
It rejects a commitment-mode spend whose version changed after signing (Q4).
A high-S signature fails LOW_S in the mempool and passes in a block, so the replay reports the rejection as policy only.

On 2026-11-08, the branch `1.14-maint` of `dogecoin/dogecoin` was at the pin `e0a1c15`, so the upstream check used builds of that commit.
A separate harness build with `--revision` gave the same L1 result for the planted candidate, and the same L3 result with `--target upstream`.
It also gave the same responses as the pin harness to all 2,046 requests of 500 generated cases.

After funding, the tip is at height 1,353, and L3 compares only spends that are final in the next block, height 1,354.
A valid recovery spend (Q2) is never final there, because the template's operand is height 1,000,000.
The generator's acceptance cases use lock time 1,000,000 with a nonfinal sequence, so most generated Q1, Q4 and Q5 cases are not final either.
For these spends the node reports `non-final`, and the replay labels the case `not-comparable`.
With the L1 part of design record 0009, stage 4, `scripts/test_campaign.py` passes 47 cases.
These results test the replay procedure, and they add no theorem.

### Regression fixture results

[`tests/script/campaign/`](../tests/script/campaign/README.md) keeps the two understood counterexamples of the campaign, as design record 0009, section 10, requires.
Both come from planted faults. The campaign of design record 0009 found no fault in Core or in DogeLib.

- `proposal-faulty-locktime-5100b3`: the stage 3 search finds `51 00 b3` at lock time 2 and sequence `0xfffffffe`. The faulty rule of `ExampleFaultyLocktime` accepts it, and the baseline rejects it with `EVAL_FALSE`.
- `harness-fault-m3-locktime-500000000`: the reduced M3 candidate of stage 4, labelled `harness-fault`. The baseline rejects it with `UNSATISFIED_LOCKTIME`.

Each expected value comes from its property and a hand check against pinned `interpreter.cpp`, which the fixture README cites by line.
`lake test` checks `verifyLegacySpend` and both revised variants against these values.
`scripts/compare_core.py` compares the oracle with the Core harness on the same requests, as the set `Script campaign fixtures`.
The two checks together require the Core harness to give the baseline values.
The known behaviours of design record 0009, section 7.5, get no fixture, because no property of section 11 has them as a counterexample.

The `core` workflow runs the generated campaign at the reviewed seed `20261108` with 3,000 cases.
On the development machine, that run took 8.7 seconds, with the counts above.
The regtest replay of design record 0009, stage 4, stays a local gate.
Its node build took 3 minutes and 51 seconds with 8 jobs, and it downloads Boost 1.70.0.
These checks are finite regression evidence, and they add no theorem.

### Rejection search results

Stage 6 of [design record 0013](design/0013-rejection-paths.md) records one run of the [rejection search](#the-rejection-search) with the fresh seed 2066420930, outside CI.
It completed 119,853 cases on the short range and range D in 2.8 hours, at nice level 19 on one core.
It had no candidate, so it has no finding.

Fresh seeds found three faults of the search's own driver before this run, which [#228](https://github.com/dghelm/DogeLib/pull/228) to [#230](https://github.com/dghelm/DogeLib/pull/230) fixed.
The search found no disagreement between Core and DogeLib on the cases that it sent.
The exclusions were 0 percent of the cases.
[comparison-evidence.md](comparison-evidence.md#the-recorded-rejection-search) gives the revisions, the hashes, the command and the counts of each class.

The coverage build measured the CI seed and the seed 528426420 together.
The cases executed 298 of the 356 lines of the nine functions of section 3.2, and each of its 40 reject sites.
58 lines of these functions ran in no case, and the evidence record lists each with its reason.
No fixture was added, because the run had no finding.

These counts have limits:

- The search compares the two programs on the cases that it sends, and nothing about other blocks.
- A case with `check_pow` false skips the proof-of-work test of line 2933 in both programs. The CI run has 224 such cases of 373, and the recorded run has 115,625 of 119,853. The recorded run on the nine ranges of stage 2 did not record these counts. [The evidence record](comparison-evidence.md#cases-with-check_pow-false) gives the counts of each operation, and of each group of the negative corpus.
- The seeds are the blocks of section 4 and the derived states of short and D. The run tests no other mainnet block.
- A line that gcov counts ran in at least one case. The count does not say that a case tested the rule of that line.
- The search adds no theorem.
