# AGENTS.md

Instructions for an AI agent that changes this repository. Humans follow the same rules.

[CONTRIBUTING.md](CONTRIBUTING.md) sets the rules for the work itself: sources, theorem statements, trust, evidence, and pull requests. Read it before you start. This file says how to do that work: where to work, what to read, which files to update, and what to report.

EthLib is the model project. Where EthLib and btc-verified differ in structure, policy or style, follow EthLib. Use btc-verified as a source of components to adapt, not as a pattern for the repository.

## Start here

Read [CONTRIBUTING.md](CONTRIBUTING.md) and [WRITING.md](WRITING.md) before changing files.
Use [COVERAGE.md](COVERAGE.md) for implemented evidence and [ROADMAP.md](ROADMAP.md) for work order.
Work on one branch with one purpose under the [branch rules](#branches-and-shared-files), or in an optional [lane worktree](docs/agents.md) when several agents run at once.
Run the affected [checks](#checks), report commands, revisions and results, and mark every other gate as not run.
Every pull request needs an [independent review](#pull-requests) before merge, with the verdict and findings recorded.
Implementation approval does not authorize a merge.

Read the [maintainer-only list](#changes-that-need-a-maintainer) before settling a contract or merging a pull request.

## Read first

| Document | Read it for |
| --- | --- |
| [CONTRIBUTING.md](CONTRIBUTING.md) | The contribution and review policy. Binding. |
| [WRITING.md](WRITING.md) | The writing standard for all prose. Binding. |
| [ROADMAP.md](ROADMAP.md) | The current milestone, work order, and open decisions |
| [ARCHITECTURE.md](ARCHITECTURE.md) | Library targets, dependency direction, and module layout |
| [SOURCES.md](SOURCES.md) | Pinned upstream revisions and operation-to-source mappings |
| [COVERAGE.md](COVERAGE.md) | What is defined, proved, compared, and refined, per operation |
| [SOUNDNESS.md](SOUNDNESS.md) | What the proofs establish and what a user trusts, gap by gap |
| [docs/in-practice.md](docs/in-practice.md) | Worked examples of security work and of vetting a proposed revision |
| [docs/design/](docs/design/) | Frozen design records. Background, not current status. |

Before you cite or copy from a clone of EthLib or btc-verified, check out the commit that [SOURCES.md](SOURCES.md) pins.
A clone's working tree can be at a different commit.
[docs/agents.md](docs/agents.md#local-reference-clones) gives the local clone paths on the maintainer's machine.

## Document roles

[COVERAGE.md](COVERAGE.md) summarizes evidence per operation, and `docs/coverage/` holds the full per-area detail.
[SOUNDNESS.md](SOUNDNESS.md) explains the assumptions and meaning of the claims.
[ROADMAP.md](ROADMAP.md) records completed milestones and next work.
[README.md](README.md) gives a short overview, and [BUILDING.md](BUILDING.md) gives the check commands.

## Work as a specialist

Take the role of the specialist the task needs, and hold the work to that specialist's standard. Every specialist here also knows Lean 4. For example, a codec needs a serialization engineer who knows Dogecoin Core's stream classes. Signature hashing needs a consensus engineer for Bitcoin-family protocols. A refinement proof needs a verification engineer, and Rust extraction needs an engineer who knows the subset of Rust that Aeneas supports.

## Branches and shared files

These rules apply to every branch, with or without a lane:

1. Keep one purpose per branch.
   If you find a second problem, track it as [deferred work](CONTRIBUTING.md#deferred-work) and leave it.
2. Rebase onto `main` before review.
   Do not merge `main` into a branch.
3. Edit shared registries additively.
   [COVERAGE.md](COVERAGE.md), [SOURCES.md](SOURCES.md), and the library root import file are conflict points.
   Add rows in sorted position.
   Do not reorder, reflow, or reformat rows that another branch owns.
4. Only one branch at a time changes a pin in [SOURCES.md](SOURCES.md), the toolchain, or the trust policy in [SOUNDNESS.md](SOUNDNESS.md).
   That branch says so in its pull request.
5. Do not leave a build or another long-running process running after your session ends.
   On a shared machine, limit the CPUs of each heavy build ([BUILDING.md](BUILDING.md#shared-machines)).

## Lanes

A *lane* is one branch in its own git worktree, with a `STATUS.md` file and a `.lane/` scratch directory.
Lanes let several agents work on one machine at once.
Lanes are optional. An outside contributor can use an ordinary branch and pull request.
[docs/agents.md](docs/agents.md) describes the lane layout, the `scripts/lane` tool and the additional rules for lanes.

## Checks

Report only the checks you ran, with the exact command, revision, and result ([CONTRIBUTING.md](CONTRIBUTING.md#checks)). Mark every other gate as not run.

| Gate ([CONTRIBUTING.md](CONTRIBUTING.md#checks)) | Command | Exists | In CI |
| --- | --- | --- | --- |
| Build | `lake build --wfail` | Yes | `ci` / `lean` |
| Refinement | `lake -d Refinement build --wfail`: the Aeneas model of the Rust reader agrees with `decodeBounded` on every Rust-representable slice | Yes. The root Build gate also checks the packed codec refinements. | `ci` / `lean` |
| Declaration check | `lake exe check-decls` | Yes | `ci` / `lean` |
| Test declaration check | `lake exe check-decls --scope ProposalExamples ProposalExamples ProposalExamples.Proofs ProposalExamples.Exports`: the same check on the test-only library of the two examples of the proposal framework, which the production check does not import | Yes | `ci` / `lean` |
| Import boundaries | `lake env lean --run scripts/CheckRefinementImports.lean`: no baseline library imports the refinement dependencies, `DogeLib.Proposals` or the test-only `ProposalExamples`, and no proposal library imports the refinement dependencies or `ProposalExamples`. The proposal libraries are `Proposals`, `ProposalProofs` and `ProposalExports`. The specification, `Exports` and `ProposalExports` import no proof module | Yes | `ci` / `lean` |
| Import boundary self-test | `bash scripts/test_import_boundaries.sh`: a planted baseline module that imports `DogeLib.Proposals` fails the import check, and so does one that imports `DogeLib.Proposals.Exports` or a proof module. A planted proposal module that imports `ProposalExamples` fails it too | Yes | `ci` / `lean` |
| Rust known answers | `cargo +nightly-2026-09-17 test --locked --manifest-path Refinement/Rust/Cargo.toml --jobs 4` | Yes | `ci` / `rust` |
| Rust extraction freshness | `Refinement/Rust/regenerate.sh --check` | Yes, after `Refinement/Rust/setup-tools.sh` | `ci` / `rust` |
| Declaration check self-test | `bash scripts/test_check_decls.sh` | Yes | `ci` / `lean` |
| Kernel replay | `REPLAY_JOBS=2 bash scripts/replay.sh && REPLAY_JOBS=2 bash scripts/replay.sh tests/ProposalExamples`: run it after `lake build --wfail`. The kernel must reject a planted unchecked theorem, and the planted module of Lean issue 16730, which stores a changed inductive type. Then every module of `DogeLib`, the root `DogeLib.lean` and each file under `DogeLib/`, replays in its own process, with a budget of 300 seconds. Each constant that the module stores must equal the constant in the replayed environment. The second run does the same for the test-only `ProposalExamples`, the root `tests/ProposalExamples.lean` and each file under `tests/ProposalExamples/`. `Refinement/` is not replayed | Yes | `replay` / `leanchecker`, on pushes to `main` and weekly |
| Kernel replay self-test | `bash scripts/test_replay.sh`: on small planted libraries, the replay selects the root, a parent module and its leaf. An unchecked theorem in the root or on the `namespace` line of the parent fails it. So does a module without an `.olean` file. The forged pair of Lean issue 16730 fails it through the module that stores the changed inductive type, and so does the inductive type of Lean issue 16688 that its own `all` field does not list | Yes | `ci` / `lean` |
| Lean command check | `python3 -I scripts/check_lean_commands.py`: a review aid, not a proof that no code runs at build time. In `DogeLib`, `ProposalExamples` and `Refinement/Refinement` it reports each listed command, such as `run_cmd`, `elab`, `macro` and `initialize`, and each word that starts with `builtin_`. It also reports each listed registration attribute and each listed name that writes the environment or a private part of Lean. A file with findings needs an entry of `scripts/check_lean_commands_allowlist.txt`, which pins the whole file by its SHA-256 and its number of findings, with a reason. An unused entry fails | Yes | `ci` / `tools` |
| Lean command check self-test | `python3 -I scripts/test_check_lean_commands.py`: each planted command, name and registration attribute fails the check, including an `attribute [...]` command, an attribute across lines, a macro that expands to `run_cmd` and a `builtin_simproc`. The same text in a comment or a string does not. Any edit to a pinned file fails its entry, including a continuation of its initializer in the first column. The planted forged module fails | Yes | `ci` / `tools` |
| Source and coverage review | Manual review of SOURCES.md and COVERAGE.md | Manual | No |
| Conformance | `lake test`: known answers through the compiled code | Yes, for the operations that [COVERAGE.md](COVERAGE.md) gives a `lake test` comparison | `ci` / `lean` |
| Pinned vectors | `(cd tests/cryptography/secp256k1 && sha256sum -c SHA256SUMS) && (cd tests/cryptography/ripemd160 && sha256sum -c SHA256SUMS) && (cd tests/cryptography/sha1/cavp && sha256sum -c SHA256SUMS) && (cd tests/cryptography/sha256/cavp && sha256sum -c SHA256SUMS) && (cd tests/transaction/sighash && sha256sum -c SHA256SUMS) && (cd tests/transaction/corpus && sha256sum -c SHA256SUMS) && (cd tests/work/mainnet-genesis-headers && sha256sum -c SHA256SUMS) && (cd tests/work/mainnet-headers && sha256sum -c SHA256SUMS) && (cd tests/block && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-auxpow-activation-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-600000-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-bip65-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-bip66-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-auxpow-activation-full-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-bip65-full-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-bip66-full-headers && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-subsidy-prev-hashes && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/A && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/B && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/C && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/D && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/E1 && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/E2 && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/F && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/ranges/H && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/rule-changes && sha256sum -c SHA256SUMS) && (cd tests/block/mainnet-blocks/version-bits-headers && sha256sum -c SHA256SUMS) && (cd tests/block/regtest-header-sequences && sha256sum -c SHA256SUMS) && (cd tests/conformance && sha256sum -c SHA256SUMS) && (cd tests/proposals/impact/runs && sha256sum -c SHA256SUMS) && (cd tests/script/campaign && sha256sum -c SHA256SUMS) && (cd tests/script/corpus && sha256sum -c SHA256SUMS) && (cd tests/script/signed-spends && sha256sum -c SHA256SUMS)` | Yes | `ci` / `tools` |
| Soundness review | Manual review of SOUNDNESS.md | Manual | No |
| Writing | `uv run --no-project --python 3.12 python scripts/check_writing.py --base main` | Yes. Its findings are advice and never fail the check. | `writing`, as annotations |
| Oracle | `bash scripts/test_oracle.sh`: checks JSONL, hash, header, Merkle and Script fixtures, adapter limits, Core's `sighash.json`, base-mode corpus records and both witness operations | Yes | `ci` / `lean` |
| Proposal oracle | `lake build dogelib-oracle dogelib-proposal-oracle proposal-test-oracle && python3 -I scripts/test_proposal_oracle.py .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle .lake/build/bin/proposal-test-oracle`: design record 0011, stage 6, exit condition 2. `proposal-test-oracle` is the test build, whose argument `revision` also names the two examples of the framework. Without the argument `revision`, both proposal executables write the bytes of `dogelib-oracle` on every `block.validate` request of the full comparison. They also write them on the same requests with `blocks_file`, and on 33 of them with their coins in a `coins_file`. With `--snapshot-request`, `dogelib-proposal-oracle` writes them on a range request from a snapshot, such as the short range of `scripts/impact_run.py`. Both also write those bytes on the `block.contextual_check_body` requests of the comparison, where a revision without an activation height gives the baseline verdict. `dogelib-oracle` refuses the argument. With no activation height, each `revised` object of the four named revisions of the test build equals the baseline record. Eleven made blocks give their hand-derived `revised` objects. Three of them are for the sequence locks of `RelativeLockTime`. They are a lock that is met, one that is one block short, and a result outside the model. `dogelib-proposal-oracle` refuses each example, and writes the bytes of the test build on every request that names `RelativeLockTime`. With `--mainnet-blocks build/mainnet-blocks` it adds the replay of mainnet to height 10,000 through `dogelib-proposal-oracle`, which takes each program several minutes | Yes | `ci` / `lean` |
| Core comparison | `scripts/build_core_harness.sh --trap-overflow <dogecoin-git-clone> build/core-harness && python3 -I scripts/compare_core.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: Dogecoin Core's code and the oracle on the same requests ([docs/core-harness.md](docs/core-harness.md#the-core-harness)) | Yes. The harness build needs libevent and downloads Boost 1.70.0 | `core` / `compare` |
| Rust CompactSize comparison | `cargo +nightly-2026-09-17 build --locked --manifest-path Refinement/Rust/Cargo.toml --example compactsize_oracle --jobs 4 && scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness && python3 -I scripts/compare_core.py --rust-compactsize Refinement/Rust/target/debug/examples/compactsize_oracle .lake/build/bin/dogelib-oracle build/core-harness/core-oracle` | Yes, after the oracle build | `core` / `compare` |
| Signed-spend regeneration | `python3 -I scripts/check_signed_spends.py build/core-harness/core-signer` | Yes, after the harness build | `core` / `compare` |
| Campaign self-test | `python3 -I scripts/test_campaign.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle` | Yes, after the oracle, `proposal-replay` and harness build | No |
| Campaign existing requests | `python3 -I scripts/campaign.py run --seed 20261108 --cases 10000 --seconds 600 --output build/campaign/check .lake/build/bin/dogelib-oracle build/core-harness/core-oracle` | Yes, after the oracle and harness build | No |
| Campaign generated requests | `python3 -I scripts/campaign.py run --campaign generated --signer build/core-harness/core-signer --seed 20261108 --cases 3000 --seconds 600 --batch-size 64 --output build/campaign/generated .lake/build/bin/dogelib-oracle build/core-harness/core-oracle` | Yes, after the oracle and harness build | `core` / `compare` |
| Campaign proposal search | `python3 -I scripts/campaign.py run --campaign proposal --variant corrected --seed 0 --cases 374480 --output build/campaign/proposal .lake/build/bin/dogelib-oracle .lake/build/bin/proposal-replay`: the corrected rule of `ExampleFaultyLocktime` has no violation of `RestrictsAcceptance` among all 374,480 cases (37,448 scripts in 10 contexts) of the planted-fault search. Any `unsupported` result also fails the gate, because flags 0 make every case supported | Yes, after the oracle and `proposal-replay` build | No |
| Rejection search | `python3 -I scripts/campaign.py run --campaign rejection --signer build/core-harness/core-signer --seed 20261130 --cases 3000 --seconds 600 --batch-size 64 --output build/campaign/rejection .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap`: design record 0013, stage 1. The oracle and the trap build of the harness get the directed and the free cases of the block mutations. `core-signer` signs the made spends. Each site of eight functions must have a directed case that both programs reject with the reason, score and code of the record. The functions are `CheckTransaction`, `CheckBlockHeader`, `CheckBlock`, `ContextualCheckBlockHeader`, `ContextualCheckBlock`, `ConnectBlock`, `CheckTxInputs` and `CheckInputs`. So must each condition of a site that tests more than one, if a request reaches it alone. No case may end at a site outside the scope, the exclusions must stay under 2 percent, and the run must have no candidate. Each rejection must name a constructor path of the inventory. `summary.json` holds the report. In CI this gate and its self-test share ten minutes through `DOGELIB_REJECTION_DEADLINE` | Yes, after the oracle and harness build | `core` / `compare` |
| Rejection search self-test | `python3 -I scripts/test_campaign_blocks.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle-trap build/core-harness/core-signer`: the inventory of constructor paths equals the error types of the Lean source, constructor by constructor. The generator keeps each seed's AuxPoW payload unchanged, and drops and counts a block that does not keep it. Each exclusion passes its domain check. A malformed result of Core and an undocumented oracle error are candidates. So is an end of the range where the walk of `ConnectBlock` reaches no sum outside `int64_t`, or cannot establish Core's path. A replay or signing child gets only the time left of the shared deadline. A signal to the command kills the active child. The planted mutants K1 to K4, K8 and K9 are found on the directed cases. Each saved failure keeps its trigger and replays, and no K9 case is an exclusion | Yes, after the oracle and harness build | `core` / `compare` |
| Campaign regtest replay | `python3 -I scripts/test_campaign_production.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle --node build/core-node`: stage 4 of design record 0009 at L1 and L3. The planted harness fault M3 is found, reduced, replayed on a regtest node and labelled a harness fault. Four other spends get their expected node verdicts. Build the node first with `scripts/build_core_node.sh --revision e0a1c157791544e818c901bd9341896965afbf9d <dogecoin-git-clone> build/core-node`. `scripts/test_campaign.py` runs the L1 part | Yes, after the oracle, harness and node build. The node build needs libevent and downloads Boost 1.70.0 | No |
| Subsidy seeds | `python3 -I scripts/compare_subsidy_seeds.py --jobs 8 --output build/subsidy-seeds .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: `block.subsidy` of the oracle and of Core on all 2^28 seeds of the random subsidy, at heights 1 and 100,000 (design record 0010, section 4, exit condition 5). Any disagreement or error fails the gate, and the summary records the largest number of redraws. A run takes about 25 minutes with 8 workers | Yes, after the oracle and harness build | No |
| Subsidy seeds self-test | `python3 -I scripts/test_compare_subsidy_seeds.py .lake/build/bin/dogelib-oracle`: the all-seeds run passes a control. It fails on a changed subsidy, an error response, a nonzero exit status, and the oracle in the place of the harness | Yes, after the oracle build | `core` / `self-test` |
| Version-bits walk | `python3 -I scripts/compare_version_bits_walk.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: `block.version_bits_state` of the oracle and Core's `VersionBitsState` on the real mainnet header chain through the CSV window, at period boundaries (design record 0010, section 4). The script fetches the headers from the maintainer's node and checks their links and the pinned checkpoints. Any disagreement fails the gate | Yes, after the oracle and harness build. The fetch needs the node | No |
| Version-bits walk self-test | `python3 -I scripts/compare_version_bits_walk.py --self-test .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: synthetic non-signalling chains below the CSV start, in the window and after the timeout. The oracle and Core agree, and the states are `DEFINED`, `STARTED` and `FAILED` | Yes, after the oracle and harness build | No |
| Core harness state | `python3 -I scripts/test_core_harness.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: header-sequence requests at the limits of the adjusted time, alone and in one stream with contextual checks. Each response agrees with the oracle, and Core's mock time and time offset are 0 after every kind of exit. A `block.contextual_check_body` request without `force_csv_active`, after a request with it, gets the baseline result | Yes, after the oracle and harness build | `core` / `compare` |
| CSV forced active | `python3 -I scripts/compare_csv_forced.py .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle build/core-harness/core-oracle`: Core at `e0a1c15` with the CSV state forced to `ACTIVE`, against the proposed revision `RelativeLockTime` (design record 0012, section 10.2). The harness argument `force_csv_active` of `block.contextual_check_body` makes Core's own code take the median-time cutoff of BIP 113. The `revised` object of the proposal executable must agree with Core on 37 made blocks with hand-derived verdicts and on 11,018 mainnet blocks. The changed blocks must be the committed candidate list. The same argument of `block.validate` makes Core's own `ConnectBlock` set the CSV flag of BIP 112, in a second run of each block. The `revised` object must agree with the object `forced` of the harness on 36 made blocks with hand-derived verdicts, which must reach `non-mandatory-script-verify-flag` through the opcode. `ConnectBlock` then also runs the sequence locks of BIP 68. The two objects must agree on 61 made blocks with hand-derived results, which must reach `bad-txns-nonfinal` through a sequence lock and each of the three reasons outside the model. 14 of them stand on a made chain from height 0, for the coins at heights 0 and 1 and for a time lock that is one second short. They must agree on each block of mainnet heights 0 to 10,000, in one request (section 10.2, item 1). The comparison must fail on each planted fault. With `--made-only` it needs no downloaded block. This state does not occur on mainnet (`csv_never_lockedIn`), so the gate is not a Core comparison of the baseline | Yes, after the oracle, proposal oracle and harness build, and `python3 -I scripts/fetch_release_blocks.py` | `core` / `csv-forced` |
| Cutoff candidates | `python3 -I scripts/relative_lock_time_candidates.py --check`: the committed list `tests/proposals/relative-lock-time/cutoff-candidates.json` is the list that the script computes from the 11,018 mainnet blocks of `block.contextual_check_body`, without DogeLib code (design record 0012, section 10.3) | Yes, after `python3 -I scripts/fetch_release_blocks.py` | `core` / `csv-forced` |
| Impact tools self-test | `python3 -I scripts/test_impact.py .lake/build/bin/proposal-test-oracle`: made blocks in the form of a range request, each with one planted candidate. The kinds are `0xb9`, `0xb3`, `0xb2`, a sequence lock of BIP 68 and the median-time cutoff of BIP 113. `scripts/impact_candidates.py` lists each block, and the test build changes it from accepted to rejected. The run check of `scripts/impact_run.py` fails without the list. The run check also fails on each planted fault of a response, and on a list that git does not track | Yes, after the build of `proposal-test-oracle` | `core` / `impact` |
| Impact run to 10,000 | `python3 -I scripts/impact_run.py request --range genesis-10000 --fixture build/mainnet-blocks/genesis-10000 --output build/impact/requests/genesis-10000 && python3 -I scripts/impact_candidates.py --range genesis-10000 --request build/impact/requests/genesis-10000/request.json --check && python3 -I scripts/impact_run.py run --range genesis-10000 --request build/impact/requests/genesis-10000/request.json --revision RelativeLockTime --activation 1 --output build/impact/runs/genesis-10000 .lake/build/bin/dogelib-proposal-oracle`: design record 0012, stage 4, exit condition 2. The committed candidate list of heights 0 to 10,000 is the list that the script computes without DogeLib code. With `RelativeLockTime` active from height 1, every changed block is a candidate and every change goes from accepted to rejected. The list is empty, so no block may change | Yes, after the proposal oracle build and `python3 -I scripts/fetch_release_blocks.py` | `core` / `impact` |
| Impact runs, short range | `python3 -I scripts/impact_run.py request --range short --fixture build/mainnet-blocks/genesis-10000 --harness build/core-harness/core-oracle --output build/impact/requests/short && python3 -I scripts/impact_candidates.py --range short --request build/impact/requests/short/request.json --check && python3 -I scripts/impact_run.py run --range short --request build/impact/requests/short/request.json --revision ExampleVersionVerify --activation none --output build/impact/runs/short/vv-none .lake/build/bin/proposal-test-oracle && python3 -I scripts/impact_run.py run --range short --request build/impact/requests/short/request.json --revision ExampleVersionVerify --activation 0 --output build/impact/runs/short/vv-0 .lake/build/bin/proposal-test-oracle && python3 -I scripts/impact_run.py run --range short --request build/impact/requests/short/request.json --revision ExampleFaultyLocktime/corrected --activation none --output build/impact/runs/short/fl-none .lake/build/bin/proposal-test-oracle && python3 -I scripts/impact_run.py run --range short --request build/impact/requests/short/request.json --revision ExampleFaultyLocktime/corrected --activation 0 --output build/impact/runs/short/fl-0 .lake/build/bin/proposal-test-oracle`: design record 0011, stage 6, cases 1 and 2 of section 10.3 for both examples, through the test build `proposal-test-oracle`. The range is heights 9,001 to 10,000, from the snapshot at 9,000 that Core writes. With no activation height each `revised` object agrees with its block record. From height 0 no block changes, because the committed list is empty | Yes, after the oracle, `proposal-test-oracle` and harness build, and `python3 -I scripts/fetch_release_blocks.py` | `core` / `impact` |
| Impact runs on the ranges | `python3 -I scripts/impact_run.py run --range A --request build/impact/requests/A/request.json --revision RelativeLockTime --activation 1 --baseline build/range-runs/A/range-oracle-response.json --output build/impact/runs/A/RelativeLockTime-1 .lake/build/bin/dogelib-proposal-oracle`: design record 0011, stage 6, exit condition 4, and the ranges above 145,000 of design record 0012, section 10.3. The command runs `RelativeLockTime` from height 1 on range A. The ranges are S, A, B, C, D, E1, E2, F and H, each with the request of `impact_run.py request`. The examples of the framework do not run on these ranges. Their recorded runs are history. `--baseline` is a response of `dogelib-oracle` to the same request, which the response without the `revised` objects must equal. Run each on one core at low priority ([recorded runs](docs/comparison-evidence.md#historical-impact-runs)) | Yes, after the oracle and proposal oracle build, the snapshots of the Core pass and the range fixtures | No |
| Impact run to 145,000 | `python3 -I scripts/impact_run.py run --range genesis-145000 --request build/impact/requests/genesis-145000/request.json --revision RelativeLockTime --activation 1 --output build/impact/runs/genesis-145000 .lake/build/bin/dogelib-proposal-oracle`: design record 0012, stage 4, exit condition 3, from the empty set. The request comes from `impact_run.py request --range genesis-145000` with the fixtures of the replay to 145,000. Run it on one core at low priority. It takes more than a day ([recorded run](docs/comparison-evidence.md#historical-impact-runs)) | Yes, after the proposal oracle build and the fixtures of the replay to 145,000 | No |
| Impact run records | `python3 -I scripts/impact_records.py --check && python3 -I scripts/impact_records.py --self-test`: the committed records of the historical impact runs in `tests/proposals/impact/runs/` agree with their index and `SHA256SUMS`. The script states the 51 expected runs without the index, and each record must have its outputs, inputs and recheck with valid hashes. Each record holds the hashes of the inputs and outputs of one run, its counts, its time and its memory. The check fails on each planted fault of the self-test. With `--outputs build/impact` it also checks the saved outputs, which only the maintainer's machine keeps ([recorded runs](docs/comparison-evidence.md#historical-impact-runs)) | Yes | `ci` / `tools` |
| Comparator self-test | `python3 -I scripts/test_compare_core.py .lake/build/bin/dogelib-oracle` | Yes | `core` / `self-test` |
| Writing checker tests | `uv run --no-project --python 3.12 python -m unittest scripts/test_check_writing.py` | Yes | `writing` |
| Script corpus freshness | `python3 -I scripts/convert_script_tests.py --check` | Yes | `ci` / `tools` |
| Script corpus converter tests | `python3 -I scripts/test_convert_script_tests.py` | Yes | `ci` / `tools` |
| Full-header fixture check | `python3 -I scripts/check_full_headers.py` | Yes | `ci` / `tools` |
| Header-sequence regeneration | `python3 -I scripts/generate_header_sequences.py --check` | Yes | `ci` / `tools` |
| Validation report tests | `python3 -I scripts/test_validation_report.py` | Yes | `ci` / `tools` |
| Block fetch tool tests | `python3 -I scripts/test_fetch_blocks.py`: the block checks accept synthetic blocks and the genesis block, and fail on each planted fault. The header acquisition tests require three-source agreement and preserve the output on failure | Yes | `ci` / `tools` |
| Block count tool tests | `python3 -I scripts/test_count_blocks.py`: `scripts/count_blocks.py` gives hand-derived counts of transactions, inputs, outputs and the coin set on synthetic blocks, and a hand-derived estimate from a synthetic sample. It fails on a gap, a changed file and trailing bytes | Yes | `ci` / `tools` |
| Version-bits header fixture | `python3 -I scripts/fetch_version_bits_headers.py --check`: the committed version-bits header runs hash correctly, link within each run, join the committed rule-change blocks, and match the pinned checkpoints that fall in a run | Yes | `ci` / `tools` |
| Rule-change block fixture | `python3 -I scripts/fetch_blocks.py --check tests/block/mainnet-blocks/rule-changes`: the 17 committed mainnet blocks pass the checks of the fetch against their headers, Merkle roots, neighbours and the pinned hashes | Yes | `ci` / `tools` |
| Release block fetch tests | `python3 -I scripts/test_fetch_release_blocks.py`: `scripts/fetch_release_blocks.py` restores a packed fixture of synthetic blocks, and fails on each planted fault | Yes | `ci` / `tools` |
| Mainnet block ranges | `python3 -I scripts/fetch_release_blocks.py && python3 -I scripts/compare_core.py --mainnet-blocks build/mainnet-blocks .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: the first command downloads mainnet blocks 0 to 10,000 and 6,455,302 to 6,456,301 from a GitHub release, about 46 MB, and checks them against the SHA-256 values of `tests/block/mainnet-blocks/release.json`. The second compares `block.check` with both flags on all 11,001 blocks, and `block.contextual_check_body` on all 11,018 blocks (the genesis-to-10000 range, the recent range and the 17 rule-change blocks), using the committed `tests/block/mainnet-blocks/version-bits-headers` for the chains back to each block's version-bits boundary (design record 0010, section 4, exit condition 1). It also replays the genesis-to-10000 range through `block.validate` in one request from the empty coin set: every block must be accepted, and the two programs must agree on each block record, on the digest of each block's coin changes and on the digest and the total value of the whole coin set (section 5, exit condition 1). Each total value must be at most the sum of the subsidies of the heights from 1 to its height, which both programs compute (`chain_issuance_bound`). The oracle takes about 8 minutes for the replay on one core. The next row replays to height 145,000 | Yes, after the oracle and harness build. The download needs a network connection | `core` / `compare` |
| Mainnet replay to 145,000 | `python3 -I scripts/replay_blocks.py --last 145000 --output build/replay-145000 .lake/build/bin/dogelib-oracle build/core-harness/core-oracle build/mainnet-blocks/genesis-10000 build/mainnet-blocks/range-10001-145000`: `block.validate` replays mainnet from the genesis block to height 145,000, the whole random-reward era, in the oracle and in Core (design record 0010, section 5, exit condition 1). Each program gets one request that names a file of the 145,001 blocks through `blocks_file`, with the empty chain and the empty coin set. The script first checks both fixtures and requires a pinned hash for every block. With `--last 145000` it fails if the fixtures end below that height. Every block must be accepted, and the two programs must agree on each block record, on the digest of each block's coin changes and on each digest and each total value of the whole coin set. Each total value must be at most the sum of the subsidies up to its height. Run it on one core at low priority. On a development machine the oracle takes about 17 hours and about 8 GB of memory, and Core takes about 20 minutes ([recorded run](docs/comparison-evidence.md#replay-of-mainnet-to-height-145000)) | Yes, after the oracle and harness build, `python3 -I scripts/fetch_release_blocks.py`, and `python3 -I scripts/fetch_blocks.py --range 10001 145000 --output build/mainnet-blocks/range-10001-145000`. That fetch needs the node and writes about 3 GB | No |
| Replay tool self-test | `python3 -I scripts/test_replay_blocks.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: `scripts/replay_blocks.py` passes on heights 0 to 200, and fails with either program in the place of the other, on a fixture above height 0 and on a changed fixture. Its issuance check fails on a total above the subsidy sum, on unequal subsidies and on a range without the genesis block. Both programs give one result for `blocks_file` and `blocks_hex` on the comparison requests of `block.validate`, and the expected error for each faulty file | Yes, after the oracle and harness build and `python3 -I scripts/fetch_release_blocks.py` | `core` / `compare` |
| Snapshot range, short form | `python3 -I scripts/snapshot_range.py --start 9000 --end 10000 --output build/snapshot-range/short .lake/build/bin/dogelib-oracle build/core-harness/core-oracle build/mainnet-blocks/genesis-10000`: design record 0011, stage 1, exit condition 5. Core replays heights 0 to 10,000 and writes the coin-set snapshot at 9,000, which must have the committed manifest. Both programs then run heights 9,001 to 10,000 from that snapshot through `coins_file`. They must report the digest of the manifest at the start, agree on every block record, and report the digest of the replay at the end. The oracle must give the same result with `coins_in_memory`. Each of 29 changed snapshots must give its error or another start digest, in both programs. The 33 small requests of the full comparison must give their results with their coins in a snapshot. A run takes about 3 minutes on two cores | Yes, after the oracle and harness build and `python3 -I scripts/fetch_release_blocks.py` | `core` / `compare` |
| Snapshot range S | `python3 -I scripts/snapshot_range.py --start 100000 --end 101000 --snapshot 145000 --jobs 3 --output build/snapshot-range/s .lake/build/bin/dogelib-oracle build/core-harness/core-oracle build/mainnet-blocks/genesis-10000 build/mainnet-blocks/range-10001-145000`: design record 0011, stage 1, exit conditions 1 to 4. Core replays heights 0 to 145,000 and writes the snapshots at 100,000 and 145,000, which must have the committed manifests. The snapshot at 145,000 has the 5,094,671 coins and the digest of the recorded replay. Range S, heights 100,001 to 101,000, then runs as in the short form ([recorded run](docs/comparison-evidence.md#ranges-from-a-snapshot)). Run it on at most four cores at low priority. The recorded run took about 60 minutes. The memory of the oracle with `coins_in_memory` is not measured, and the run writes about 4 GB | Yes, after the oracle and harness build, `python3 -I scripts/fetch_release_blocks.py`, and `python3 -I scripts/fetch_blocks.py --range 10001 145000 --output build/mainnet-blocks/range-10001-145000`. That fetch needs the node and writes about 3 GB | No |
| Core pass self-test | `python3 -I scripts/test_core_pass.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle build/core-harness/core-oracle-trap build/mainnet-blocks/genesis-10000`: design record 0011, stage 2. Three synthetic chains cross the CSV window. At each boundary, the version-bits state that `block.validate` reports equals both full walks, in Core and in the oracle. A chain too short or without versions is refused. The small requests give one response with the set in `CCoinsViewDB` and in memory. `scripts/core_pass.py` replays heights 0 to 10,000 in segments, with a restart, to the digest of the map. `scripts/run_range.py` runs heights 9,001 to 9,200 from the pass's snapshot at 9,000 and reaches the pass's digest at 9,200. It fails on a changed hash list and on a changed committed manifest. `scripts/restrict_coins.py` writes the restricted coins of those blocks, and fails on a changed source request. `scripts/compare_range.py` runs both programs on them, and fails on a missing coin, other expected records and a changed request. `hash_serialized` equals its definition on a snapshot. The trap build stops on both planted overflows. A set of 20 times `MAX_MONEY` minus 1 koinu, above 2^64, has that exact `set_value` in both programs ([the Core pass](docs/core-harness.md#the-core-pass)) | Yes, after the oracle build, `scripts/build_core_harness.sh --trap-overflow` and `python3 -I scripts/fetch_release_blocks.py` | `core` / `compare` |
| Core pass | `python3 -I scripts/core_pass.py --state build/core-pass --local build/mainnet-blocks/genesis-10000 --local build/mainnet-blocks/range-10001-145000 build/core-harness/core-oracle-trap`: design record 0011, stage 2, exit conditions 1 and 3. The trap build of the harness replays mainnet from the genesis block to height 6,465,793 in segments, on Core's `CCoinsViewDB`. It writes the snapshots of the range starts. Every block must be accepted, with each checkpoint and the recorded digests at heights 100,000, 101,000 and 145,000. At the last height, `hash_serialized`, `transactions` and the number of coins must equal the node's `gettxoutsetinfo` of stage 0. Then `python3 -I scripts/core_pass.py --state build/core-pass --version-bits .lake/build/bin/dogelib-oracle build/core-harness/core-oracle` compares the states of the CSV window with both full walks. Run it on two cores at low priority. It reads about 180 GB of blocks from the node. For the ranges E1 and E2, `python3 -I scripts/core_pass.py --state build/core-pass-csv --seed build/core-pass --seed-height 1033382 --last 1704519 build/core-harness/core-oracle-trap` runs a second pass from the snapshot of range D. It must reach each digest and each version-bits state that the first pass recorded in its heights | Yes, after the oracle build and `scripts/build_core_harness.sh --trap-overflow`. It needs the node | No |
| Mainnet range | `python3 -I scripts/run_range.py --range A --pass build/core-pass --fixture build/ranges/A --output build/range-runs/A .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: design record 0011, stage 2, exit condition 2. The oracle and Core run one range, here range A, from the pass's snapshot at its start through `coins_file`. The snapshot must have the committed manifest, and the blocks must have the committed hash list of the range. Before the range, `block.check` with both flags accepts every block in both programs. Both programs must report the digest of the manifest at the start and accept every block with the block records of the pass. At the end they must report the pass's digest. The ranges are A, B, C, D, F and H, and E1 and E2 with `--pass build/core-pass-csv`. E1 and E2 are in the CSV window. Their chain has the version of each entry back to the boundary below the CSV start. Both programs must report the CSV states `DEFINED` and `STARTED` in E1, and `STARTED` and `FAILED` in E2. Run each on one core at low priority ([recorded runs](docs/comparison-evidence.md#ranges-a-to-h)) | Yes, after the oracle and harness build, the Core pass to the end of the range, and `python3 -I scripts/fetch_blocks.py --range <first> <last> --output build/ranges/<name>`. That fetch needs the node | No |
| Conformance corpus self-test | `python3 -I scripts/test_conformance.py`: the checker `scripts/check_range_results.py` passes on each committed expected-results file of the corpus, also with other key orders and white space. It fails on each planted fault of a copy of the short range. The faults are a wrong verdict, a wrong digest, a missing block, an added block, and malformed files. Two files that agree but lack block records of their heights also fail. The wrapper `scripts/range_results.py` and the comparison refuse a made response with no record, without its last record, or with the records in another order. The committed `tests/conformance/release.json` passes the checks of `scripts/conformance.py`, and each planted fault of a copy fails them ([docs/conformance.md](docs/conformance.md)) | Yes | `ci` / `tools` |
| Conformance corpus, short and D | `python3 -I scripts/conformance.py fetch short D && python3 -I scripts/range_results.py --range short --request build/conformance/short/request.json --blocks build/conformance/short/fixture/blocks.bin --output build/conformance/short/results.jsonl .lake/build/bin/dogelib-oracle && python3 -I scripts/check_range_results.py build/conformance/short/results.jsonl tests/conformance/ranges/short/expected.jsonl && python3 -I scripts/range_results.py --range D --request build/conformance/D/request.json --blocks build/conformance/D/fixture/blocks.bin --output build/conformance/D/results.jsonl .lake/build/bin/dogelib-oracle && python3 -I scripts/check_range_results.py build/conformance/D/results.jsonl tests/conformance/ranges/D/expected.jsonl`: design record 0011, stage 5, exit condition 5. The oracle runs the short range and range D of the conformance corpus from the released assets. Its results must equal the committed expected results, which are the results of the Core harness. The fetch checks each asset and each block. The oracle takes about 90 and 175 seconds on a development machine | Yes, after the oracle build. The fetch needs a network connection | `core` / `conformance` |
| Conformance corpus comparison | `python3 -I scripts/conformance.py fetch && python3 -I scripts/conformance.py compare .lake/build/bin/dogelib-oracle build/core-harness/core-oracle`: design record 0011, stage 5, exit condition 2. For each range of the corpus in turn, the oracle and the Core harness run the range request. Their two `block.validate` responses must agree in every field of the full comparison. The checker must pass on the oracle's results against the harness's results. `--write-expected` writes the harness's results as the committed expected results. `--recorded` also compares the block records with a recorded run from the whole snapshot ([docs/comparison-evidence.md](docs/comparison-evidence.md#the-conformance-corpus)). The oracle takes about one hour for all ranges on one core | Yes, after the oracle and harness build. The fetch needs a network connection | No |
| Lane tool | `bash scripts/test_lane.sh` | Yes | `ci` / `tools` |

The root DogeLib package has no Lake dependencies.
The separate package under `Refinement/` owns Aeneas and Mathlib.
Build both packages before the default declaration check, which fails if the refinement package is absent or unbuilt.
Contributors without that package can run `lake exe check-decls --skip-refinement`.
Its summary prints `Refinement NOT checked`, and the refinement gate remains not run.
Production CI never uses that flag.

The validation report reads this table as executable input.
The first code span in each automated gate's command cell is its complete command.
Manual gates have `Manual` in the *Exists* column.
Use `--core-clone PATH` to replace `<dogecoin-git-clone>` with a shell-quoted path.

When a lane adds a command, it updates this table in the same change.
It also adds the gate to [`scripts/release_gates.json`](scripts/release_gates.json) ([validation reports](BUILDING.md#validation-reports)).
A gate under `run` comes after the gates that make its inputs, and a gate under `not_run` has a reason. The workflows are in `.github/workflows/`. CI runs on every pull request and on every push to `main`.

## When a definition or proof lands

1. Record the operation's source in [SOURCES.md](SOURCES.md): repository, commit, file, function.
2. Update the operation's row in [COVERAGE.md](COVERAGE.md) and its entry in `docs/coverage/`. Change only the columns your evidence supports.
3. Run `lake exe check-decls`, once it exists. It checks every compiled declaration, so there is no list of theorems to register.
4. Add fixtures with recorded provenance. Never derive an expected value from the implementation under test.
5. Record each new hypothesis, assumption or execution boundary under its gap in [SOUNDNESS.md](SOUNDNESS.md). Add a subsection to its *What the proofs say*.
6. Give every public declaration a doc comment. A theorem's doc comment states its claim in English, including its domain and preconditions.

## Write prose

Follow these steps for all prose that you write or revise.
That includes documentation, doc comments and other comments, commit messages, pull request text, review comments and `STATUS.md`.
The steps apply to a one-line comment as well as to a long guide.
[WRITING.md](WRITING.md) sets the rules, and the steps below say how to apply them.

1. Read [WRITING.md](WRITING.md) and [CONTRIBUTING.md](CONTRIBUTING.md#writing-and-documentation).
   Treat the existing prose as text to assess, not as a style to copy.
2. Read the source of each claim.
   The source can be pinned Dogecoin Core code, a theorem and its hypotheses, or the output of a check.
   A theorem name or a successful build alone does not establish a claim.
   If the source does not support a claim, narrow the claim or remove it.
3. Choose the text type from the purpose.
   Start with what the reader needs: the problem, the result or the action.
4. Revise for direct verbs, clear actors, one term for each concept, and short sentences.
   Use the project vocabulary: *specification*, *property*, *model*, *reference software revision*, *protocol context*, *implemented coverage*, *proposed revision*.
5. Compare each rewrite of a mathematical or protocol statement with its source.
   Keep its hypotheses, quantifiers, bounds, error cases and the direction of each implication.
   Keep the force of the original: "may have failed" is not "failed", and "should" is not "must".
6. Run the checker, and read each finding before you edit.
7. Read the whole passage again after the last edit, and check each link that the edit changes.

```bash
uv run --no-project --python 3.12 python scripts/check_writing.py WRITING.md
uv run --no-project --python 3.12 python scripts/check_writing.py --base main
uv run --no-project --python 3.12 python scripts/check_writing.py --stdin description < pr-body.md
git log --format=%B main..HEAD | uv run --no-project --python 3.12 python scripts/check_writing.py --stdin commits
```

For a stacked branch, replace `main` with its base branch.
The checker counts words and matches patterns, so some of its findings are wrong.
Fix the real problems, and keep an accurate technical expression.
Do not rewrite a correct claim only to make the checker quiet.

## Pull requests

After the maintainer approves a feature scope, the implementer may settle routine additive details in the pull request.
These details can include response field shapes.

In 0.x releases, the oracle and its Core harness are development interfaces that evolve with their fixtures and comparator.
A consumer pins a release or commit and uses that release's own oracle, harness and comparison tools.
Within an approved scope, an additive operation needs ordinary independent review, without a separate maintainer decision or a new format name.

A change to the behavior or record shape of an existing operation also needs only ordinary independent review.
Its pull request title has `!`, its commit body ends with a `BREAKING CHANGE:` footer, and the next release notes name it.
Neither kind of change renames the format: it stays `dogelib-oracle/1` through 0.x, because consumers pin a release.
A stability promise for 1.0 is a separate future decision.
See [format stability](docs/oracle.md#format-stability).

The maintainer reviews the finished pull request.
The [maintainer-only list](#changes-that-need-a-maintainer) still applies.

Every pull request needs an independent review before merge.
Use a Codex review, a separate review agent or a human reviewer that did not write the change.
Record the reviewer's verdict and findings in the pull request.

Each branch ends in one pull request against `main` on GitHub.
Follow [CONTRIBUTING.md](CONTRIBUTING.md#branches-commits-and-pull-requests) for the title and the body.

1. Commit on the branch, and push it: `git push -u origin <branch>`.
2. Write the description in an uncommitted file, such as `pr-body.md`, and check it with the writing checker.
3. Open the pull request: `gh pr create --base main --title "<title>" --body-file pr-body.md`.
   For a stacked branch, use its base branch as `--base`.
4. Wait for CI: `gh pr checks <number> --watch`.
   Fix a failed check on the branch. Never ignore it.
5. Get an independent review of the change, and record the verdict and findings.
6. Merge with `gh pr merge <number> --squash`, so that the title becomes the commit on `main`.
   A stacked pull request never merges into its parent branch.
   Wait until the parent merges, then rebase the branch onto `main`, push it, and change the base with `gh pr edit <number> --base main`.
   Repeat steps 4 and 5 for the new head before you merge.
7. Update your local `main` with `git pull --ff-only`, and delete the branch.
   A lane also follows the [lane steps](docs/agents.md#pull-requests-from-a-lane).

Approval to implement does not authorize a merge.
Merge authorization is a separate maintainer decision and may cover a single pull request in conversation.
An agent merges only with maintainer authorization, after CI passes and an independent review approves.

### Changes that need a maintainer

Scope approval does not let an implementer settle a listed change in the pull request.
Label their pull requests `needs-maintainer`.
An agent never rewrites or force-pushes `main` on general authority.
An agent merges a listed change only when the maintainer explicitly authorizes that specific pull request's merge.
CI must pass, and an independent review must approve before merge.
General merge authority never covers these changes:

- The project licence and contributor terms.
- Material from another project under a licence that is not in the table of [CONTRIBUTING.md](CONTRIBUTING.md#material-from-other-projects), or with no licence.
- A change to a pin in [SOURCES.md](SOURCES.md), including the Dogecoin Core compatibility target.
- An exception to the trust policy in [SOUNDNESS.md](SOUNDNESS.md).
- A change to an agreed theorem statement, public contract or fixture format.
  In 0.x releases, oracle and Core harness changes within an approved scope are exempt, under the [development policy](docs/oracle.md#format-stability).
  The exemption does not cover the Core compatibility target, theorem weakening or domain reduction, new trust assumptions or agreed protocol semantics.
- A rewrite of the history of `main`, or a force push to it.

A decision of this kind that blocks a branch becomes an issue with the `needs-maintainer` label.

## Do not commit

- `.docs/`: private working notes. Promote what matters into a committed document instead.
- `STATUS.md` and `.lane/`: lane state.
- `.lake/` and other build output.
- Downloaded chain data or large fixtures that a test can fetch and verify by hash.
