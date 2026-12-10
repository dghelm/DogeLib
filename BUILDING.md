# Building DogeLib

DogeLib needs [elan](https://github.com/leanprover/elan), which installs the Lean toolchain that `lean-toolchain` pins, `v4.36.0`.
The root DogeLib package uses Lean core and has no Lake dependencies.
Downstream projects that require it do not fetch Aeneas or Mathlib.
The optional package under `Refinement/` owns those dependencies and the Rust refinement library.
The optional package under `CurveProofs/` requires Mathlib alone, for proofs about the arithmetic of the signature verifier ([design record 0016](docs/design/0016-verifier-arithmetic-proofs.md)).

## Build and check

Build the specification and its proofs without the optional package:

```bash
lake build --wfail
lake exe check-decls --skip-refinement
lake test
bash scripts/test_oracle.sh
```

The explicit `--skip-refinement` flag prints `Refinement NOT checked` in the declaration-check summary.
It does not establish any result for the Rust refinement library.

Use this recommended local sequence for the full production checks.
Fetch the optional package's cache, then build both packages before the default declaration check:

```bash
lake -d Refinement exe cache get
lake build --wfail
lake -d Refinement build --wfail
lake exe check-decls
```

The default declaration check fails if the refinement package is absent, unbuilt or cannot load every requested module.
It names the reason and never silently checks fewer modules.
Production CI uses the default command.
The check inspects the built Refinement oleans.
After local edits, rebuild both packages in this order before running the default declaration check.
This sequence prevents the check from reading stale refinement artifacts.

The package `CurveProofs/` has its own sequence, after `lake build --wfail`:

```bash
lake -d CurveProofs exe cache get
lake -d CurveProofs build --wfail
lake exe check-decls --package CurveProofs
lake -d CurveProofs env lean --run scripts/CheckImportBoundaries.lean --package CurveProofs
REPLAY_JOBS=2 bash scripts/replay.sh --package CurveProofs
```

The default `lake exe check-decls` does not read that package, and `--package CurveProofs` does not check DogeLib's inventory or `Refinement`.
The two commands together cover the production inventory.
The package check fails if the package is unbuilt, and it names the reason.

Do not build Mathlib from source on a shared machine.
Its cached dependency directory occupies about 7.2 GiB per worktree, measured with this toolchain.
Aeneas and extraction tools need additional disk space ([Rust instructions](Refinement/Rust/README.md)).

`lake build --wfail` compiles the specification and checks its proofs.
The separate refinement build checks the generated model and its proof.
An unfinished proof only warns, so `--wfail` turns every warning into an error.

`lake exe check-decls` loads the seven default roots: `DogeLib`, `DogeLib.Proofs`, `DogeLib.Exports`, `DogeLib.Proposals`, `DogeLib.Proposals.Proofs`, `DogeLib.Proposals.Exports`, and `Refinement` ([ARCHITECTURE.md](ARCHITECTURE.md#lake-libraries)).
It requires every `.lean` source under `DogeLib/` and `Refinement/Refinement/`, plus their roots, to be reachable.
It names each unreachable module and fails the check.

It reports any axiom beyond `propext`, `Classical.choice` and `Quot.sound` in the transitive dependencies of safe declarations.
Unsafe declarations are reported as `unsafe` findings.
It also reports any `partial`, `opaque`, `@[extern]`, `@[implemented_by]` or `@[csimp]` declaration.
It also reports a definition that reaches an opaque constant.
Only `Refinement` modules may reach `System.Platform.getNumBits`, which models Rust's platform word size.
Every other opaque dependency remains a finding ([SOUNDNESS.md](SOUNDNESS.md#c1-the-lean-kernel-and-its-axioms)).

`scripts/check_decls_baseline.txt` lists the findings that exist today.
It is empty, and a new finding is fixed, never added to it.

`lake test` runs known answers through the compiled specification.
Fixture directories under `tests/` hold external test vectors and recorded fixtures, each with a README that records their provenance.
The *Pinned vectors* gate in [AGENTS.md](AGENTS.md#checks) lists the pinned `SHA256SUMS` directories and their checksum command.
The other known answers, and their provenance, are in the topic modules under `tests/KnownAnswers/`.

`bash scripts/test_oracle.sh` builds the oracle, `dogelib-oracle`, and tests it through its standard input and output.
It needs Python 3.10 or later, with only the standard library.
[docs/oracle.md](docs/oracle.md) defines the oracle's record format, and `tests/oracle/README.md` gives the provenance of its fixtures.
Dogecoin Core's own test cases test the compact target encoding and the difficulty retarget.
`tests/KnownAnswers/Work.lean` gives the file and line of each case.

## Comparison with Dogecoin Core

The comparison runs Dogecoin Core's own code on the oracle's requests ([docs/core-harness.md](docs/core-harness.md#the-core-harness)).
It needs a git clone of Dogecoin Core that contains the pinned commit.
It also needs autoconf, automake, libtool, pkg-config, curl, and the development files of OpenSSL and libevent.
On Ubuntu the last two are `libssl-dev` and `libevent-dev`.
The build script downloads Boost 1.70.0 (about 97 MB), checks its SHA-256 and builds it into the build directory.
Set `BOOST_ARCHIVE` to a local copy of the archive to avoid the download, or `BOOST_ROOT` to an installed Boost that has the `boost_system` library.

```bash
lake build dogelib-oracle
scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness
python3 -I scripts/test_compare_core.py .lake/build/bin/dogelib-oracle
python3 -I scripts/compare_core.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

The build script uses `JOBS` parallel jobs, 8 by default.
With `--coverage` it also builds `core-oracle-coverage`, a measurement tool outside CI ([the coverage build](docs/core-harness.md#the-coverage-build)).
It reuses Boost and the Core libraries when the build directory's stamp matches the pin, the scripts, the compilers and the flags.
A first build takes about 2 minutes on 8 cores and uses about 360 MB, and the comparison takes about 1 minute.

The self-test runs four cases at a time and takes about 7 minutes on a development machine.
In CI it took 10 to 19 minutes on four cores.
Its two full-stream cases hold about 3.5 GB of memory each, and `--jobs N` before the oracle path changes the number of parallel cases.

### Real mainnet blocks

Two ranges of real mainnet blocks are assets of a GitHub release ([fixtures](tests/block/mainnet-blocks/README.md)).
Download them, about 46 MB, and compare `block.check` and `block.contextual_check_body` with Core on every block.
The same run replays heights 0 to 10,000 through `block.validate` from the empty coin set:

```bash
python3 -I scripts/fetch_release_blocks.py
python3 -I scripts/compare_core.py --mainnet-blocks build/mainnet-blocks .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

The first command writes the fixtures to `build/mainnet-blocks` and checks them against the committed SHA-256 values.
The second takes about 9 minutes, of which the oracle's replay of the 10,001 blocks is about 8.
The replay runs in its own oracle process, at the same time as the other requests.

The replay from the genesis block to height 145,000 is a separate gate outside CI.
It needs the blocks from height 10,001 to 145,000, about 3 GB, which `scripts/fetch_blocks.py` reads from a node:

```bash
python3 -I scripts/fetch_blocks.py --range 10001 145000 --output build/mainnet-blocks/range-10001-145000
taskset -c 0 nice -n 19 python3 -I scripts/replay_blocks.py --last 145000 --output build/replay-145000 .lake/build/bin/dogelib-oracle build/core-harness/core-oracle build/mainnet-blocks/genesis-10000 build/mainnet-blocks/range-10001-145000
```

The replay writes a second file of 3 GB below `build/replay-145000`.
The oracle takes about 17 hours on one core and about 8 GB of memory.
It writes each thousandth height to standard error.
[docs/comparison-evidence.md](docs/comparison-evidence.md#replay-of-mainnet-to-height-145000) records one run.

### Compiled Rust CompactSize comparison

Build the Rust adapter, then compare only CompactSize reader requests through the oracle, Core and compiled Rust:

```bash
cargo +nightly-2026-11-25 build --locked --manifest-path Refinement/Rust/Cargo.toml --example compactsize_oracle --jobs 4
python3 -I scripts/compare_core.py --rust-compactsize Refinement/Rust/target/debug/examples/compactsize_oracle .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

This mode compares 404 requests: seven existing fixtures and 397 boundary, truncation, non-canonical and suffix cases.
It compares every error, successful value, consumed count and remainder.
The Rust crate has no encoder.
The comparator reads the oracle version at runtime and checks the Rust adapter's projection label.
The Core CI job builds the adapter and runs this comparison, with elapsed times in its logs.

The campaign and the rejection search run on the same harness.
[docs/campaign.md](docs/campaign.md) gives their commands, and the [checks table](AGENTS.md#checks) gives their gates.

## The declaration check

After a change to the check itself, run its self-test:

```bash
bash scripts/test_check_decls.sh
```

It builds the fixtures in `scripts/CheckDeclsTest`, which contain `sorry` and every other finding on purpose.
The check must report each planted finding and nothing else, pass with a baseline that lists them, and fail on a stale baseline entry.
An isolated fixture requires rejection of an imported unfinished proof.
The self-test also plants an unimported production file, and one under `DogeLib/Proposals/`, and requires a failure that names each module.
It compiles the planted module `scripts/replay-fixtures/ForgedInductive.lean` outside every library and requires the finding `inductive-metadata` at both types of its mutual declaration.

## Kernel replay

After `lake build --wfail`, replay the declarations of each module under `DogeLib/` into Lean's kernel:

```bash
REPLAY_JOBS=2 bash scripts/replay.sh
REPLAY_JOBS=2 bash scripts/replay.sh tests/ProposalExamples
```

The script first requires that the kernel rejects the planted theorem of `scripts/ReplayFixture.lean`.
It then requires the rejection of `scripts/replay-fixtures/ForgedInductive.lean`, which stores a changed inductive type (Lean issue 16730).

Then `scripts/ReplayModule.lean` replays each module in its own process, `REPLAY_JOBS` at a time, with one thread each.
After the replay of a module, it requires each constant that the module stores to equal the constant in the replayed environment.
As the replay does, the comparison skips `unsafe` and `partial` constants.
It also accepts a theorem that the imports hold with the same name, type, universe parameters and `all` field ([C3](SOUNDNESS.md#stored-inductive-types-lean-issues-16730-and-16688)).
`REPLAY_BUDGET` sets the time limit for each module, 300 seconds by default.

The replay uses the same kernel as Lean, so it does not check the kernel itself.
It does not replay the modules under `Refinement/` ([What C3 still leaves open](SOUNDNESS.md#what-c3-still-leaves-open)).
`scripts/replay.sh --package CurveProofs` replays the modules of the optional package `CurveProofs/`, with the environment of `lake -d CurveProofs env`.
The modules of Mathlib are imports of that replay, and they are not replayed.

The script replays every module: the root `DogeLib.lean` and each `.lean` file under `DogeLib/`.
With the argument `tests/ProposalExamples` it replays the test-only library of the proposal examples, the root `tests/ProposalExamples.lean` and each file under `tests/ProposalExamples/`.
On 2026-11-24 its 14 modules took 4 seconds with two jobs.

On 2026-11-23, the replay of the 220 modules that `DogeLib` then had took 217 seconds with two jobs on a development machine.
The slowest module took between 66 and 83 seconds in the recorded runs.
`DogeLib.Block.Proofs.Subsidy` used the most memory, 7.4 GB.
The workflow `replay` runs both replays on each push to `main` and every Monday, not on pull requests.

After a change to the replay scripts, run their self-test, which needs no build of DogeLib:

```bash
bash scripts/test_replay.sh
```

It builds small libraries in a temporary directory and requires the replay to select every module.
An unchecked theorem in the root, or on the `namespace` line of a parent module, must fail the replay by name.
A module without an `.olean` file must fail it too.
It also compiles the three modules of `scripts/replay-fixtures/`.
The importer `ForgedInductive.Use` must prove `False` with no axiom when Lean compiles it.
The replay of `ForgedInductive` and of `ForgedInductive.Unlisted` must fail by name, and the importer alone must replay, because the replay trusts the imports.

## The Lean command check

`scripts/check_lean_commands.py` reads the Lean source of `DogeLib`, `ProposalExamples` and `Refinement/Refinement`:

```bash
python3 -I scripts/check_lean_commands.py
python3 -I scripts/test_check_lean_commands.py
```

It is a review aid, not a proof that no code runs while Lean builds the libraries ([the source check](SOUNDNESS.md#the-source-check)).
It fails on each word of three lists in the script: commands such as `run_cmd`, `#eval`, `elab`, `initialize` and `macro`, and each word that starts with `builtin_`.
The second list has attributes that register a handler, such as `command_elab` or `tactic`, in `@[...]` or `attribute [...]`.
The third has names such as `setEnv`, `addDecl`, `Kernel.Environment` and `_private`.

Each line of `scripts/check_lean_commands_allowlist.txt` pins one file by its SHA-256 and its number of findings, with a reason.
Any edit to that file needs a renewed entry.
A file whose findings no entry allows is printed with its digest and its number of findings.

## Rust refinement

The optional package build checks the committed generated model and its complete-result proof.
CI uses the Mathlib cache in the separate package and caches Aeneas backend artifacts by pin and toolchain.
The `rust` job installs the pinned extraction tools and runs native Rust tests and extraction freshness on every pull request and push to `main`.
Release validation runs both Rust gates.
Run the same checks locally:

```bash
Refinement/Rust/setup-tools.sh
Refinement/Rust/regenerate.sh --check
cargo +nightly-2026-11-25 test --locked --manifest-path Refinement/Rust/Cargo.toml --jobs 4
lake env lean --run scripts/CheckImportBoundaries.lean
```

The last command rejects Aeneas, Mathlib or `Refinement` in the specification, proof and oracle libraries' transitive imports.
It also rejects `DogeLib.Proposals` in those imports, and the refinement dependencies in the imports of the `Proposals`, `ProposalProofs` and `ProposalExports` libraries.
It rejects a proof module in the imports of the specification and of the `Exports` and `ProposalExports` libraries.
A proof module has `Proofs` as a component of its name.
After a change to the check, run its self-test:

```bash
bash scripts/test_import_boundaries.sh
```

The self-test plants a module under `DogeLib/` that imports `DogeLib.Proposals`, and then one that imports `DogeLib.Proposals.Exports`. It requires a failure that names the proposal modules each time.
It also plants a module under `DogeLib/Proposals/` that imports the test-only `ProposalExamples`, and requires a failure that names the example modules.
It also plants a module under `DogeLib/` that imports a proof module, and requires a failure that names the proof modules.

The test-only `ProposalExamples` library holds the two examples of the proposal framework. The production declaration check does not load it, so it has its own check:

```bash
lake exe check-decls --scope ProposalExamples ProposalExamples ProposalExamples.Proofs ProposalExamples.Exports
```

The proposal executable has its own test, which needs no Dogecoin Core:

```bash
lake build dogelib-oracle dogelib-proposal-oracle proposal-test-oracle
python3 -I scripts/test_proposal_oracle.py .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle .lake/build/bin/proposal-test-oracle
```

`proposal-test-oracle` is the test build of the proposal executable. Its argument `revision` also names the two examples of the framework, which `dogelib-proposal-oracle` refuses.
Without the argument `revision`, both executables must write the bytes of `dogelib-oracle` on every `block.validate` request of the full comparison.
[docs/oracle.md](docs/oracle.md#the-proposal-executable) lists its other checks.

[Refinement/Rust/README.md](Refinement/Rust/README.md) records the contract, fixtures, pins and regeneration steps.

## Module boundaries

DogeLib uses the module system of Lean v4.36.0, as EthLib does.
A definition file has this shape:

```lean
module

public import DogeLib.Cryptography.Hash.Sha256

/-! A module docstring. -/

@[expose] public section

-- Definitions and theorems.
```

A public import keeps the names that clients receive through the library roots.
An exposed definition keeps its body visible, so that the reductions client proofs rely on still work.
The proof of a theorem stays private, even inside an exposed section.
EthLib's [`BUILDING.md`](https://github.com/ethereum/EthLib/blob/bb6dfe55198243682bc2eaf94611af2dbce1be6f/BUILDING.md) explains the reasons in more detail.

## A new layer

A new layer under `DogeLib/<Layer>/` needs two root files:

- `DogeLib/<Layer>.lean` imports the layer's specification modules, and `DogeLib.lean` imports it.
- `DogeLib/<Layer>/Proofs.lean` imports the layer's proof modules, and `DogeLib/Proofs.lean` imports it.

Then add `` `DogeLib.<Layer>.Proofs `` to the `roots` of the `Proofs` library in `lakefile.lean`, so that its modules belong to that library.

## Shared machines

Lake v4.36.0 has no option to limit its parallel jobs.
On a machine that other builds share, limit the CPUs of the process instead:

```bash
taskset -c 0-7 nice -n 19 lake build --wfail
```

## Transaction reader benchmark

The benchmark compares `Transaction.readBase` with `Transaction.readBaseSlice` on generated base-mode transactions.
It is an optional executable and does not run in CI or the default build.
Run it on cores 4 to 7, at nice level 10:

```bash
taskset -c 4-7 nice -n 10 lake build bench-transaction-reader
taskset -c 4-7 nice -n 10 .lake/build/bin/bench-transaction-reader
```

The workloads have 500, 1000, 2000, 4000 or 8000 inputs, outputs or bytes per script:

- The input workload has empty scripts and one output.
- The output workload has empty scripts and one input.
- The script workload has one empty-script input and four outputs with scripts of the stated length.

Each point warms the reader once, then reports five parse times and their median in nanoseconds.
Generation and conversion to a list or slice occur before the timer starts.
The timer includes a result check and the lengths of the returned input and output lists.
The benchmark measures successful parsing, without a theorem about runtime cost.

Four shared cores and nice level 10 make absolute times noisy, so compare growth ratios.
Generated bytes measure cost and do not supply independent conformance evidence.
To inspect larger input workloads with the slice reader alone, run:

```bash
taskset -c 4-7 nice -n 10 .lake/build/bin/bench-transaction-reader --slice-large
```

This command measures 4000, 8000, 16000 and 32000 empty-script inputs.

## Oracle operation measurements

`scripts/bench_oracle.py` measures three exported operations from a hex request through the serialized response line.
It uses persistent oracle processes and includes request IO, JSON parsing, hex conversion, parsing and response IO.
The complete decoder also serializes and hashes the transaction.
The legacy operation constructs and hashes its preimage.
Python checks responses after the timer stops.

Build both variants from the same commit with identical flags.
For the before variant, use the base commit's `DogeLib/Transaction/Exports/Oracle.lean` file, which selects the list readers.
For the after variant, use the slice readers.
Set `base_commit` to that base commit.
Keep the reader-selection patch and the two binaries under `.lane/`, and restore the committed source after building:

```bash
oracle_source=DogeLib/Transaction/Exports/Oracle.lean
cp "$oracle_source" .lane/oracle-source.lean
trap 'cp .lane/oracle-source.lean "$oracle_source"' EXIT
git show "$base_commit:$oracle_source" > "$oracle_source"
git diff -- "$oracle_source" > .lane/list-reader.patch
taskset -c 4-7 nice -n 10 lake build dogelib-oracle
cp .lake/build/bin/dogelib-oracle .lane/oracle-list
cp .lane/oracle-source.lean "$oracle_source"
taskset -c 4-7 nice -n 10 lake build dogelib-oracle
cp .lake/build/bin/dogelib-oracle .lane/oracle-slice
taskset -c 4-7 nice -n 10 python3 -I scripts/bench_oracle.py .lane/oracle-list .lane/oracle-slice
```

The fixed workloads have 253 or 1000 inputs, 253 or 1000 outputs, or four output scripts of 4096 or 16384 bytes.
Each workload runs through `tx.read_base`, `tx.decode_base` and `sighash.legacy`.
Each process warms once per point, then runs five times with alternating variant order.
The output gives all five elapsed times and their median in nanoseconds.
Generated workloads supply timing evidence only.
The measurements establish neither an asymptotic bound nor a comparison with Core's speed.

## Validation reports

Produce a report of all automated gates in the [AGENTS.md checks table](AGENTS.md#checks):

```bash
python3 -I scripts/validation_report.py --core-clone <dogecoin-git-clone>
```

The runner needs Python 3.10 or later and only the standard library.
Install the tools required by the selected gates, including `uv` for the writing checks.
On a shared machine, prefix the command with `taskset -c 0-7 nice -n 19`.
The gates run one at a time from the repository root.
The runner executes the table's commands with Bash, so review table edits as code.

The default output is `build/validation/<commit>/report.md`, with the commit shortened to 12 characters.
Use `--output .lane/validation/report.md` to choose another ignored destination.
Each report has an adjacent log directory, which must not exist before the run.
Keep the report and its logs together, and do not commit them.

List the gate names and commands, or select gates by their names:

```bash
python3 -I scripts/validation_report.py --list
python3 -I scripts/validation_report.py --gates build,declaration-check --output .lane/subset/report.md
```

Every gate that the runner skips is **not run**, including manual reviews and the Core comparison without `--core-clone`.
The runner shell-quotes the Core clone path before it replaces the table's placeholder.
Any remaining placeholder also leaves the gate **not run**.
A failed gate does not stop later gates, but makes the runner exit with status 1.

The report records a gate as running before its launch, then records the completed result.
A hard kill can leave a gate marked running/incomplete.
An interrupt stops the gate's process group and records its partial output.
The Writing gate is advisory, and its findings can accompany a zero exit status.

The header records the commit, tree status, toolchain, compiler versions, Core pin, Core stamp, platform and UTC date.
A dirty tree has a warning on the first line, a status log and a separate tracked diff.
The status log lists untracked files, but the diff does not contain their contents.
The runner also saves the final status and tracked diff, and notes a change in tree status.

Each gate records its exact command, exit status, duration, final output lines and full log path.
The Core stamp records existing libraries.
The Core result records whether the harness step and comparison succeeded, possibly with reuse of existing libraries.

With `--release scripts/release_gates.json`, the runner runs the gates of that manifest in its order:

```bash
python3 -I scripts/validation_report.py --release scripts/release_gates.json --core-clone <dogecoin-git-clone>
```

The manifest has two keys.
`run` lists the gates that a GitHub runner can run, in an order that builds or fetches each gate's inputs before the gate.
For example, the Core comparison builds the harness with `--trap-overflow` before the gates that read it.
The gate *Mainnet block ranges* fetches `build/mainnet-blocks` before the gates that read the blocks.
`not_run` gives each other automated gate with the reason that it does not run.
The report marks those gates **not run** with that reason, and marks the manual gates **not run** as well.

The runner refuses a manifest before it runs a gate in three cases:

- The manifest leaves out an automated gate of the table, names one twice, or names a manual gate.
- A gate under `run` needs the maintainer's node, a fixture from it, or the Core pass. The runner finds such a gate by its cells. They name the node, `build/core-node`, `build/core-pass`, `build/ranges/`, `build/range-runs`, the blocks above height 10,000, or a run of more than a day.
- A gate under `run` reads an input that neither the gate nor an earlier gate makes. The inputs are the downloaded blocks, the harness, the harness with the overflow trap, the oracle and the proposal oracle. They also include the test build `proposal-test-oracle`, `proposal-replay` and the library build that the kernel replay reads.

The `validation` workflow runs on manual dispatch and tag pushes, and uploads the report and logs even after gate failures.
It installs the pinned Rust extraction tools with `Refinement/Rust/setup-tools.sh`.
It then runs the report with `--release scripts/release_gates.json` and the pinned Core checkout as `--core-clone`.
The workflow builds the committed Lean model with the Mathlib cache.

The manifest runs both Rust gates and both Core comparisons.
It also runs the CSV comparison with the forced state, and the impact runs to height 10,000 and on the short range.
It runs the campaign gates and the gates of the negative corpus.
It runs the rejection search with its self-tests, its reducer on every mutant and its run on the nine ranges.

It does not run the gates that need the maintainer's node, such as the Core pass and the replay above height 10,000.
It also leaves out the two replays on a node build, of the campaign and of the rejection search.
It leaves out the full comparison of the conformance corpus.
It leaves out the coverage of the rejection search, which needs the coverage build and a fresh seed.
The subsidy seeds take about 85 minutes on a runner, so they do not run either.
Run those gates on a contributor's machine, and keep their reports with the release.

A report records checks on one machine at one commit.
It is not a proof, and CI results on other commits are separate evidence.
