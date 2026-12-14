# DogeLib

DogeLib is an executable formal specification and proof library for Dogecoin, written in Lean 4.
It specifies selected consensus rules of Dogecoin Core `v1.14.9` (commit `e0a1c15`) and proves properties of that specification.
An oracle runs the same definitions against Core's own code.
It states proposed revisions apart from that baseline ([SOURCES.md](SOURCES.md)).

Implementers can use it as a reference and as a source of test vectors.
Reviewers can state a proposed revision and test it against the baseline.
Researchers can state and prove properties of the rules.

## What DogeLib does not do

DogeLib chooses no chain. It decides the validity of a block only against a supplied predecessor and coin set.
`Block.validateBlock` runs Core's five checks of a mainnet block on that supplied chain view and coin set ([docs/soundness/blocks.md](docs/soundness/blocks.md#the-coin-set-checktxinputs-and-connectblock)).
`Block.validateChain` runs those checks on a supplied list of blocks from a supplied state, with no fork choice and no reorganization.
DogeLib does not specify these parts of Dogecoin:

- `ConnectBlock` and `ContextualCheckBlock` on testnet and regtest, and testnet or regtest subsidy and coinbase maturity.
- `ConnectBlock` with script-check threads, an assumed-valid block, or an active CSV state, and Core's undo data and writes.
- Node clock and peer time offsets, the node's block index, chain selection, reorganization, and the mempool.
- Witness v0 signature hashing and witness script verification.

No human line-by-line audit of a Lean definition against Dogecoin Core source code exists.
AI models wrote the definitions from the pinned source, and AI models wrote the recorded pull-request reviews.
[SOUNDNESS.md](SOUNDNESS.md#summary) names what a user trusts, in four gaps:

- [A](SOUNDNESS.md#gap-a-does-the-definition-say-what-dogecoin-does-and-what-the-client-needs): a definition can differ from Core, and every theorem about it still holds.
- [B](SOUNDNESS.md#gap-b-does-the-code-that-runs-match-the-definitions): the compiler, the oracle's adapters, the Core harness and the Rust extraction sit outside the proofs.
- [C](SOUNDNESS.md#gap-c-is-the-proof-itself-sound): the Lean kernel, its three standard axioms and the toolchain are trusted.
- [D](SOUNDNESS.md#gap-d-does-the-use-of-dogelib-hold-together): a client can misuse the library, a dependency can change, and a fixture can be wrong.

## What is proved

The Lean kernel checks every theorem.
`lake exe check-decls` allows only the three standard axioms and rejects `unsafe`, `partial`, `opaque`, and compiler substitutions across all seven production roots.
`scripts/replay.sh` replays every `DogeLib` and `ProposalExamples` module into Lean's kernel on pushes to `main` and weekly (`Refinement/` is not replayed).
A theorem is about the Lean definition, not about Core ([A1](SOUNDNESS.md#a1-a-wrong-definition)).
Some headline results, each with its main hypothesis:

- **Codecs**: the laws `decode_encode` and `decode_canonical` hold for the fixed-width codecs, byte strings and the generic CompactSize codec. Core's reader `decodeBounded` and the counted lists have their own contracts, with bounds ([serialization](docs/soundness/serialization.md#codecs)).
- **Legacy signature hash**: `legacySignatureHashPlan_eq_reference` equates the production plan with a transformation reference, for script code that parses and fewer than `2^32` inputs and outputs ([transactions](docs/soundness/transactions.md#legacy-signature-hash-transformation-reference)).
- **Scrypt proof of work**: `powHash_eq_spec` proves the digest equal to the RFC 7914 model with Dogecoin's parameters, for every 80-byte input ([cryptography](docs/soundness/cryptography.md#dogecoins-scrypt-digest)).
- **Block connection**: take a block that `connectBlock` accepts, other than the genesis block. `connect_spends_available` shows that each input of a transaction that is not a coinbase spends a present coin. The inputs of each such transaction have pairwise different outpoints.
  `connect_inputs_checked` adds that the coins cover the outputs, that each coinbase coin is mature, and that `verifyLegacySpend` accepted each input. `validateBlock_ok_iff` states an accepted `validateBlock` as its five checks.
  `validateChain` runs those checks on a list of blocks and derives each context from a block index. On a chain from the genesis block whose first block has version 1, `validateChain_genesis_inactive` shows that CSV and SegWit are never active ([blocks](docs/soundness/blocks.md#validatechain-a-chain-of-blocks)).
  Suppose that `connectChain` accepts a linked chain from the mainnet genesis block and the empty set. Then `chain_issuance_bound` bounds the value of the final coin set by the sum of the subsidies ([blocks](docs/soundness/blocks.md#connect_spends_available-each-input-spends-a-present-coin)).
- **A block on the coins that it names**: take a restriction of a coin set that keeps every ID that the block names. `validateBlock_restrict` gives the same error, or the same coin changes, on the set and on the restriction ([blocks](docs/soundness/blocks.md#validateblock_restrict-a-block-on-the-coins-that-it-names)).
- **One Merkle root**: `transactions_eq_of_merkleRoot_eq` takes two lists that start with a coinbase and have one root and no mutation flag. They are equal, or the theorem names a collision or a coinbase at an inner node ([headers](docs/soundness/headers.md#transaction-lists-with-one-merkle-root)).
- **Light clients**: the theorems of design record 0015 keep three conclusions apart. `process_path_checked` takes a path of new, distinct headers that link from an entry of a well-formed block index (`LinearSetting`).
  After a successful call of `processNewBlockHeaders`, it states the checks of each header of the path.
  `branch_sound` takes a nonempty list. A transaction whose Merkle branch folds to the root of the list is in the list, or the theorem names one of three alternatives.
  `extractMatches_branch` reduces each match of a partial Merkle tree to such a branch. No theorem states that a path is the chain that a client trusts ([docs/consuming.md](docs/consuming.md#a-light-client)).
- **Script**: `multisigRecovery_sound_coreVerifier` proves that an accepted spend of the multisig-with-recovery template meets one of its two branches, under the hypotheses of `MultisigRecoverySpend`. The malleability theorems state three changes to a `scriptSig` that keep a spend accepted ([script](docs/soundness/script.md#script-worked-property-malleability-of-a-scriptsig)).
- **Rust refinement**: `decode_refines` relates the Aeneas model of a Rust CompactSize reader to `decodeBounded` ([B6](SOUNDNESS.md#b6-extraction-and-the-rust-toolchain)).

### The optional package `CurveProofs`

`CurveProofs/` is a separate Lake package with Mathlib, for the arithmetic of the signature verifier ([design record 0016](docs/design/0016-verifier-arithmetic-proofs.md)).
For points on the curve, it proves that `Point.mulAdd`, `Fn.inv` and the Jacobian formulas compute the group law of secp256k1, in Mathlib's group.
`Ecdsa.verify_iff` then states when `Ecdsa.verify` accepts. R and S must be in range, and the key a point of the curve other than infinity. The equation of SEC 1 must hold in that group.

The package is not a proof of libsecp256k1's C code. That Core's `secp256k1_ecmult` computes the same group element stays a source-review claim ([the verifier](docs/soundness/cryptography.md#secp256k1-public-key-parser-and-cores-verifier)).

The root package does not require it, so a build of DogeLib does not check these theorems.
To check them, run `lake -d CurveProofs exe cache get` and `lake -d CurveProofs build --wfail` after `lake build --wfail` ([BUILDING.md](BUILDING.md#build-and-check)).
The Mathlib cache needs about 7 GB of disk.

## What is compared with Core

Each comparison below is finite, and it covers only the inputs that it sent ([B4](SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).

- **The full comparison.** `scripts/compare_core.py` sends 394,869 stream requests to `dogelib-oracle` and to pinned Core in CI, and it passes only with zero failures ([counts](docs/comparison-evidence.md#the-comparison)).
  The total includes requests with an unsupported Lean result and 12 checked harness refusals, which count as neither agreement nor disagreement.
  For `block.check_version`, the harness compares with a hand transcription of two branches of `src/validation.cpp` and does not run Core's function.
- **Mainnet replays.** CI replays mainnet heights 0 to 10,000 through `block.validate`. Recorded runs outside CI replay heights 0 to 145,000, and the ranges S, A to D, E1, E2, F and H from coin-set snapshots ([docs/comparison-evidence.md](docs/comparison-evidence.md)).
- **The rejection search.** The search of design record 0013 sends mutated blocks, coin sets and header plans to the oracle and to Core. Each reject site in its scope needs a directed case that both programs reject with the same reason, score and code ([docs/campaign.md](docs/campaign.md#the-rejection-search)).
  It found no disagreement between Core and DogeLib on the cases that it sent.
- **The bug-finding campaign.** The campaign of design record 0009 found no fault in Core or in DogeLib, and its regression fixtures come from planted faults ([docs/campaign.md](docs/campaign.md)).
- **The conformance corpus and the negative corpus.** They give requests and Core's expected results for nine mainnet ranges, and for 274 cases that Core rejects, with a checker. Another implementation can test itself against them ([docs/conformance.md](docs/conformance.md)).

[docs/reviews/README.md](docs/reviews/README.md) also records fourteen AI model reads of Lean definitions against Core source, each at the revision it names.
A read executes nothing, and it is not a human audit.

## Try it

This example builds the oracle and checks the Core-signed recovery-branch spend of the [signed-spend fixtures](tests/script/signed-spends/README.md) with `coreVerifier`.
It needs [elan](BUILDING.md), git and `jq`.
On a 16-core development machine, a cold `lake build dogelib-oracle` ran 267 Lake jobs in about 25 seconds on four CPUs (`taskset -c 0-3` and `LEAN_NUM_THREADS=4`).
That time excludes the download of the toolchain.

```bash
git clone https://github.com/dghelm/DogeLib && cd DogeLib
lake build dogelib-oracle
jq -c 'select(.id == "recovery") | {id, op: "script.verify_legacy", tx_hex, input_index,
       prevout_script_hex: .script_pubkey_hex, flags, checker: "transaction"}' \
  tests/script/signed-spends/recovery.jsonl | .lake/build/bin/dogelib-oracle
# {"id":"recovery","ok":{"result":"accepted","script_error":"OK"}}
```

Core's recorded verdict for this spend is also `OK`.
The [verifier section](docs/soundness/cryptography.md#secp256k1-public-key-parser-and-cores-verifier) states the step of `coreVerifier` that no theorem relates to Core.

An implementer can run the short range of the conformance corpus in the same way.
The fetch downloads and checks the assets, and the oracle takes about 90 seconds:

```bash
python3 -I scripts/conformance.py fetch short
python3 -I scripts/range_results.py --range short --request build/conformance/short/request.json \
  --blocks build/conformance/short/fixture/blocks.bin --output build/conformance/short/results.jsonl \
  .lake/build/bin/dogelib-oracle
python3 -I scripts/check_range_results.py build/conformance/short/results.jsonl tests/conformance/ranges/short/expected.jsonl
```

[docs/conformance.md](docs/conformance.md#run-a-range) says how to run a range with another program.

## Proposed revisions

A proposed revision states a rule change apart from the baseline, through the framework `DogeLib.Proposals.Framework`.
Its compatibility theorems cover one Script evaluation, one transaction input, or one block (or block connection for a list), not the network.
The public proposal `RelativeLockTime` states BIP 68, BIP 112 and BIP 113, and DogeLib takes no position on its activation ([proposals](docs/soundness/proposals.md)).
The public proposal `No64ByteTransactions` states one rule of BIP 54: no transaction of a block has a base serialization of exactly 64 bytes. DogeLib takes no position on its activation.

The public proposal `AuxPowCoinbaseBranchBound` states a bound of 30 hashes on the coinbase branch of an AuxPoW. It has the rule, a block-level soft-fork theorem and theorems for a path of headers on a header index. The proposal executable names it, and its runs on seven mainnet ranges up to height 5,050,000 change no block. No header of mainnet heights 371,337 to 6,400,000 has a coinbase branch of more than 14 hashes. Dogecoin Core's code at the pin accepts one made header with a mined parent header and a coinbase branch of 31 hashes, which the rule rejects. DogeLib takes no position on its activation.

## Status

DogeLib follows Dogecoin Core `v1.14.9` at commit `e0a1c15` with Lean `v4.36.0` ([SOURCES.md](SOURCES.md)).
The root Lake package uses Lean core with no external dependencies.
The optional package `Refinement/` owns Aeneas and Mathlib, and the optional package `CurveProofs/` requires Mathlib at the same revision ([BUILDING.md](BUILDING.md)).

| Area | Implemented scope | Detail |
| --- | --- | --- |
| Serialization and transactions | Codecs, bounded readers, wire formats, txid and wtxid, `CheckTransaction`, legacy sigops and legacy sighash | [coverage](docs/coverage/serialization-and-transactions.md) |
| Cryptography and signatures | SHA-1, SHA-256, RIPEMD-160, HMAC, PBKDF2, scrypt, secp256k1 ECDSA, the key parser and `coreVerifier`. `CurveProofs` proves the group law of the Lean arithmetic. Agreement with `secp256k1_ecmult` rests on source review and finite comparison | [coverage](docs/coverage/cryptography.md) |
| Work, headers and AuxPoW | Targets, DigiShield retarget, median time past, headers, Merkle roots, Merkle branches, partial Merkle trees, AuxPoW, header sequences and header paths | [work](docs/coverage/work.md), [blocks](docs/coverage/blocks.md) |
| Mainnet block validation | Subsidy, version bits, `CheckBlock`, `ContextualCheckBlock`, coin sets, `CheckTxInputs`, `ConnectBlock`, `validateBlock` on supplied state and `validateChain` on a supplied list of blocks | [coverage](docs/coverage/blocks.md) |
| Legacy Script | `EvalScript`, `VerifyScript` with P2SH, `verifyLegacySpend` and worked properties | [coverage](docs/coverage/script.md) |
| Proposed revisions | The framework, `RelativeLockTime`, `No64ByteTransactions` and `AuxPowCoinbaseBranchBound` | [coverage](docs/coverage/proposals.md) |
| Refinement and oracles | Packed codecs, the Rust CompactSize reader, `dogelib-oracle` and `dogelib-proposal-oracle` | [docs/oracle.md](docs/oracle.md) |

[COVERAGE.md](COVERAGE.md#operations) gives the evidence for each operation, and [ROADMAP.md](ROADMAP.md) records completed milestones and open work.

## Documents

| Reader need | Document | Contents |
| --- | --- | --- |
| Scope and status | [COVERAGE.md](COVERAGE.md) | Compact status matrix with links to per-area files under `docs/coverage/` |
| Scope and status | [ROADMAP.md](ROADMAP.md) | Completed milestones, open work, and project decisions |
| Scope and status | [SOURCES.md](SOURCES.md) | Pinned reference revisions and source-to-operation mappings |
| Trust and proofs | [SOUNDNESS.md](SOUNDNESS.md) | Trust gaps A to D and index to per-area files under `docs/soundness/` |
| Trust and proofs | [docs/reviews/README.md](docs/reviews/README.md) | Fourteen AI model reads against Core source, each at the revision it names (not human audits) |
| Trust and proofs | [docs/in-practice.md](docs/in-practice.md) | Worked examples: vetting a soft fork, Merkle duplication, and Core disagreements |
| Use DogeLib | [docs/consuming.md](docs/consuming.md) | Pin a release, choose the library to import, and the limits that a consumer inherits |
| Oracle and Core tests | [docs/oracle.md](docs/oracle.md) | Wire format `dogelib-oracle/1`, 40 operations, and proposal hooks |
| Oracle and Core tests | [docs/core-harness.md](docs/core-harness.md) | Core harness build, boundary contract, and comparator mechanics |
| Oracle and Core tests | [docs/comparison-evidence.md](docs/comparison-evidence.md) | Finite stream counts, mainnet replays, snapshot ranges, impact runs and the recorded rejection search |
| Oracle and Core tests | [docs/campaign.md](docs/campaign.md) | Differential campaign and rejection search: driver, reducers, triage, node replay and recorded results |
| Oracle and Core tests | [docs/conformance.md](docs/conformance.md) | Conformance and negative corpus formats, range requests, expected results and the checker |
| Build and contribute | [BUILDING.md](BUILDING.md) | Build, check, kernel replay, Core comparison, and validation report commands |
| Build and contribute | [ARCHITECTURE.md](ARCHITECTURE.md) | Lake libraries, import boundaries, layers, and proposal contract card |
| Build and contribute | [CONTRIBUTING.md](CONTRIBUTING.md) | Contribution and review policy |
| Build and contribute | [AGENTS.md](AGENTS.md) | Checks table, files to update, and pull-request rules |
| Build and contribute | [docs/agents.md](docs/agents.md) | Optional lane worktrees for several agents at once |
| Build and contribute | [WRITING.md](WRITING.md) | The writing standard |
| Build and contribute | [docs/release.md](docs/release.md) | Release checklist |
| Background | [docs/design/](docs/design/) | Frozen design records |

## Security

[SECURITY.md](SECURITY.md) says how to report a defect of DogeLib or a suspected security problem in Dogecoin Core privately.

## License

DogeLib's own material is distributed under the MIT licence, in [LICENSE](LICENSE).
Material from other projects keeps its own licence, as each adapted file and [CONTRIBUTING.md](CONTRIBUTING.md#material-from-other-projects) state.
