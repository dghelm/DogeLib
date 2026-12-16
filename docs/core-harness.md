# The Core harness and comparators

This document describes the Dogecoin Core harness, its boundary with `dogelib-oracle`, its response projections and the comparison tools.
See [docs/oracle.md](oracle.md) for the `dogelib-oracle/1` wire format and [docs/comparison-evidence.md](comparison-evidence.md) for recorded comparison counts and replays.
See [docs/soundness/oracle-and-harness.md](soundness/oracle-and-harness.md) for the Gap B4 trust boundaries.

## Operation boundary

- Boundary:
  - The comparison and campaign drivers invoke both the Lean oracle and the Core harness over JSONL.
  - Both executables live in this repository and run as separate operating-system processes.
- Owns:
  - The oracle specification owns the `dogelib-oracle/1` wire format and its JSON record schema.
  - The Core harness owns the `dogelib-oracle/1-core-projection` format and its build stamp.
  - The block-validation layer owns the `dogelib-coins/1` snapshot record layout and manifest fields.
  - The caller owns request streams, network choices, `u32` and `u64` inputs, and data files.
- Operations:
  - The oracle answers 38 pure and stateful operations over `dogelib-oracle/1` on standard input.
  - The proposal executable adds revision hooks for block validation and contextual body checks.
  - The Core harness answers 39 operations through pinned Dogecoin Core C++ code on each request.
  - The comparator self-test wraps the oracle as a stand-in harness and injects response mutations.
- Laws:
  - On supported inputs in the comparison domain, both programs agree on verdicts and digests.
  - No machine-checked theorem equates the Lean specification, the compiled binary or the Core C++ binary.
  - The trust model documents the foreign boundary, compiler, runtime and digest-collision assumptions.
- Failure:
  - A response object carries either an `ok` result or an `error`. Its `kind` selects its other fields ([errors](oracle.md#errors)). For example, a request error has a free-text `message` and no `reason`.
  - A serialization error in a block stops evaluation before any consensus check of that block.
    `block.validate` reads and validates its blocks one at a time, from `blocks_hex` or from `blocks_file`. So a decoding error in a later block can come after the consensus checks of earlier blocks.
  - Adapter errors report resource, view or domain limits and are separate from consensus rejection.
  - An unmapped Core exception or mismatch ends the harness with exit status 3 and fails the run.
  - Outside checked flag-dependency refusals, any request error from either program fails comparison.
- Guarantees:
  - Agreement shows that the compiled Lean binary and Core match on the compared requests.
  - Agreement covers only the tested stream and does not imply equivalence on untested inputs.
  - An unsupported Lean capability excludes verdict comparison and implies no consensus rejection.
- Assumes:
  - Both programs run against the pinned Core revision, Boost 1.70.0 and generic scrypt without SSE2.
  - Snapshot comparisons assume that the start snapshot matches Core's coin set at its height.
  - Double SHA-256 coin-set digests assume collision resistance to conclude equal coin sets.
  - Bisection assumes that each request produces the same response regardless of prior requests.
- Readings:
  - Core asserts script flag dependencies, so the harness refuses unsafe flags ([D3][d3-flags]).
  - Core adds `int64_t` amounts unchecked, so the oracle stops before overflow ([D114][d114-sums]).
  - Core adds 7,200 to adjusted time, so inputs stay at most `INT64_MAX - 7200` ([D72][d72-time]).
  - Witness serialization is wire-only because witness rules stay inactive ([D36][d36-witness]).

[d3-flags]: https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/script/interpreter.cpp#L1508-L1520
[d114-sums]: https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L1783-L2009
[d72-time]: https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/timedata.cpp
[d36-witness]: https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3002-L3008

## The Core harness

`harness/core/core_oracle.cpp` answers the same requests by running Dogecoin Core's own code.
It is built against Core v1.14.9 at commit `e0a1c15`, the pin in [SOURCES.md](../SOURCES.md).
`scripts/compare_core.py` runs the harness and the oracle on one stream of requests and requires their responses to agree.

CI runs workflow `core` with seven jobs: `self-test`, `compare`, `third-ranges`, `csv-forced`, `impact`, `size-impact` and `conformance`.
The first two run the comparator self-test, and the Core comparison with the campaign and the rejection search.
`third-ranges` runs the range self-test of [the third program](#the-third-program).
`csv-forced` runs the forced-CSV comparison of `RelativeLockTime`, and `impact` runs the historical impact checks.
`size-impact` runs the two impact runs of `No64ByteTransactions`.
The job `conformance` runs the oracle on the short range and range D of the conformance corpus, and on the groups of the negative corpus.

```bash
lake build dogelib-oracle
scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness
python3 -I scripts/test_compare_core.py .lake/build/bin/dogelib-oracle
python3 -I scripts/compare_core.py .lake/build/bin/dogelib-oracle build/core-harness/core-oracle
```

The build also produces `core-signer`, a fixture generator that calls Core's `SignatureHash`, `CKey::Sign` and `VerifyScript`.
Its fixed private keys are public test data.
[Signed recovery-template fixtures](../tests/script/signed-spends/README.md) record its inputs, signatures, Core verdicts and reproduction commands.
`core-signer --fixed-digest` generates the [fixed-digest fixtures](../tests/script/signed-spends/README.md#fixed-digest-spends) of the same directory.
It runs outside the oracle comparison loop.

The build script exports the pinned commit from the clone with `git archive`.
The clone must contain that commit, but its working tree may be at any other.
It configures Core as `scripts/build_core_node.sh` does, with the daemon enabled and no wallet, GUI, tests or ZMQ.
It builds Core's server, common, utility, consensus, cryptography, UniValue, LevelDB and secp256k1 libraries, and never links `dogecoind`.
It needs autoconf, automake, libtool, pkg-config and the development files of OpenSSL and libevent (`libssl-dev` and `libevent-dev` on Ubuntu).

`scripts/core_boost.sh` supplies Boost 1.70.0 for both build scripts: it downloads the archive, checks its SHA-256 and builds five libraries into `<build-dir>/boost`.
`BOOST_ROOT` selects an installed Boost, and `BOOST_ARCHIVE` names a local copy of the archive.

The harness links the libraries of `dogecoind` in the order of `dogecoind_LDADD` (`src/Makefile.am`, lines 395 to 408), with Boost, OpenSSL and libevent.
`harness/core/core_validation.cpp` includes Core's `src/validation.cpp` and `src/timedata.cpp` as text.
The compiler sees both files unchanged, and the unit can name what they keep internal:

- The static function `AcceptBlockHeader`.
- The sets `gFailedBlocks` and `setDirtyBlockIndex` of the anonymous namespace.
- The static variable `nTimeOffset`.

The unit defines every symbol of both files, so the link takes neither `validation.o` nor `timedata.o` from the server library.
Its five functions contain no validation logic.
The server library brings in Core's network, RPC, database and memory-pool objects.
The harness runs none of that code: it opens no database, starts no thread and creates no data directory.

`core-signer` keeps its earlier link.
It uses the objects of `pow.cpp`, `chain.cpp`, `dogecoin.cpp`, `chainparams.cpp`, `chainparamsbase.cpp`, `auxpow.cpp` and `checkpoints.cpp`, compiled apart from the server library.
Function and data sections, with linker garbage collection, discard unrelated functions and their dependencies.
That link assumes GNU ld for `--gc-sections`, as Linux CI does.
These pinned sources supply the work functions and parameter constructors:

| Source | Role |
| --- | --- |
| [D17, `src/pow.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/pow.cpp) | `GetNextWorkRequired` |
| [D35, `src/chain.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chain.cpp) | `BuildSkip`, `GetAncestor` and the skip-height guard |
| [D6, `src/dogecoin.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp) | `CalculateDogecoinNextWorkRequired` and minimum-difficulty permission |
| [D14, `src/chainparams.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparams.cpp) | Network parameter records, `SelectParams` and `GetConsensus` |
| [D67, `src/checkpoints.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/checkpoints.cpp) | `Checkpoints::GetLastCheckpoint` |
| [D39, `src/chainparamsbase.cpp`](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparamsbase.cpp) | `SelectBaseParams`, called by `SelectParams` |

## What the harness runs

Each row maps one harness operation to the Dogecoin Core code it calls and to its citations in [SOURCES.md](../SOURCES.md).

| `op` | Core's code | Sources |
| --- | --- | --- |
| `auxpow.check` | `CAuxPow::check` on a payload that Core's stream code reads | D41 and D54, the full-header and payload readers. D55, `CAuxPow::check`. D6, `CheckAuxPowProofOfWork`. D14, `GetConsensus`. D33, only the two version gates, with D10's `IsLegacy` and `IsAuxpow`. `harness/core/auxpow_fixtures.inc` adapts D56's deterministic construction and runtime-mined cases, and checks their exact bytes and verdicts. |
| `block.check` | `SelectParams` for mainnet, then `CheckBlock` on a `CBlock` that Core's stream code reads from the request, with the two flags of the request. Then `GetLegacySigOpCount` for each transaction, `GetSerializeSize` in base mode and `GetHash` | D14, D21, D106, D108 |
| `block.check_pow` | `SelectParams`, `Params().GetConsensus(selection_height)`, then `CheckAuxPowProofOfWork` with generic scrypt | D41 and D54, the full-header and payload readers. D55, `CAuxPow::check`. D6, `CheckAuxPowProofOfWork`. D14, `GetConsensus`. D33, only the two version gates, with D10's `IsLegacy` and `IsAuxpow`. `harness/core/auxpow_fixtures.inc` adapts D56's deterministic construction and runtime-mined cases, and checks their exact bytes and verdicts. |
| `block.check_version` | `Params().GetConsensus(selection_height)` for `fAllowLegacyBlocks`, then the two version gates of `ContextualCheckBlockHeader` through Core's `IsLegacy` and `IsAuxpow` | D41 and D54, the full-header and payload readers. D55, `CAuxPow::check`. D6, `CheckAuxPowProofOfWork`. D14, `GetConsensus`. D33, only the two version gates, with D10's `IsLegacy` and `IsAuxpow`. `harness/core/auxpow_fixtures.inc` adapts D56's deterministic construction and runtime-mined cases, and checks their exact bytes and verdicts. |
| `block.contextual_check` | `ContextualCheckBlockHeader` on index entries that the harness builds from the request | D33, `ContextualCheckBlockHeader`, lines 3066 to 3119. D67 and D69 for the checkpoint state |
| `block.contextual_check_body` | `SelectParams` for mainnet, then `ContextualCheckBlock` on a `CBlock` that Core's stream code reads, with a predecessor that the harness builds from the chain. `VersionBitsState` reads the aligned boundary's median time, and the harness seeds `THRESHOLD_FAILED` at a boundary at or after the CSV timeout. With `force_csv_active`, the harness seeds `THRESHOLD_ACTIVE` for CSV, a state that no mainnet chain reaches ([the forced CSV state](#core-with-the-csv-state-forced-to-active)) | D14, D102, D103, D110 |
| `block.header.read` | `CBlockHeader` read from a `CDataStream` in the requested stream mode | D41 and D54, the full-header and payload readers. D55, `CAuxPow::check`. D6, `CheckAuxPowProofOfWork`. D14, `GetConsensus`. D33, only the two version gates, with D10's `IsLegacy` and `IsAuxpow`. `harness/core/auxpow_fixtures.inc` adapts D56's deterministic construction and runtime-mined cases, and checks their exact bytes and verdicts. |
| `block.header_sequence` | `AcceptBlockHeader` once for each header, which calls `CheckBlockHeader`, `ContextualCheckBlockHeader` and `AddToBlockIndex`, on an index that the harness builds from the request | D33, `AcceptBlockHeader`, lines 3205 to 3267, which calls `CheckBlockHeader`, `ContextualCheckBlockHeader` and `AddToBlockIndex`. D35, `BuildSkip`. D103, the state that the textual include reaches |
| `block.subsidy` | `SelectParams` for mainnet, then `GetDogecoinBlockSubsidy` with `Params().GetConsensus(height)` for each case, as `ConnectBlock` calls it (D101, line 1996) | D14, D101, D104 |
| `block.validate` | `SelectParams` for mainnet. Then, for each block that Core's stream code reads: `CheckBlockHeader` when `check_pow` is true, `ContextualCheckBlockHeader`, `CheckBlock`, `ContextualCheckBlock`, and `ConnectBlock` with `fJustCheck` true on a new `CCoinsViewCache` over the carried set. The first two do not run for the genesis hash. `UpdateCoins` on a second cache gives the changes of an accepted block ([choices](#block-validation-in-the-harness)) | D33, `CheckBlockHeader` and `ContextualCheckBlockHeader`. D106, `CheckBlock`. D110, `ContextualCheckBlock`. D114, `ConnectBlock`. D113, `CCoinsViewCache`, `UpdateCoins` and the coin view. D116, `InitSignatureCache`. D35, `BuildSkip` and `GetAncestor`. D102 and D103, the version-bits cache and the state that the textual include reaches |
| `block.version_bits_state` | `SelectParams` for mainnet, then `VersionBitsState` for CSV and SegWit on a `CBlockIndex` chain that the harness builds from the request, with an empty version-bits cache. The consensus parameters are those of the height after the last entry | D14, D100, D102 |
| `compactsize.encode` | `WriteCompactSize` into a `CDataStream` | D1, `WriteCompactSize` and `ReadCompactSize`. D21, `CDataStream` |
| `compactsize.read` | `ReadCompactSize` from a `CDataStream` | D1, `WriteCompactSize` and `ReadCompactSize`. D21, `CDataStream` |
| `hash.hash160` | `CHash160::Write` and `Finalize` | `src/crypto/ripemd160.cpp`, `CRIPEMD160::Write`, `Finalize`. D8, `CHash160::Write`, `Finalize`. `src/crypto/sha1.cpp`, `CSHA1::Write`, `Finalize`. All at the Dogecoin pin. |
| `hash.ripemd160` | `CRIPEMD160::Write` and `Finalize` | `src/crypto/ripemd160.cpp`, `CRIPEMD160::Write`, `Finalize`. D8, `CHash160::Write`, `Finalize`. `src/crypto/sha1.cpp`, `CSHA1::Write`, `Finalize`. All at the Dogecoin pin. |
| `hash.sha1` | `CSHA1::Write` and `Finalize` | `src/crypto/ripemd160.cpp`, `CRIPEMD160::Write`, `Finalize`. D8, `CHash160::Write`, `Finalize`. `src/crypto/sha1.cpp`, `CSHA1::Write`, `Finalize`. All at the Dogecoin pin. |
| `header.encode` | `CPureBlockHeader` written to a `CDataStream` | D10, `CPureBlockHeader::SerializationOp`. D21, `CDataStream`. D40, `CPureBlockHeader::GetHash`. |
| `header.hash` | `CPureBlockHeader::GetHash` | D10, `CPureBlockHeader::SerializationOp`. D21, `CDataStream`. D40, `CPureBlockHeader::GetHash`. |
| `header.read` | `CPureBlockHeader` read from a `CDataStream` | D10, `CPureBlockHeader::SerializationOp`. D21, `CDataStream`. D40, `CPureBlockHeader::GetHash`. |
| `merkle.branch` | `ComputeMerkleBranch`, with a `uint32_t` position (at most 2^31 internal-order leaves) | D42, `ComputeMerkleBranch` (lines 139 to 143) and `MerkleComputation`. |
| `merkle.compute` | `ComputeMerkleRoot`, including its `mutated` output argument (at most 2^31 internal-order leaves) | D42, `ComputeMerkleRoot` and `MerkleComputation`, with at most 2^31 internal-order leaves. |
| `merkle.partial_tree_build` | The constructor `CPartialMerkleTree(vTxid, vMatch)`, then its serialization. The harness refuses an empty list, a short mask and more than 2^30 IDs before the call | D120, the constructor (lines 134 to 146). D121, `SerializationOp` (lines 87 to 105). |
| `merkle.partial_tree_extract` | A `CPartialMerkleTree` read from a `CDataStream` that it must use up, then `ExtractMatches` on new vectors. A null root gives `extracted` false and no match | D120, `ExtractMatches` (lines 150 to 181). D121, `SerializationOp`. |
| `merkle.root_from_branch` | `ComputeMerkleRootFromBranch`, with a `uint32_t` index and internal-order hashes | D42, `ComputeMerkleRootFromBranch` (lines 145 to 156). |
| `pubkey.verify` | `CPubKey::Verify`, with storage-order `uint256` digest bytes | D50 |
| `script.eval` | `EvalScript` with the caller stack and flags, `BaseSignatureChecker` and `SIGVERSION_BASE` | D3, `EvalScript` with `SIGVERSION_BASE`. D25, `BaseSignatureChecker`. |
| `script.read_op` | `CScript::GetOp` on the exact script bytes, with iterator `begin() + cursor` | D24 |
| `script.verify_legacy` | `VerifyScript` with a null witness and the selected `BaseSignatureChecker` or `TransactionSignatureChecker`. `CPubKey::Verify` and `ECCVerifyHandle` use libsecp256k1 | D3, `VerifyScript` and `TransactionSignatureChecker`. D25, `BaseSignatureChecker`. D50, `CPubKey::Verify` and `ECCVerifyHandle`. |
| `scrypt.hash` | `scrypt_1024_1_1_256_sp_generic` (generic scrypt, `--disable-scrypt-sse2`) | D40 and D61, `scrypt_1024_1_1_256_sp_generic`, with its output bytes. D62 supplies the five independent digest vectors. |
| `sighash.legacy` | `tx_hex` read as by `tx.decode_base`. Then `SignatureHash` with amount 0 and `SIGVERSION_BASE` | D3, `SignatureHash` with `SIGVERSION_BASE` |
| `tx.check` | `CheckTransaction` on a `CTransaction` that Core's stream code reads from the request in the mode of the request. Then `GetLegacySigOpCount` and `GetSerializeSize` in base mode | D4, D21, D106 |
| `tx.decode_base` | `CMutableTransaction` read from a `CDataStream` with `SERIALIZE_TRANSACTION_NO_WITNESS`, then a check that the stream is empty. The transaction written back to a stream of the same version, and `CTransaction::GetHash` | D4, `UnserializeTransaction` and `SerializeTransaction`, with `SERIALIZE_TRANSACTION_NO_WITNESS`. D23, `CTransaction::ComputeHash`. D11, `base_blob::GetHex` |
| `tx.decode_witness` | `CMutableTransaction` read from a `CDataStream` without `SERIALIZE_TRANSACTION_NO_WITNESS`, requiring an empty stream. Writes with witness data allowed and calls `CTransaction::HasWitness`, `GetHash` and `GetWitnessHash` | D4, `UnserializeTransaction`, `SerializeTransaction` and `CTransaction::HasWitness`, without `SERIALIZE_TRANSACTION_NO_WITNESS`. D23, `CTransaction::GetHash` and `GetWitnessHash`. D11, `base_blob::GetHex` |
| `tx.read_base` | `CMutableTransaction` read from a `CDataStream` whose version has `SERIALIZE_TRANSACTION_NO_WITNESS`, so `UnserializeTransaction` reads base mode | D4, `UnserializeTransaction` and `SerializeTransaction`, with `SERIALIZE_TRANSACTION_NO_WITNESS`. D23, `CTransaction::ComputeHash`. D11, `base_blob::GetHex` |
| `tx.read_witness` | `CMutableTransaction` read from a `CDataStream` without `SERIALIZE_TRANSACTION_NO_WITNESS`. Writes with witness data allowed and calls `CTransaction::HasWitness`, `GetHash` and `GetWitnessHash` | D4, `UnserializeTransaction`, `SerializeTransaction` and `CTransaction::HasWitness`, without `SERIALIZE_TRANSACTION_NO_WITNESS`. D23, `CTransaction::GetHash` and `GetWitnessHash`. D11, `base_blob::GetHex` |
| `work.calculate_next` | `SelectParams`, `Params().GetConsensus(selection_height)`, then `CalculateDogecoinNextWorkRequired` on an explicit `CBlockIndex` | D6, `CalculateDogecoinNextWorkRequired`, lines 41–87. D14, `SelectParams` and `GetConsensus`. Known answers: D7, `get_next_work_*`, lines 123–210. |
| `work.get_compact` | `arith_uint256::GetCompact` | D13, `arith_uint256::SetCompact` and `GetCompact`, lines 204–245. Known answers: D16, `bignum_SetCompact`, lines 412–538. |
| `work.next` | `SelectParams`, candidate-height `GetConsensus`, then `GetNextWorkRequired` on linked `CBlockIndex` objects | D17, `GetNextWorkRequired`, lines 32–88. D18, `CBlockIndex`. D35, `BuildSkip` and `GetAncestor`, with `GetSkipHeight` only as a guard on suffix construction. D14, candidate-height parameters. |
| `work.set_compact` | `arith_uint256::SetCompact` | D13, `arith_uint256::SetCompact` and `GetCompact`, lines 204–245. Known answers: D16, `bignum_SetCompact`, lines 412–538. |

Core's consensus archive supplies `primitives/pureheader.cpp` and `consensus/merkle.cpp`.
The same archive contains `script/interpreter.cpp`, `script/script.cpp` and `script/script_error.cpp`.
Its cryptography archive supplies RIPEMD-160, SHA-256 and SHA-1.
The harness implements no replacement hash or Merkle algorithm.

The harness compares `work.next` only on contiguous views with enough history for the required retarget ancestor or recovery walk.
It rejects a request outside that domain before it calls Core.
Core can assert on a missing ancestor, and a truncated recovery walk can return a different result.
The comparison excludes every `work_view` fixture and checks those errors only against the oracle fixtures.
The oracle reads chain heights as `u32` and returns `work_view` with `height_out_of_range` from 2147483647.
The harness instead returns a `request` error for those heights, outside its caller domain.

The harness sets each supplied entry's `pprev`, `nHeight`, `nTime` and `nBits`.
It computes Core's `GetSkipHeight` only to decide whether to call `BuildSkip` within the supplied suffix.
When that destination precedes the suffix, the skip pointer stays null.
Core's `GetAncestor` then follows `pprev`, so this guard changes no result.
The traversal cannot diverge through a retained skip pointer because Core follows `pskip` only when its skip height is at least the target.
The `work missing skip traversal` comparison retargets from height 479 to ancestor 239 across height 256, whose skip pointer is null.

**Script.**
For `script.read_op`, the harness obtains the cursor from Core's iterator and derives `opcode` and `part` from the original opcode.

For `script.eval`, the harness calls Core's own `EvalScript` with `SIGVERSION_BASE` and `BaseSignatureChecker`.
That checker returns false for signature, locktime and sequence checks.
The harness uses this checker for either evaluation selection.
An unsupported Lean result makes no claim about Core's verdict on that request.

For `script.verify_legacy`, the harness calls Core's `VerifyScript` with a null witness and the selected checker.
`TransactionSignatureChecker` receives the immutable transaction, input index and amount zero, which legacy hashing does not use.
An `ECCVerifyHandle` lives for the request loop and initializes Core's verification context.
Pinned `src/pubkey.cpp`, `CPubKey::Verify` and `ECCVerifyHandle` (D50), use that context for key parsing and libsecp256k1 verification.
The harness signs nothing and does not call `ECC_Start`.
Core's binary and libsecp256k1 remain trusted runtime components, without a Lean refinement theorem.

Core asserts that WITNESS implies P2SH (D3, line 1519), and CLEANSTACK implies both P2SH and WITNESS (lines 1508 and 1509).
The harness rejects flag combinations that violate these dependencies as request errors, without changing flags.
The Lean oracle still reports those unsupported flags.

The comparator classifies these combinations as `harness-refused` only after complete base decoding, input bounds and script limits pass.
The classifier requires the operation's exact arguments, permits an optional `id`, and requires an integer `input_index`.
Earlier decode or adapter errors retain their ordinary comparison path.
The comparator requires a harness request error and an exact Lean unsupported-flags result, or fails the request.
A checked refusal counts as neither agreement nor disagreement.
A failed refusal check fails the run and stays outside the compared count.

**Header checks.**
For `block.check_version`, the Core harness reads the field from Core's `Params().GetConsensus(selection_height)`.
It transcribes the two branches from D33 and calls Core's own `IsLegacy` and `IsAuxpow` predicates.
It does not call the complete contextual validator, which needs chain state and checks other rules.

For the header proof-of-work predicates, Core returns only `valid`.
The comparator excludes only Lean's `diagnostic`, and compares Boolean verdicts without coercion.

For `block.contextual_check`, the harness refuses inputs outside its comparison domain before it calls Core's helpers.
The comparator checks `valid` and `reject_reason`, including signed base-version formatting such as `bad-version(0xffffff03)`.
It excludes only the Lean diagnostic.

**Header sequences.**
For `block.header_sequence`, the comparator compares every response field except `diagnostic`.
It compares all other fields first, including the failure position and accepted prefix.
It excludes `marked_failed_child` only for an agreed step-6 failed-ancestor rejection at `failed_at`.
The rejecting header's predecessor must have at least two distinct failed-list members among its ancestors.
The ancestry includes entries added in the accepted prefix.

Other rejection steps and accepted calls retain the mark comparison.
Duplicate members of the failed list do not satisfy that condition alone.
A failed member below an anchor is no ancestor under the finite-index convention.
All other fields remain comparable in the excluded-mark cases.

**Block validation totals and domain.**
For `block.validate`, the harness adds the amounts of the coins of its own `CCoins` entries, in 128-bit arithmetic.

The harness's sum is an `unsigned __int128`.
Before it adds an amount, the harness requires `MoneyRange`, so each amount is at most `MAX_MONEY`, 10^18 koinu, which is below 2^60.
For a set of fewer than 2^64 coins, the sum is below 2^124, so it cannot wrap.
The harness counts the coins in a `uint64_t` without a check, so the bound has that precondition.
The recorded set at the tip has 202,470,869 coins.
Part 7 of `scripts/test_core_pass.py` tests a set of 19,999,999,999,999,999,999 koinu in both programs. That is above 2^64, and a binary64 double does not hold it exactly.

For a request that starts at the genesis block, with the empty chain and no coins, the comparators also check the bound of `chain_issuance_bound`.
Both programs answer `block.subsidy` for each accepted height from 1, with the hash of the accepted block before it, and the subsidies must agree.
Each `set_value` must be at most the sum of the subsidies of the heights from 1 to its height.
The genesis block adds no coin, so its term is 0.
`scripts/compare_core.py --mainnet-blocks` reports a failure of this check as `ISSUANCE`, and `scripts/replay_blocks.py` checks it as its fifth step.

When the oracle ends a `blocks_hex` range at `out_of_domain_at`, the comparator sends the harness the request without that block and the blocks after it.
A file request has no `blocks_hex` list to shorten.
So the comparison fails if the oracle ends the range of a file at a block outside the arithmetic domain.

## How its responses differ

The harness answers a projection of `dogelib-oracle/1`, not the format itself:

- `--version` and `oracle.version` give the format `dogelib-oracle/1-core-projection`.
- `script.eval` and `script.verify_legacy` never return `unsupported` from the harness.
  It returns Core's verdict with the operation's checker, even when Lean reports an unsupported capability.
  An unmapped `ScriptError` stops the harness with an unmapped-Core error.
- For a truncated `script.read_op`, the harness derives `opcode` and `part` from the input and cursor.
  Core does not return these diagnostics.
- `tx.check` and `block.check` have no `diagnostic`. Core reports the reject reason, and not the Lean error or the position of a rejected transaction.
  The harness builds a new `CBlock` for each request, so `fChecked` is false at the call.
  It stops with an unmapped-Core error if that member is set.
- The block records of `block.validate` have no `diagnostic`, and `out_of_domain_at` is always null.
  Core has no test for the overflow of its sums, so the harness cannot report one.
- `block.subsidy` has no `redraws`, because Core does not report the rejected words.
  It has `boost_version` instead: the release of the Boost headers that Core's function was compiled with, such as `1.70.0`.
- `sighash.legacy` has no `preimage_hex`.
  `SignatureHash` hashes its preimage as it writes it and does not return it.
- `plan` is a label that the harness computes from the conditions of Core's two early returns, in `src/script/interpreter.cpp` lines 1225 to 1235.
  It is not observed from Core.
  If the label is `fixed_digest` and Core's digest is not the value one, the harness stops with exit status 3.
- The harness passes the hash type to Core's `int nHashType` as the same 32 bits, read as a two's complement value.
  It passes `input_index` to `unsigned int nIn` unchanged.
- Core reports a read error as a `std::ios_base::failure`.
  The harness maps four messages to `read` errors: `CDataStream::read(): end of data` to `truncated`, `non-canonical ReadCompactSize()` to `non_canonical`, `ReadCompactSize(): size too large` to `too_large`, and `Unknown transaction optional data` to `unknown_optional_data`.
  It accepts each message alone or followed by `: iostream error`, which libstdc++ appends.
  Any other exception stops the harness with exit status 3, so it fails the comparison.

The harness checks request arguments by the rules of [`docs/oracle.md`](oracle.md).
Twenty-two adapter-limit boundary requests check both programs against the documented expectations, including `adapter/resource_limit` errors.
Other argument checks have oracle fixtures but no Core comparison.

## Testing the proposal executable

See [the proposal executable](oracle.md#the-proposal-executable) for the `revision` wire contract.
The executable has one test, which needs no Dogecoin Core:

```bash
lake build dogelib-oracle dogelib-proposal-oracle proposal-test-oracle
python3 -I scripts/test_proposal_oracle.py .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle .lake/build/bin/proposal-test-oracle
```

The checks of a revision run in the test build, which names all four revisions.
`dogelib-proposal-oracle` refuses each example, and it writes the bytes of the test build on every request that names `RelativeLockTime`.

- Without `revision`, each proposal executable writes the bytes of `dogelib-oracle` on the 42 `block.validate` requests of the full comparison and on 34 requests with `blocks_file`. With `--mainnet-blocks build/mainnet-blocks`, the test adds the replay of mainnet heights 0 to 10,000.
- Without `revision`, each proposal executable also writes the bytes of `dogelib-oracle` on the 22 `block.contextual_check_body` requests of the comparison. With a revision and no activation height, each `revised` object has `active` false and the baseline verdict. The examples change no lock-time argument, so the same holds for them from height 0.
- `dogelib-oracle` refuses `revision`, and the proposal executable refuses 18 malformed values of it.
- With no activation height, each `revised` object has the verdict, the reject reason and the changes digest of its baseline record. The check covers the 119 block records of those 42 requests, for each revision.
- From height 0 on the same requests, the response without the `revised` objects is the baseline response. No block goes from rejected to accepted under the two revisions with a restriction theorem.
- One request of the comparison has five blocks that fail the five checks in Core's order. Each `revised` object names the check in `step`, and the transaction at 1 in `tx` for the duplicate inputs and for the missing coin.
- Eleven made blocks give `revised` objects that the test states by hand from the text of each rule. Each block stands on a committed rule-change block and spends a supplied coin. For eight of them the script of the coin holds the rule of an example. A negative operand of each rule changes an accepted block to rejected. The counterexample of the faulty variant changes a rejected block to accepted. Three blocks are for the sequence locks of `RelativeLockTime`, with a transaction of version 2. A height lock that is met leaves the block accepted. A height lock that is one block short gives the reason `bad-txns-nonfinal`. A time lock on a coin above the block gives `unsupported` with the reason `RelativeLockTime: coinAboveBlock`.

- Without `revision`, each proposal executable also writes the bytes of `dogelib-oracle` on 33 of those requests with their coins in a `coins_file`. With `--snapshot-request`, the test adds one range request from a snapshot, such as the short range, for `dogelib-proposal-oracle`. A request with a revision gives the same `revised` objects with `coins_file` as with `coins`.

## Historical impact tooling

`scripts/impact_run.py` runs a revision on a range of mainnet blocks in `dogelib-proposal-oracle`, or an example in the test build `proposal-test-oracle`.
The examples run on the short range alone.
It implements the self-test of [design record 0011](design/0011-mainnet-ranges.md), section 10.3, and the counts of [design record 0012](design/0012-relative-lock-time.md), section 10.3.

`impact_run.py request` writes the range request:

| Range | Heights | Coins at the start |
| --- | --- | --- |
| `genesis-10000`, `genesis-145000` | 0 to 10,000, and 0 to 145,000 | The empty set |
| `short`, `S` | 9,001 to 10,000, and 100,001 to 101,000 | The snapshot that the harness writes at 9,000 or 100,000, with its committed manifest |
| The configured ranges of design record 0011 | Section 4 of design record 0011 | The Core pass's snapshot at the range start, with its committed manifest. The request equals the request of `scripts/run_range.py` |

With `--corpus DIR`, `impact_run.py request` needs no snapshot.
It takes the range request that `scripts/conformance.py fetch` restored to DIR, and adds the path of the corpus's blocks file.
The coins of that request are the [restricted coins](conformance.md#the-coins) of the range, and not the whole coin set.
The expected end is the end digest of the committed expected results of the corpus.
The recorded runs of `No64ByteTransactions` on A, B, C, D, F and H have this request ([recorded runs](comparison-evidence.md#recorded-runs-of-no64bytetransactions)).

`scripts/impact_candidates.py` lists the candidate blocks of each range from that request, without DogeLib code ([the lists](../tests/proposals/impact/README.md)).
A candidate covers spends only.
The scripts of a spend are its `scriptSig`, the spent `scriptPubKey` and the P2SH redeem script.
A block is a candidate when a script of one of its spends holds the opcode of the revision.
A missing coin of a spend also makes a candidate.

For `RelativeLockTime`, a cutoff transaction of BIP 113 and a sequence candidate of BIP 68 also make a candidate.
A created `scriptPubKey` does not make its block a candidate.
The list is committed before the runs of its range.

`impact_run.py run` sends the request with `revision` and checks the response:

- The candidate list is committed, and it names the blocks file of the request by SHA-256.
- The response has one block record for each block of the blocks file, with its height and its hash, and `out_of_domain_at` is null.
- The baseline accepts every block. With `--baseline`, the response without the `revised` objects equals that response of `dogelib-oracle` to the same request.
- Case 1, with no activation height: each `revised` object has `active` false. It has the verdict, the reject reason and the changes digest of its block record.
- Case 2, from an activation height: every changed block is a candidate, and every change goes from accepted to rejected. An accepted block has the changes digest of the baseline.

A changed block is a block whose two verdicts differ. An unsupported result is not a change.

`impact_run.py check` runs the same checks on a saved response of `impact_run.py run`.

`scripts/test_impact.py` plants one candidate of each kind in a made block, in the form of a range request.
The kinds are `0xb9`, `0xb3`, `0xb2`, a sequence lock that is one block short, and a lock time at the median time past.
The scan lists each block, and the test build of the proposal executable rejects each one, which the baseline accepts.
The run check fails when the list leaves the block out.

The `revised` verdicts have no Core comparison, and an empty report is not a compatibility proof (design record 0011, section 10.4).
[Historical impact runs](comparison-evidence.md#historical-impact-runs) records the completed runs and their digests.

## Core with the CSV state forced to `ACTIVE`

This evidence has its own label: Core at `e0a1c15` with the CSV state forced to `ACTIVE`.
It is about the proposed revision `RelativeLockTime` alone. It is not a Core comparison of the baseline, and it is not evidence about mainnet.

Dogecoin Core 1.14.9 holds the code of BIP 113, BIP 112 and BIP 68.
Its version-bits state for CSV never becomes `ACTIVE` on a mainnet header chain whose headers pass `checkBlockHeader` (`csv_never_lockedIn`).

`block.contextual_check_body` and `block.validate` of the Core harness take one more argument, the Boolean `force_csv_active` ([design record 0012](design/0012-relative-lock-time.md), section 10.2 and decision 12).
With the value true, the harness seeds `THRESHOLD_ACTIVE` for CSV in Core's version-bits cache, at the boundary that the block reads.
Core's own `ContextualCheckBlock` then takes the median time past of the predecessor as the lock-time cutoff (D110, lines 3134 and 3135).
In `block.validate`, Core's own `ConnectBlock` also sets `SCRIPT_VERIFY_CHECKSEQUENCEVERIFY` (D114, lines 1906 to 1911), so opcode `0xb2` is `OP_CHECKSEQUENCEVERIFY`.
It also passes `LOCKTIME_VERIFY_SEQUENCE` to `SequenceLocks` (lines 1948 to 1959), so each transaction that is not a coinbase has the sequence locks of BIP 68.
No line of Core's source changes.

The harness seeds nothing for a block that is not applicable: one without a predecessor, or one whose header has the hash of the genesis block.
Below height 10,080 the aligned boundary is null, which is also the cache key of a block without a predecessor.
The harness clears the cache before and after each request.
With the argument, the `chain` must hold the eleven predecessors, or every predecessor below height 11, and the harness refuses a shorter chain.
`dogelib-oracle` and `dogelib-proposal-oracle` refuse the argument, and the harness and `dogelib-oracle` refuse `revision`.

```bash
python3 -I scripts/fetch_release_blocks.py
python3 -I scripts/relative_lock_time_candidates.py --check
python3 -I scripts/compare_csv_forced.py .lake/build/bin/dogelib-oracle .lake/build/bin/dogelib-proposal-oracle build/core-harness/core-oracle
```

`scripts/compare_csv_forced.py` sends each block to the harness with `force_csv_active`, and to the proposal executable with `RelativeLockTime` from activation height 1.
It compares the forced result of Core with the `revised` object: verdict, reject reason, score and reject code.

With `force_csv_active` true, `block.validate` of the harness runs each block twice on the state before it.
The first run has the seed, and its result is the object `forced` of the block record.
The second run has no seed. It gives the other fields of the record, and it alone carries the coin set and the chain to the next block.
So the response without its objects `forced` is the response of the request without the argument.

| Field of `forced` | Value |
| --- | --- |
| `valid`, `reject_reason`, `dos`, `reject_code` | The verdict of the five checks with the CSV state forced to `ACTIVE`, as in the block record. |
| `changes_digest_hex`, `spent`, `created` | For an accepted block, the digest and the counts of its coin changes. Null otherwise. |
| `unsupported` | Null, or one of `ancestorOutsideView`, `coinAboveBlock` and `heightOutOfDomain`: a read of `SequenceLocks` that is outside the model of the revision. Every other field is then null. |

A block that is not applicable gets no seed, and its `forced` object is the result without it.
The comparison reads `forced` against the `revised` object of the proposal executable: verdict, reject reason, score, reject code and the digest of the changes.

With the forced state, Core's `ConnectBlock` also runs `SequenceLocks` of BIP 68 (D114, lines 1948 to 1959), which the revision has as `sequenceLocks`.
Each of the 36 made blocks of the opcode passes that test, in Core and in the revision: its coin is far below the block, or its lock is 0.

Three reads of `SequenceLocks` are outside the model of the revision (design record 0012, section 6.3), and the harness does not let Core make them.

| `unsupported` | Read |
| --- | --- |
| `heightOutOfDomain` | An input with a lock spends a coin at a height from 2^31 - 65535. Core computes `c + n - 1` from the left in `int`, and `c + 65535` can then overflow. |
| `coinAboveBlock` | A time lock on a coin above the block. For a coin one block above, Core reads the median time past of the block itself. For a higher coin, `GetAncestor` returns null, and Core dereferences it. |
| `ancestorOutsideView` | A time lock whose ancestor, or one of its ten predecessors, is below the supplied chain. |

Before the forced `ConnectBlock`, the harness scans the block in the order of the revision: the transactions in block order, the inputs in input order, and for one input the order of the table.
On the first such read it does not run `ConnectBlock` with the seed. The object `forced` then has that name in `unsupported`, and no verdict.
The comparison requires the verdict `unsupported` of the `revised` object, with the same reason.
So for these blocks the comparison checks that the two programs draw the limit of the model at the same place. It is no comparison of a verdict, because Core gives none.
For a coin one block above the block, Core has a defined result, which neither program gives.

The scan follows the lookup of the inputs on a second cache, and it ends at a transaction whose inputs are missing.
At a transaction that would overwrite unspent outputs of its own transaction ID, the scan clears the entry and goes on, as Core's `ConnectBlock` does when its own cache lacks the entry.
It does not follow the other exits of `ConnectBlock`: BIP30, the scripts, the count of signature operations and the amounts of an earlier transaction, and an earlier transaction that fails its own sequence lock.
So it can name a read on a block that Core would reject before that read, where the revision gives the rejection. The comparison then fails, and it sends no such block.
For example, let the transaction at 1 have a height lock that is one block short, and the transaction at 2 a time lock on a coin above the block. The scan names `coinAboveBlock`, and the revision rejects the transaction at 1.

[Forced-CSV results](comparison-evidence.md#core-with-the-csv-state-forced-to-active-results) records the request counts, made-block totals and mainnet counts of this comparison.

## Block validation in the harness

`block.validate` keeps state in the harness for the length of one request: a block index, a coin set, and Core's version-bits cache.
`harness/core/core_block_validate.inc` holds the code.
Every verdict comes from Core's five functions.
The code builds their inputs, and makes these choices (design record 0010, section 5):

- **Script checks.** `nScriptCheckThreads` is 0 and `hashAssumeValid` is null, which are Core's values before `init.cpp` reads the node's options. So `ConnectBlock` checks every script of every input, in input order, with no check queue (D114, lines 1827 to 1849 and 1924).
  `main` calls `InitSignatureCache`, because `ConnectBlock` stores accepted signatures in that cache.
- **`fJustCheck`.** `ConnectBlock` runs with `fJustCheck` true on a new `CCoinsViewCache` over the carried set. With that flag it calls `CheckBlock` with both flags false (line 1804), and it returns before it writes undo data or the transaction index (line 2009).
- **Commit.** After an accepted block, the harness calls `SetBestBlock` and `Flush` on the cache, because `fJustCheck` returns at line 2009, before `SetBestBlock` (line 2035). After a rejected block, the cache is discarded, because `UpdateCoins` runs before the coinbase check (lines 1988 and 1996).
- **The carried set.** The set is a `CCoinsView` over a `std::map`, as `CCoinsViewTest` of Core's `src/test/coins_tests.cpp`, without that class's random choices. A flush erases an entry that is pruned. With `coins_db`, the set is in Core's `CCoinsViewDB` instead ([the Core pass](#the-core-pass)).
- **The block index.** The harness builds one `CBlockIndex` for each entry of `chain` and for each accepted block, with Core's skip list where the skip target is inside the chain. `mapBlockIndex` holds the entry of the last accepted block alone, which `CheckInputs` reads for the spend height (lines 1407 to 1411).
- **The BIP34 ancestor.** `ConnectBlock` reads the hash of the ancestor at `BIP34Height` (line 1877). Inside the supplied chain, the entry of that height gets the supplied hash. Below the chain, the oldest entry gets a predecessor that is its own predecessor and skip entry, as for `block.header_sequence`, so that `GetAncestor` returns it for every lower height.
- **Refusals.** The harness refuses a request whose chain is too short for Core's other reads: the median time, the retarget history, and the aligned version-bits boundary with its ten predecessors. So Core never reads the added predecessor as history.
- **Version bits.** Below the CSV start, Core's walk stops at the aligned boundary. From the CSV start on, Core's own walk runs (*The CSV window* below). The harness seeds `THRESHOLD_FAILED` for CSV and SegWit only for a short history. That is a chain that does not reach the base of the walk, at a boundary at or after the CSV timeout. The harness seeds only where Core's cache holds no state. The seed assumes that no boundary of the history is `LOCKED_IN` or `ACTIVE` (design record 0010, decision 3), as the oracle does ([the CSV window](oracle.md#the-csv-window)).
- **The CSV window.** From the CSV start on, Core's `VersionBitsState` walks back one period at a time. It stops at a boundary whose median time is below the CSV start, or at the null boundary below the first period. It counts the versions of the blocks above that boundary (`versionbits.cpp`, lines 24 to 106). So the chain must reach the boundary and its ten predecessors, or height 0 for the null boundary. Each supplied entry above it needs a `version`. A short history before the CSV timeout is a request error, and so is an entry without a version when the walk reaches its base. A short history past the timeout reads no version, and gets the seed of *Version bits* above. Each accepted block has the version of its header.
- **Restored state.** Every exit clears `mapBlockIndex` and the version-bits cache, and restores `fCheckpointsEnabled` and the mock time.
- **Snapshots.** With `coins_file`, the harness loads every record of the snapshot into the carried set, and reports the digest and the number of the records. Its checks and their order are those of the oracle's reader.

The harness alone takes more arguments ([design record 0011](design/0011-mainnet-ranges.md), section 3.2):

- `snapshot_heights` with `snapshot_dir`: a list of heights in increasing order, and the path of a directory. After the accepted block at each listed height, the harness writes the carried set as the snapshot `coins-<height>.bin` in that directory. It writes a temporary file first and renames it.
- `digest_heights`: a list of heights in increasing order. After the accepted block at each listed height, the harness computes the digest of the whole set.
- `version_bits_heights`: as in the oracle. The predecessor at each listed height can be the supplied one or an accepted block. The harness reports Core's `VersionBitsState` of CSV and SegWit for the block after it, with the checks of the CSV window above.
- `coins_db`, `coins_db_cache_mb` and `coins_db_continue`: the coin database of the Core pass ([the Core pass](#the-core-pass)).

The result then has `snapshots`, `set_digests` and `version_bits_states`, one entry for each listed height that the request reached, in order.
Both programs take `version` in an entry of `chain` and `version_bits_heights` ([the CSV window](oracle.md#the-csv-window)).
An entry of `set_digests` has `height`, `set_digest_hex`, `set_coins`, `set_value`, and two values of Core's `GetUTXOStats` for the same set (`rpc/blockchain.cpp`, lines 874 to 905): `hash_serialized` and `transactions`.

`hash_serialized` is the hash in the byte order of the `gettxoutsetinfo` output. It covers the best block, and each transaction ID with the index, the amount and the script of each of its coins. It does not cover the height or the coinbase flag.
`transactions` is the number of transaction IDs with a coin.
An entry of `version_bits_states` has `height`, `csv` and `segwit`, with the names of `block.version_bits_state`.
An entry of `snapshots` has those fields, the hash of the block as `hash_hex` and `hash_display`, and `file`, `bytes` and `sha256` of the written file.
`scripts/snapshot_range.py` writes the manifest from that entry, after it computes each value again from the file.
The oracle returns a request error for the other arguments of this list.

One function of the harness, `visitSet`, walks the carried set, one `CCoins` entry at a time in the order of the transaction IDs.
The digest of the whole set and the snapshot writer read the set through it alone.

The harness reads the changes of an accepted block from a second `CCoinsViewCache` over the set before the block.
For each transaction in order, it reads the entry of each input, calls Core's `UpdateCoins`, and reads the new entry.
So the spent and created coins are Core's own entries, as they are just before and just after each transaction.
The harness then requires that the second cache and the cache of `ConnectBlock` hold equal entries for every transaction ID that the block names.
It stops with exit status 3 if they differ.

### The Core pass

[Stage 0](comparison-evidence.md#measurements-for-the-core-pass) chose Core's `CCoinsViewDB` for the Core pass, because the map does not fit in memory at the tip.
With `coins_db`, the path of a directory, the harness carries the set in a `CCoinsViewDB` in `<coins_db>/chainstate`, under one `CCoinsViewCache`.
Each block's cache reads that cache, as it reads the map otherwise.
After an accepted block, the harness writes the cache to the database when its `DynamicMemoryUsage` is above `coins_db_cache_mb` megabytes, 1,024 by default.
Core writes the coins and the best block in one LevelDB batch.
So the database always holds the set after one accepted block, and names that block.

For `visitSet`, the harness first writes the cache, and then walks the database's cursor.
The cursor visits the keys in LevelDB's byte order. A key is the byte `c` and the 32 bytes of the ID, so that is the order of the transaction IDs (D119, `src/txdb.cpp`, lines 32 and 93 to 104).

Without `coins_db_continue`, the harness empties the database first, and loads `coins` or `coins_file` into it.
With `coins_db_continue` true, the request has neither, and the set is the one in the database.
The first block must then name the database's best block as its previous hash, or the request fails with the error `coins_db_best_block`.

A request with `coins_db` has no digest of the whole set in its block records.
Its result has `coins_db_start_display` and `coins_db_best_display`: the best block of the database at the start and at the end, in display order.
The harness writes one line to standard error after each accepted block whose height is a multiple of 10,000.
`coins_db_unusable` is the error of a directory that does not exist, or of a database that does not open.

`scripts/core_pass.py` runs the pass of design record 0011, section 3.2, with these arguments.
Each segment is one request, of at most 100,000 blocks and 4 GB.
The database persists from one segment to the next, so a segment does not load a snapshot.
This persistent database is how the pass implements the segments of section 3.2, as a detail of decision 3.
Each segment starts from the database with `coins_db_continue`.
So the harness requires that the database's best block is the last block of the segment before.
Each segment reports the digest of the whole set at its end.

The pass writes a snapshot at each range start and at each multiple of 500,000, and keeps only the newest of the latter.
A stopped harness can leave the database at another height than the pass's state. The pass then starts again from its newest snapshot below that height, which it loads into an empty database with `coins_file`.

The pass keeps the header of every accepted block. It builds the `chain` of each segment from them, with the version of each entry. Inside the window the chain reaches back to the boundary below the CSV start.
It requires each checkpoint of Core, and the digests of heights 100,000, 101,000 and 145,000 of the recorded runs of stage 1.
It requests Core's version-bits state at each period boundary.
With `--version-bits`, the script checks each state of a boundary in the CSV window. Both programs compute it again with `block.version_bits_state` on the kept headers from the genesis block.

With `--seed DIR --seed-height H`, the script starts a new state from the kept snapshot at height `H` of the pass in `DIR`, which it only reads.
It copies that snapshot and checks it against its manifest, and copies the headers to `H`.
The first segment then loads the snapshot with `coins_file`, as after a restart.
The new pass must reach each digest that the seed pass recorded above `H`, at its range ends and its segment ends.
It must also reach each version-bits state that the seed pass recorded.
It stops on any difference, and its state lists the heights that it checked.

The pass runs `core-oracle-trap`, which `scripts/build_core_harness.sh --trap-overflow` builds beside `core-oracle`.
That build compiles Core's `src/validation.cpp` and `src/coins.cpp`, which hold the sums of `ConnectBlock`, with `-fsanitize=signed-integer-overflow -fno-sanitize-recover=signed-integer-overflow`.
A signed overflow in those files then ends the program with a report, in the place of undefined behaviour (design record 0011, section 3.2).
Its `--version` output has `"trap_overflow": true`.
The rejection search of design record 0013 and its triage also run `core-oracle-trap` ([the rejection search](campaign.md#the-rejection-search)).
`scripts/derive_states.py` runs it with `snapshot_heights` to write the derived states of the search.

`scripts/test_core_pass.py` tests these parts in CI on the released heights 0 to 10,000:

- Seven synthetic chains reach every state from `defined` to `failed`. At each of their boundaries, `version_bits_states` of `block.validate` equals `block.version_bits_state` of both programs on the whole chain. A chain one entry too short, and an entry in the window without a version, are request errors.
- Four of those chains have states derived by hand: a lock-in and then the CSV timeout (`active`), one signal below the threshold and then the timeout (`failed`), and a first boundary in the window and past the timeout. Past the timeout, a chain that does not reach the base of the walk gets the assumed `failed` in both programs, where Core's walk on the whole chain gives `active`.
- The made chain of `scripts/made_signalling_chain.py` runs from the genesis block with `check_pow` false. Both programs give the same records and states to height 40,319, where CSV is `active`. The next block is `outside_model` in the oracle, and the harness accepts it.
- Each small request of the [full comparison](comparison-evidence.md#block-validation-comparison-evidence) gives one response with `coins_db` and a cache of 1 MB, and with the map. The digests of the block records are not compared.
- The pass of heights 0 to 10,000 runs in segments of 2,500 blocks. It reaches the digest of the map at heights 9,000 and 10,000, and so does its restart from the snapshot at 9,000. A wrong best block gives `coins_db_best_block`.
- `hash_serialized` and `transactions` at height 9,000 equal the values that the test computes from the snapshot file by the definition of `GetUTXOStats`.
- `scripts/run_range.py` runs heights 9,001 to 9,200 from the pass's snapshot at 9,000 in both programs, which reach the pass's digest at 9,200. A changed hash list and a changed committed manifest each fail.
- `scripts/restrict_coins.py` writes the *restricted coins* of those 200 blocks: 8,648 of the 114,056 coins of the snapshot. The restricted coins are the coins of the start snapshot whose transaction ID the blocks name, the set `T` of the [snapshot path](oracle.md#coin-set-snapshots). The oracle gives the recorded block records on them. `scripts/compare_range.py` then runs both programs on them, and they agree. The restricted set ends with a digest other than the pass's. A missing coin entry, other expected records and a changed request without a new `SHA256SUMS` each fail. `scripts/restrict_coins.py` also fails when the source request of the run no longer has the SHA-256 of its summary.
- The trap build stops on the two requests of the arithmetic-domain cases whose sums leave the `int64_t` range, once in `validation.cpp` and once in `coins.cpp`. It gives the response of the ordinary build on the other requests of those cases.
- Nineteen supplied coins of `MAX_MONEY` and one of `MAX_MONEY - 1` give a set of 19,999,999,999,999,999,999 koinu, above 2^64. Both programs give that exact `set_value` with the coins in the request and in `coins_file`. The harness also gives it with `coins_db` and in the manifest of a written snapshot. The comparator accepts both responses, and they agree with its model.

### The coverage build

The coverage build measures which lines of Core's `src/validation.cpp` a set of requests executes (design record 0013, section 9.2, and decision 13).
It is a measurement tool outside CI, and no verdict comes from it.
`scripts/build_core_harness.sh --coverage` builds `core-oracle-coverage` beside `core-oracle`.
The option and `--trap-overflow` can come in either order, before `--revision`.

The build compiles `harness/core/core_validation.cpp`, the unit that includes `src/validation.cpp`, with gcc's `--coverage` at `-O0`.
At `-O0` each line of Core's source keeps its own count.
The other units and the libraries are those of `core-oracle`.
The object and its notes file `core_validation.gcno` stay in `<build-dir>/coverage`.
Each run of `core-oracle-coverage` adds its counts to `core_validation.gcda` in that directory, and a new build removes the old counts.

`scripts/core_coverage.py` runs the `block.validate` requests of the full comparison, or the requests of another operation with `--op`:

```bash
scripts/build_core_harness.sh --coverage <dogecoin-git-clone> build/core-harness
python3 -I scripts/core_coverage.py --output build/core-coverage/validate .lake/build/bin/dogelib-oracle build/core-harness
```

The line numbers of the reject sites hold only for `src/validation.cpp` at the pin.
So the script first requires a build of the pin, not of `--revision`, and the SHA-256 of that file at the pin.
After gcov runs, the first line of each function in gcov's record must declare that function.
Otherwise the script fails with `FAIL REVISION`.
A run that writes no counts to `<build-dir>/coverage` fails with `FAIL GCOV`.

The script removes the old counts first.
Then `core-oracle` and `core-oracle-coverage` answer the same requests, which the comparison would send to the harness.
Their responses must be equal as JSON values, and each must agree with the oracle under the agreement function of `scripts/compare_core.py`.
Then gcov writes `validation.cpp.gcov` with the count of each line and each branch.

The script also writes `report.md` and `report.json`.
The report gives the executed lines and the taken branches of each function of design record 0013, section 3.2.
It lists the lines of those functions that no request executed.
It also gives the count of each reject site of sections 3.2 and 3.3.

#### Coverage of the rejection search

Section 9.2 measures the lines of Core that a run of the [rejection search](campaign.md#the-rejection-search) executes.
`--campaign` runs that search in place of the requests of the full comparison.
The arguments of the search follow `--`:

```bash
scripts/build_core_harness.sh --trap-overflow --coverage <dogecoin-git-clone> build/core-harness
python3 -I scripts/core_coverage.py --campaign --output build/core-coverage/ci-seed .lake/build/bin/dogelib-oracle build/core-harness -- --signer build/core-harness/core-signer --seed 20261130 --cases 373 --seconds 600 --timeout 180 --batch-size 64 --ranges short D
```

The mode makes the build checks above, and needs `core-oracle-trap` in the same directory.
It runs the search twice with the same arguments: first with `core-oracle-trap`, the harness of the search, then with `core-oracle-coverage`.
Each run derives its own states from its own harness, in a directory under the output.

Each run must complete every case, with no candidate and with every exit condition of its report met.
Then the two runs must be equal, with the paths of each run, of its derived states and of its harness replaced by names:

- The summaries, in every field except the output directory, the time and the version of the harness.
- The transcripts, case by case ([the rejection search](campaign.md#the-rejection-search)).
- Each saved sample of an exclusion, except in the version of the harness.
- The derived states: the same states, each `state.json` equal, and each snapshot with the size and the SHA-256 that its `state.json` gives.
  Each run must derive the state of each height of `derive_states.HEIGHTS` in each range of `--ranges`, and no other.
  Its report must name exactly those seeds. A search without `--ranges` must derive none.

Otherwise the script fails with `FAIL CAMPAIGN` or `FAIL COVERAGE_DIFFERS`.
Then gcov writes the same files as above.
The report needs a measurement: gcov's record must give lines of each function, and at least one of those lines must have run.

`--timeout` bounds the whole mode, 3,600 seconds by default.
Each search and gcov get the time that is left.
At the limit or on a signal, the search gets SIGTERM. It can then stop the programs that it started in sessions of their own.
It gets SIGKILL five seconds later.
gcov runs through `scripts/children.py` too.

The mode sets `--campaign`, `--derived` and `--output` of the search itself, and refuses them after `--`.
The search must have `--seed`, `--cases` and `--signer`.

Without `--keep-counts`, the mode removes the old counts first.
`--keep-counts` adds the counts of a second run to those of the first, so the report gives the lines that either run executed.
`<build-dir>/coverage/runs.json` lists the runs whose counts the counts file holds, and the report names each one with its seed and its arguments.
`--keep-counts` fails with `FAIL GCOV` without the counts and that list.

The mode writes `runs.json` only after the report.
On every failure it restores the counts and the list that it found.
While it runs, the file `<build-dir>/coverage/incomplete` marks the counts as unknown.
A run that ends without its cleanup, such as one that gets SIGKILL, leaves that mark, and `--keep-counts` then fails with `FAIL GCOV`.
A run without `--keep-counts` starts again from no counts.

`scripts/test_core_coverage.py` checks each of these rules on a planted build directory, with stand-ins of the search and of gcov and no build of Core.

### The planted set-fault build

The planted set-fault build is a harness with a known fault in its own code.
The self-test of the triage of design record 0013, stage 4, uses it.
`scripts/build_core_harness.sh --trap-overflow --planted-set-fault` builds `core-oracle-planted-set` beside `core-oracle-trap`.

It compiles the unit of the harness again with the define `CORE_PLANTED_SET_FAULT`, and links the objects of `src/validation.cpp` and `src/coins.cpp` of the trap build.
With the define, the map that carries the coin set returns each entry without its coinbase flag (`harness/core/core_block_validate.inc`, `MemoryCoinsView::GetCoins`).
`CCoinsViewDB` reads its entries from LevelDB, so a request with `coins_db` does not meet the fault.
The `--version` output has `"planted": "set-fault"`, and a replay at the pin or at upstream refuses the build ([triage](campaign.md#triage-of-a-block-failure)).
The other programs of the build directory are the same as without the option.

### The planted branch-fault build

The planted branch-fault build is a harness with a known fault in `merkle.root_from_branch`.
It shows that the full comparison fails on a fault of that operation in the program itself (design record 0015, stage 4, exit condition 2).
No gate builds it, and CI does not run it.

`scripts/planted_branch_cxx.sh` is a compiler wrapper that adds the define `CORE_PLANTED_BRANCH_FAULT`.
With the define, the operation folds with the low bit of the index inverted, so the first step takes the other side.
The `--version` output has `"planted": "branch-fault"`.
Build it in a directory of its own, from a copy of a finished build, so that the Core libraries are not built again:

```bash
cp -a build/core-harness build/core-harness-planted-branch
CXX="$PWD/scripts/planted_branch_cxx.sh" scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness-planted-branch
python3 -I scripts/compare_core.py --quick .lake/build/bin/dogelib-oracle build/core-harness-planted-branch/core-oracle
```

The comparison must end with a nonzero status.
It prints `FAIL VERSION`, because the build is not Core, and `FAIL MISMATCH` lines for the set *Merkle branch mutations*.
The recorded run had 119 disagreements among the 240 requests of that set.
The fault of the other operation, and of each result field, is a mode of the comparator self-test below.

### The planted build with a fault in the extraction

This planted build is a harness with a known fault in `merkle.partial_tree_extract`.
It shows that the comparison fails on a fault of that operation in the program itself (design record 0015, stage 7).
No gate builds it, and CI does not run it.

`scripts/planted_pmt_cxx.sh` is a compiler wrapper that adds the define `CORE_PLANTED_PMT_FAULT`.
With the define, the operation reports each position of a match one too high.
The `--version` output has `"planted": "pmt-fault"`.
Build it as the planted branch-fault build, in a directory of its own:

```bash
cp -a build/core-harness build/core-harness-planted-pmt
CXX="$PWD/scripts/planted_pmt_cxx.sh" scripts/build_core_harness.sh <dogecoin-git-clone> build/core-harness-planted-pmt
python3 -I scripts/compare_core.py --quick .lake/build/bin/dogelib-oracle build/core-harness-planted-pmt/core-oracle
```

The comparison must end with a nonzero status.
It prints `FAIL VERSION`, because the build is not Core. It also prints `FAIL MISMATCH` lines for the committed fixtures and for the set *partial Merkle tree mutations*.
The recorded run had 43 disagreements among the 310 requests of that set, and 2 among the committed fixtures.
Each is at the position of the first match.
A run without `--quick` also had 137 disagreements among the 357 fixture requests of the partial Merkle tree, and 475 among its 1,864 generated requests.
The fault of each result field of the two operations is a mode of the comparator self-test below.

### The patched harness

A downstream comparison can supply a patch of the pinned `src/validation.cpp` (design record 0019, stage 6).
Review the patch before use.
The build checks its SHA-256 against the supplied digest, but the program runs the code of the patch.

```bash
scripts/build_core_harness.sh --external-patch change.patch "$expected_sha256" example \
  <dogecoin-git-clone> build/core-harness
build/core-harness/core-oracle-example --version
```

Supply the SHA-256 as 64 lowercase hexadecimal digits.
Use a label that starts with a lowercase ASCII letter or digit.
The other characters can also include underscores and hyphens.
The build reserves `trap`, `coverage`, `branch-bound`, `auxpow-coinbase-branch-bound` and labels that start with `planted-`.
Use the option without `--revision` or `--branch-bound-patch`.

The build runs `git apply` on a copy under `patch-<label>/src` in the build directory.
Use a unified diff with paths `a/src/validation.cpp` and `b/src/validation.cpp`.
A different digest, another file or a hunk that does not apply stops the build.
The program `core-oracle-<label>` reports the label as `patched` in `--version`.
Use it only for the comparison of the proposal.

The patched program accepts `activation_height` on `block.validate`, an integer from 0 to 2,147,483,646.
The unpatched harness and `dogelib-oracle` refuse the argument.
The harness sets `harnessPatch.height` to the argument or leaves it at −1 for no activation.
A guard clears the state after each request, including a request that fails.
In `ConnectBlock`, run the added test only when `harnessPatch.height >= 0 && pindex->nHeight >= harnessPatch.height`.

The block record gives the reject reason of the validation state in `reject_reason`.
Before a rejection in `ConnectBlock`, the patch can set `harnessPatch.index` and `harnessPatch.total` independently.
The record includes each nonnegative value as `index` or `total`.
The harness resets both signed 64-bit values to −1 before each call.
The [self-test](../scripts/test_external_patch.py) gives an example that reports transaction index 0 and the transaction count.

#### The branch bound

`scripts/build_core_harness.sh --branch-bound-patch` builds `core-oracle-branch-bound` beside `core-oracle` (design record 0018, section 10.5).
It is the harness with one patched file of Core, and it is not Core.
No gate of the baseline uses it, and no comparison may count it as Core: its `--version` output has `"patched": "auxpow-coinbase-branch-bound"`.

`harness/core/patches/auxpow-coinbase-branch-bound.patch` is the patch.
It changes `src/validation.cpp` alone.
It adds a variable for an activation height, and one test to `ContextualCheckBlockHeader`, directly before the successful return of that function.
From the activation height, the test rejects a header whose AuxPoW has a `vMerkleBranch` of more than 30 hashes, with the reason `bad-auxpow-coinbase-branch-length`, the score 100 and the code 16.
Only the patch has that reason.
The patch is a file of this repository. It is not a proposal for Dogecoin Core, and it is never pushed to a repository of Dogecoin Core.

This option uses the same patch build with the directory `branch-bound` and the program name `core-oracle-branch-bound`.
A build without either patch option removes that directory and program.
The program also accepts `coinbase_branch_bound_height` as an alias for `activation_height`.
It refuses a request with both arguments.

`scripts/compare_branch_bound.py --patched` compares the program with `dogelib-proposal-oracle` on four blocks ([the mined AuxPoW blocks](comparison-evidence.md#the-mined-auxpow-blocks)).
The patch and the revision have the test at two places.
The patch has it in the contextual header check, which the harness runs before `CheckBlock`.
The revision has it after the four checks before `ConnectBlock`.
The two places accept the same blocks, and they can report another error for a block that fails the rule and a later check.

## Comparator and self-test mechanics

`scripts/compare_core.py` gives each request its own `id` and sends both programs the same text, with one exception.
For a `block.validate` request in which the oracle reports `out_of_domain_at`, the harness gets the request without that block and the blocks after it ([the arithmetic domain](oracle.md#the-arithmetic-domain)).
For supported requests, the two responses must be equal as JSON values, subject to the signature-preimage and Lean-diagnostic projections below.
For `script.eval` and `script.verify_legacy`, an unsupported Lean result excludes that request from verdict agreement.
The comparator validates both result shapes and the checker-specific unsupported reasons, then reports the unsupported reason and Core outcome separately.
An adapter error is not an unsupported result.

For `sighash.legacy` with plan `hash_bytes`, the double SHA-256 of the oracle's `preimage_hex` must equal Core's `digest_hex`.
This checks the preimage against Core's digest, not byte by byte against a preimage from Core.
Outside the checked `harness-refused` category, a request error from either program fails the comparison.

`scripts/test_compare_core.py` checks that the comparison can fail.
A wrapper around the oracle stands in for the harness.
Unchanged, it must pass on the full stream. Each response mutation must fail with the failure code that it targets.
One case drops a `compactsize.encode` request from the full stream, and the run must fail with `REQUEST_COUNT` alone.

Only those two cases run the full stream.
Every mutation of the oracle and Core comparison runs the comparator with `--quick`.
Such a run has a reduced stream of 22,667 requests and the two-call composition of the first 32 corpus records.
It also makes the version and AuxPoW reconstruction calls.
A mutation changes one response of that run, or the wrapper's behaviour as a process.
A response mutation that finds no response to change fails its case.

The cases are separate runs of the comparator, four at a time by default, and `--jobs N` changes that number.
Each full-stream case holds about 3.5 GB of memory.

The witness mutations change `wtxid_hex`, a stack and `has_witness`.
The work mutations change the magnitude, both flags, the encoded compact and each work operation's result bits.

Hash mutations change each digest operation.
Block mutations change every header field, encoding, both hash orders, consumption, remainder and truncation.
They also change both Merkle root orders and the mutation flag.
Script mutations change reader fields, evaluation classes, rejection errors, success errors, final stacks and unsupported fields.
An informational Core result for an unsupported request can differ without a comparison failure.

One mutation corrupts a successful second-call stack of the composition path, and the failure must name that path.
Another gives an unsupported result an opcode absent from the script instructions.
Legacy mutations corrupt verdicts, add a forbidden stack, and invent unsupported results for either checker or Core.

Two refusal mutations replace either the required Core refusal or Lean's unsupported-flags answer with a verdict.
Each must fail with its own refusal error code, and the failed refusal must stay outside the compared count.
A transaction-corpus mutation makes Core reject an input with an acceptance requirement.
That mutation must fail the independent Core acceptance requirement.

Another mutation moves one required acceptance into the refusal path and must fail the acceptance-check count.
A targeted-stream mutation gives both programs the same `BAD_OPCODE` rejection and must fail the reached-opcode check.
Classifier assertions cover argument keys, index types and the `scriptSig` size boundary at 1,048,576 and 1,048,577 bytes.

The comparator self-test also includes a three-way positive control and eight Rust-side mutations.
These mutations change consumption, the read error, the remainder, request acceptance, response count, response ID, JSON syntax and the version label.
Each mutation must fail with its expected code.

[The comparison](comparison-evidence.md#the-comparison) records the stream counts, request sets and finite comparison evidence.

## The third program

A comparison driver can add a third program to the two references, the oracle and the harness.
The third program implements some operations of [the protocol](oracle.md#operations) and declares them.
The references keep every check and every count of the driver.
The third program gets only requests of its declared operations, and the driver compares each of its responses with both references.
`scripts/third_program.py` holds the parts that the drivers share.
In this revision, `scripts/compare_core.py`, the six validation drivers of [other drivers](#other-drivers), the two [corpus drivers](#corpus-drivers) and the [campaigns](#campaigns) have the mode.

Give these four arguments together:

```text
--third PATH            the executable of the third program, not shell text
--third-format LABEL    the format that the program reports
--third-ops OP[,OP...]  the operations that it implements, as the operations table names them
--third-summary FILE    the file of the machine summary
```

A caller that needs arguments for the program gives a wrapper executable as `PATH`.
The driver makes `PATH` absolute, so `./peer` names the file in the working directory and not a program in the search path.
An invalid invocation ends with status 2 before any program runs.
Examples are a missing argument, an empty, repeated or unknown operation name and a `PATH` that is not executable.
`--third-ops` declares what the program implements.
It does not select requests of the references.

[`--rust-compactsize`](comparison-evidence.md#compiled-rust-compactsize) is a fixed form of this mode.
Its adapter declares `compactsize.read` alone, gets the argument `--oracle-format`, and reports the format `FORMAT-rust-compactsize`.
The comparator refuses `--rust-compactsize` together with `--third`.

The mode keeps the old report. A disagreement of the adapter counts in its request set and in the total.
The old report has no partial status, so an unsupported answer of the adapter fails the comparison.
The driver prints no coverage table and writes no summary.
A failed identity check or run of the adapter ends the comparison with its old message and no totals.

### Identity and requests

Before the workload, `PATH --version` must print `{"format": LABEL}`, and the request `oracle.version` must give the same object.
This handshake is not part of the coverage.
After a failed handshake, the driver sends the program no request.

The program runs after the references, on the requests that the harness got.
So a `block.validate` request has the same shortened block list for Core and the third program ([the arithmetic domain](oracle.md#the-arithmetic-domain)).
The request keeps its `id`, and the summary counts the blocks sent and the blocks left out.
The oracle decides where a request ends. The response of the third program does not.

The transport is the transport of the references.
Each run must give one JSON object for each request, in order, with the request's `id`, and end with status 0.
Each run has the time limit of the driver.
In this mode every program of the run starts through `scripts/children.py`, the references too.
Each program starts in a session of its own, and on every exit path the driver kills its process group and reaps it.
SIGTERM, SIGHUP or SIGINT stops the run at the next checkpoint of a wait, and the driver then reaps every child.

Two kinds of request have no comparable reference result, and the third program does not get them.
A Script request outside the assertion domain of the harness has a Core refusal and Lean's unsupported flags.
A header sequence whose expected response is an error of the finite view has a Lean adapter error and a Core refusal.
The coverage counts these requests as `reference_excluded`.

The third program gets every `block.subsidy` request, even when no reference response has a list of subsidies.
The coverage then counts the request as `reference_excluded`, if the answer has one subsidy in Core's range for each case.
An answer of another form fails.

### The projection

The third program answers the projection of the harness, with these exceptions.
Each optional field is checked when it is present, and then removed:

- `diagnostic` of each operation that has a Lean diagnostic, and of each block record of `block.validate`.
  It is a string or null.
  On `tx.check` and `block.check` it is null exactly when the verdict is valid.
  On a rejection of `block.contextual_check_body` and of a block record it is a string.
  On `merkle.partial_tree_extract` it is null exactly when `extracted` is true.
- `redraws` and `boost_version` of `block.subsidy`.
  `redraws` must meet the rule of the oracle's redraw counts, and `boost_version` must be a string.
  The summary records them by program. It makes no claim that two programs agree on them.
- `preimage_hex` of `sighash.legacy`.
  It is allowed only for plan `hash_bytes`, and its double SHA-256 must be the program's `digest_hex`.

Every other field stays, so an unknown field fails the comparison.
The comparison converts no type: `true` is not `1`.
`out_of_domain_at` of `block.validate` must be null, as for the harness.
A diagnostic of the third program is not evidence of a Lean constructor path.

### Comparison

The comparison has three pairs:

- `lean_core`: the comparison of the references, unchanged.
- `lean_third`: the comparison of the oracle with the projected third response, by the same rules as the comparison with the harness.
  The independent expectations of the driver apply.
- `core_third`: the responses of the harness and the third program must be equal JSON values.
  A header sequence keeps the exclusion of child marks of the reference comparison.
  `block.subsidy` compares the subsidies alone.

A request error of the third program on a declared operation is a failure.

A third program can be narrower than the references, for example with a stricter decoder.
It can then decline one request of any declared operation with an unsupported answer, which has one of two forms:

- For `script.eval` and `script.verify_legacy`, a Script `unsupported` result that the oracle's rule for unsupported results accepts.
- For every other operation, the response `{"id": N, "ok": {"result": "unsupported"}}`, with an optional string `reason` in `ok`.
  The driver checks this form before the projection, so a field of optional metadata, such as `diagnostic`, makes the form fail.

A well-formed unsupported answer counts as `unsupported_capability`.
No pair is compared, and the request never passes.
An unsupported answer of another form fails, with the code `SCRIPT_RESULT` for a Script operation and `UNSUPPORTED` for every other operation.
In every phase and driver, a property that needs a declined answer is unavailable for that case, and never passed.
When the oracle is unsupported and the third program gives a verdict, only `core_third` is compared, and the summary records that Lean gave no verdict.
The same holds for a `block.validate` request on which the oracle gives the error `outside_model`.

`compare_core.py` also sends the third program its auxiliary requests in their phases:

- `composition`: the two calls of the Script corpus composition, with the program's own successful stack.
  When the oracle is unsupported on the first call, the second calls of Core and the third program are compared.
  Without `script.eval`, the composition property is unavailable.
- `adapter_limits`: the documented adapter limits of a full run. The response must equal the expectation, or decline the request.
- `issuance`: with `--mainnet-blocks`, the `block.subsidy` requests of the issuance bound.
  The bound must hold on the total values of the program's own `block.validate` response.
  Without `block.subsidy`, or when the program declines a subsidy request of the bound, the bound of the third program is unavailable.

The request count of a full run stays the count of the references.

### Other drivers

Six validation drivers take the same four arguments and write the same summary.
Each runs the third program after the references, on the request that the references got.
A failure of a reference check still fails the run.

| Driver | Operation | Third-program checks |
| --- | --- | --- |
| `compare_version_bits_walk.py` | `block.version_bits_state` | Each boundary of the walk, and each case of `--self-test`. The response must give both known states and equal both references. In the self-test it must also equal the expected states. The mode does not fetch headers. |
| `compare_subsidy_seeds.py` | `block.subsidy` | Each batch, at both heights. The subsidies must equal those of both references. The redraw counts and the Boost release of the summary stay those of the references. |
| `replay_blocks.py` | `block.validate`, `block.subsidy` | The replay request, and the subsidy requests of the issuance bound in the phase `issuance`. The bound must hold on the third program's own total values. Without `block.subsidy`, or when the third program declines a subsidy request, the bound is unavailable. |
| `compare_range.py` | `block.validate` | The range request. The third program must also accept every block, and its records must have the SHA-256 of `expected.json`. The property `records of the recorded run` records the result. |
| `run_range.py` | `block.check`, `block.validate` | The `block.check` request of each block in the phase `block_check`, and the range request. The range response must meet the checks of the Core pass. Every block is accepted, the start is that of the snapshot manifest, and the end digest and the block records are those of the pass. In E1 and E2 the CSV states must also agree. The property `checks of the pass` records the result. The third program does not get the `coins_db` arguments of the harness. |
| `snapshot_range.py` | `block.validate` | The range request, each changed snapshot in the phase `snapshot_faults` and each small request with its coins in a snapshot in the phase `twin`. The range response must meet the checks of the range, recorded in the property `checks of the range`. The pass of the harness and the requests with `coins_in_memory` are not sent. |

In the third-program mode every program of these drivers starts through `scripts/children.py`, the references too.
A signal stops the run at the next checkpoint, and every child is reaped.
`compare_subsidy_seeds.py` then keeps one process of each program in each worker, also when the third program gets no request.
Its option `--timeout` limits each answer of a program, 3,600 seconds by default, and the write of each request shares that limit.
Output after a program's last answer fails the run.
In this mode the workers start from the server of the `forkserver` method of Python's `multiprocessing`, and each worker ends after one job.

### Corpus drivers

The comparisons of the conformance corpus and of the negative corpus ([docs/conformance.md](conformance.md)) take the same four arguments and write the same summary.

| Driver | Operation | Third-program checks |
| --- | --- | --- |
| `conformance.py compare` | `block.validate` | The start request and the range request of each range, in one process, in the phase `range`. The checker of the range results must pass on the third program's results against the harness's results. The property `results checker` records the result. With `--recorded`, the block records must also equal those of the recorded run, in the property `records of the recorded run`. |
| `negative_corpus.py compare` | `block.validate`, `block.header_sequence` | The requests of each group whose operation the third program declares, in one process, in the phase `group`. Each case must give the reason, the score and the code of its site, as property R2 requires of the harness, in the property `sites of the cases`. The case checker must pass on the third program's results against the harness's results, in the properties `case checker` and `case checker, verdict only`. The field `omitted_groups` of the workload lists each group whose operation the third program does not declare. |

The checks of the results also run when a response failed its comparison, so a wrong field fails each check that reads it.
They do not run when a response has no `ok` object or the third program declined its request, and their properties are then unavailable.
The site of a declined case is unavailable too.

The third program's results go to their own files, `third-results.jsonl` of the range and `results/<group>.third.jsonl` of the work directory.
The expected results, `compare.json` and the records of `tests/generators.toml` stay those of the references.
`conformance.py compare` refuses `--write-expected` with a third program, with exit status 2.
In the third-program mode, it also runs the references through `scripts/children.py`.

The writers and checkers of the corpus keep their interfaces.
`range_results.py`, `case_results.py` and `negative_corpus.py run` already take any program of the protocol, and `check_range_results.py` and `check_case_results.py` take files.

### Campaigns

`campaign.py run` takes the four arguments for the campaigns `existing`, `generated` and `rejection` ([docs/campaign.md](campaign.md)).
It refuses them for `proposal`, whose harness slot runs `proposal-replay`, with exit status 2.
The third program answers each completed batch after both references, on the requests that the harness got.
Its runs have the time limit `--timeout` of a program and not the budget `--seconds` of the campaign.
A batch that a reference did not answer counts as `reference_excluded`, and so does a request that the harness refuses by its assertion-domain guard.
When the budget ends before every case, the property `campaign workload` is unavailable.

| Campaign | Operations | Third-program checks |
| --- | --- | --- |
| `existing` | `sighash.legacy`, `script.verify_legacy` | Each request in the phase `stream`. |
| `generated` | `sighash.legacy`, `script.verify_legacy` | The digests of the signing preflight in the phase `signer_digest`, after the signer and both references agree on them. Then the requests of each case in the phase `stream`. The property `generated property` checks each signing digest and the spend's verdict of the case on the third program's responses, as it checks each reference. The property `preimage relation` applies only when the program supplies `preimage_hex` on each signing request of the case. Without an operation of the case, or without a compared response to each of its requests, both properties of the case are unavailable. A declined signing request also makes both unavailable. A declined spend keeps them, and the property then does not check the spend's verdict, as for a reference. |
| `rejection` | `tx.check`, `block.check`, `block.contextual_check`, `block.contextual_check_body`, `block.validate`, `block.header_sequence` | The requests of each batch in the phase `stream`, and the twins of R3 and R4 in the phase `twin`. A twin with `coins_file` runs alone. The checks of the references then apply to the third program's own responses. They are R2 on each directed case, and on each header case the score and code of its site ([design record 0013](design/0013-rejection-paths.md), section 3.2). They also include R3 against the expected results, and R3 and R4 between a case and its twins. |

In the rejection search, a request that both references refuse by a rule of the argument domain counts as `reference_excluded`.
When the oracle gives the error `outside_model`, only `core_third` is compared ([comparison](#comparison)).
A property of a case is unavailable when the references excluded the case.

The sites, the inventory of constructor paths and the exit conditions of the search stay those of the references.
A run with a third program is not a run of the gate with the third program in the place of the oracle.
The field `diagnostic_paths` of the workload counts the constructor paths that the third program's diagnostics name. It counts them by operation, apart from the references' inventory.

The campaigns print counts only, never a request or a response of a candidate.
So a failure line of the third program gives its code and its context, and its message is in the summary.
The coverage table gives the name, the count and the state of each property group, and the reasons are in the summary too.
A third response that a property check cannot read, such as one with `ok: null`, fails the check with the code `MALFORMED`.
The references still complete the case and save their candidates.
The summary stays private with the saved candidates, so `--third-summary` must be under `build/campaign/`.

### Coverage, summary and exit status

For each operation and phase, the coverage partitions the requests:

```text
available = unsupported_operation + reference_excluded + not_run
            + unsupported_capability + compared
compared  = passed + failed
```

`unsupported_operation` counts requests of an operation that `--third-ops` does not declare.
`not_run` counts requests after a failed handshake or a failed run of the program.
`unsupported_capability` counts requests that the third program declined with a well-formed unsupported answer ([comparison](#comparison)).
Such a request shows nothing about the third program on that request.
Each pair has its own counts of compared, passed and failed requests, and the pairs overlap.
A declared operation that the workload does not hold has a row of zeros, which is not evidence for it.

The driver prints a coverage table after its usual report.
It writes the summary to `--third-summary` through a temporary file and a rename.
It also writes the summary when a run ends early, for example on SIGTERM during a call of a reference.

The summary has the format `dogelib-third-comparison/1`.
It names the driver, the DogeLib revision, the workload, the references and the third program with its declared operations.
It gives the coverage of each operation by phase, with nested work such as block records and subsidy cases.
It lists the property groups and the failures.

The status is `complete` when no request is `unsupported_operation`, `not_run` or `unsupported_capability`, and no property group is unavailable.
It is `partial` when the comparisons agree and some requests or properties are not covered.
It is `failed` when a check of the references or of the third program fails.

| Exit | Meaning |
| --- | --- |
| 0 | The references pass, every compared third response passes, and at least one third response was compared. |
| 1 | A comparison, expectation, response, identity, process or time limit failed, or no third response was compared. |
| 2 | An invalid invocation or operation declaration. |

Exit status 0 shows agreement on the compared subset only.
A CI job must read the summary, and require its operations, its counts, its properties, zero failures and its revision.

`scripts/test_third_program.py` tests the mode.
Its stand-in third program is the wrapper of `scripts/test_compare_core.py` under the format `dogelib-oracle/1-third-stub`.
The stand-in answers the projection of the harness, so the test checks the comparator and not an independent implementation.

`scripts/test_third_drivers.py` tests four of the validation drivers in the same way.
Its replay and range cases cut heights 0 to 100 from the released fixture of heights 0 to 10,000.

`scripts/test_third_ranges.py` tests `run_range.py` and `snapshot_range.py` with the Core harness.
It runs the pass of the harness to height 9,200, and both drivers on heights 9,001 to 9,200 from the snapshot at 9,000.
It also runs step 7 of `snapshot_range.py` alone.
There a stand-in changes only the responses to the changed synthetic snapshots, and another stand-in declines every request.

`scripts/test_third_corpus.py` tests the two corpus drivers with stand-ins for all three programs, on a made range and two made groups.

`scripts/test_third_campaigns.py` tests the campaigns with the oracle and the harness, and a stand-in third program that forwards each request to one of them.
It runs `campaign.py run` on 40 existing requests.
It runs the generated campaign in its own process on 40 generated plans.
The rejection campaign runs there on the directed cases that need neither the signer nor a derived state.
The twins of its rejection cases are those of R4 on made blocks. It has no case of R3, which needs a derived state.

`scripts/test_third_program.py`, `scripts/test_third_drivers.py`, `scripts/test_third_corpus.py` and `scripts/test_third_campaigns.py` also have stand-ins that decline some requests of an operation that is not a Script operation.
The declined requests count as `unsupported_capability`, the status is `partial`, and each property that needs a declined answer is unavailable.
In `scripts/test_third_program.py` and `scripts/test_third_corpus.py`, a declined request of another form fails.
In `scripts/test_third_program.py`, a run where every request is declined fails with no compared result.
