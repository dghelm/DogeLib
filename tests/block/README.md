# Block known answers

`lake test` checks pure headers, full headers with the AuxPoW payload, the AuxPoW check, header proof of work, transaction Merkle roots and mutation flags.
The test never fetches data or overwrites expectations.
`SHA256SUMS` pins the five fixture files.

## Mainnet blocks

`mainnet.json` records raw pure headers and base transactions at heights 1, 3000 and 4000.
These blocks have one, three and two transactions.
The source is `dogecoin.stackwallet.com`, TCP port 50022, with TLS.
The fetch date is 2026-11-05 (UTC).
The requests use Electrum JSON-RPC:

```text
blockchain.block.header [height]
blockchain.transaction.id_from_pos [height, position, false]
blockchain.transaction.get [txid, false]
```

Positions start at zero and increase until the server returns an error for the first absent position.
The raw header commits to the transaction list, so an incorrect termination cannot silently shorten an accepted fixture.
The fixture records the transaction IDs and raw bytes in position order.

| Height | Block hash in display order |
| --- | --- |
| 1 | `82bc68038f6034c0596b6e313729793a887fded6e92a31fbdf70863f89d9bea2` |
| 3000 | `a0ec0c60566646efb29aa45508c830ea43159dea3cd5e74e652debf417d5a75a` |
| 4000 | `0ef21338533aa9937d0e0294d1b8694c31a16c4231d4c685c7e09429c8bc827e` |

An independent Python `hashlib.sha256` computation supplies each recorded block hash as double SHA-256 of the raw 80 bytes.
Before import, Python checked every raw transaction against its server-supplied ID.
It reconstructed each Merkle root with odd-level duplication and compared the result with bytes 36 through 67 of the raw header.
Thus the expected Merkle roots come from serialized headers, not explorer JSON fields.
`lake test` repeats these checks through DogeLib's pure header codec, block hash, transaction ID and `blockMerkleRoot`.

The source is untrusted, and these isolated blocks have no authenticated chain connection or proof-of-work check.
The checks establish consistency with the recorded commitments, subject to the hash commitment assumption.

[`mainnet-blocks/README.md`](mainnet-blocks/README.md) describes the complete mainnet blocks of the `block.check` comparison: 17 committed blocks at the rule changes, and two ranges that a GitHub release stores.
[`mainnet-600000-headers/README.md`](mainnet-600000-headers/README.md) records the three-source provenance of the four pure headers at heights 599,998–600,001.
Those headers pin four of the rule-change blocks.

`tests/KnownAnswers/Serialization.lean` records the genesis transaction and header literals in `KnownAnswers.Codec`.
Their expected commitments come from Core's `src/chainparams.cpp` at the SOURCES.md pin (D9).

## The existing header range

The 312 headers at heights 144719 through 145030 retain their provenance in [`../work/mainnet-headers/README.md`](../work/mainnet-headers/README.md).
For the first 311, the next recorded header's previous-hash field supplies the expected hash.
`last-header-hash.txt` records the hash of the final raw header, in display order.
Python `hashlib.sha256` applied twice supplied that expectation on 2026-11-05 (UTC).
It is an independent computation, not output from Core.

`lake test` checks exact encoding, hash equality, suffix preservation and rejection of all 80 proper prefixes for each header.
The existing checkpoint test also remains in place.

## AuxPoW headers

`auxpow-headers.json` records six whole mainnet blocks at the checkpoint heights 371337, 450000, 771275, 1000000, 2000000 and 3000000.
Each block starts with a full header: the 80-byte pure header, then the AuxPoW payload, because each version sets bit 8.
For each block, the fixture records the checkpoint hash, the flag and the length of the full header.
It also records the transaction count, the raw bytes and the payload fields.
Payload hashes are in serialized (internal) byte order. `txid` is in display order.

The source is a third-party explorer, Blockchair, fetched on 2026-11-06 at 16:25 UTC:

```text
curl -s "https://api.blockchair.com/dogecoin/raw/block/<checkpoint hash>"
```

The response has the exact raw block (`raw_block`) and, separately, the explorer's decoded fields (`decoded_raw_block`).
The explorer is untrusted. The independent checks below make the bytes acceptable as fixtures.
`import_auxpow_headers.py` wrote the fixture from the saved responses, with Python `hashlib` and its own parser of Core's stream format (D41, D54, D4, D1), not DogeLib:

```text
python3 -I tests/block/import_auxpow_headers.py <fetch-dir> tests/block/auxpow-headers.json
```

Before the import, `--self-test` checks its transaction reader on three hand-written transactions.
One has an empty input list and zero flags, so Core reads no output count (D4, lines 220 to 226).
The others are a base form and an extended form with one empty stack.

It checks each block in these ways, and fails on any mismatch:

- The double SHA-256 of the first 80 bytes equals the Core checkpoint for the height (D9, `src/chainparams.cpp` lines 180 to 205).
- The payload fields equal the explorer's decoded `auxpow` object: the transaction bytes, its ID, both branches, both indices and the parent header.
  The decoded `tx.blockhash` is the parent header's hash, as Core's `AuxpowToJSON` writes it (`src/rpc/blockchain.cpp` line 91), so `hashBlock` has no decoded counterpart.
- The transaction list after the full header reads to the end of the block, and its IDs equal the decoded list.
  Their Merkle root equals bytes 36 to 67 of the header.

The checkpoint fixes only the 80-byte pure header.
The block hash does not cover the payload (D40, D41).
So the evidence for the payload is the explorer's decoded fields, not the checkpoint.
None of these blocks has witness data, so both read modes return the same header.

Design record 0004, section 7, requires the pinned Core harness to read each full header and record Core's result.
That check is pending: it belongs to stage 5, with the `block.header.read` oracle operation.

`lake test` reads each block in both modes.
It checks the consumed length, the remainder, the checkpoint hash, the flag, the re-encoding and `decodeComplete` on the header bytes.
It also checks the payload fields, and the transaction list and Merkle root of the remainder.
It checks that the reader rejects every proper prefix of each full header, 7222 prefixes in all.
It also reads the 315 flag-clear pure headers above as full headers without a payload, in both modes.

## AuxPoW check

`check-auxpow.json` holds 42 records for `AuxPow.check`, the specification of `CAuxPow::check` (D55).
Each record has the serialized payload, the block hash in internal byte order, the chain ID, `fStrictChainId`, the expected Boolean and the expected error line.
`import_check_auxpow.py` wrote the file with Python `hashlib` and its own writers of Core's stream format, without DogeLib:

```text
python3 -I tests/block/import_check_auxpow.py tests/block/check-auxpow.json
```

The script is deterministic, so running it again must reproduce the file byte for byte.

### The `check_auxpow` cases

26 records transcribe the deterministic test `check_auxpow` of `src/test/auxpow_tests.cpp` at Core commit `e0a1c157791544e818c901bd9341896965afbf9d`, lines 186 to 323 (D56).
The script follows `CAuxpowBuilder` and the test body statement by statement.
It writes `CScript` pushes as `push_int64` and `CScriptNum::serialize` do, and `COINBASE_FLAGS` is empty, because at the pin only `miner.cpp` and RPC read it.
It computes the parent Merkle root and branch as `BlockMerkleRoot` and `BlockMerkleBranch` do, and `tamperWith` as a little-endian increment.
It copies `getExpectedIndex` and `CheckMerkleBranch` from D55, because the test calls them to build its inputs.
The arguments are those of the test: block hash 12345, chain ID `0x62`, and `fStrictChainId` true, from the mainnet record that `GetConsensus(371337)` returns (D14 lines 120 to 121).

Each expected Boolean is the `BOOST_CHECK` at the recorded line.
These details of the test matter:

- `scr << 5` appends `OP_5` to `scr` itself (line 224).
- The cases at lines 219 and 220 still use the coinbase without inputs from line 213.
  So Core rejects them at line 106, before it reads the hash or chain ID that they change.
- `get(tx)` always takes the Merkle branch of position 0, so the case at line 231 pairs the second transaction with the first one's branch.
- The case at line 248 writes the size word `1 << 31`, which overflows a signed `int`. The script writes `00 00 00 80`, GCC's result. Core rejects the case at line 91, before it reads that word.

The Python builder transcribes the input bytes and takes expected Booleans from Core's `BOOST_CHECK` assertions.
The harness independently reconstructs all 26 cases with Core classes, then compares their exact bytes and arguments with this file.
Core's verdicts must also agree with each recorded expectation.
This check closes the Core-recorded-input requirement deferred from stage 3 to stage 5 on pull request #99.

### Boundary cases

16 records test the boundaries that design record 0004, stage 3, lists.
Each has one coinbase transaction, so its coinbase branch is empty, and the block hash `00 01 … 1f`, so its chain roots are not byte palindromes.
They cover these inputs:

- branch lengths 30 and 31
- root offsets 20 and 21 without a marker
- a second marker, and the root before the marker
- the root in internal byte order
- 7 and 8 bytes after the root
- `nChainIndex` −1, −2, out of range and in another slot
- a parent on our chain ID, with `fStrictChainId` false and true
- chain ID −1

The script builds both their bytes and their expected results from its reading of D55, so a misreading can affect both.
The note of each record names the source line.

### Expected error lines

`error_line` names the line of `src/auxpow.cpp` whose `return error` the case reaches first, or `null` when the case is accepted.
It comes from reading the construction and `CAuxPow::check`, not from running any implementation.
`lake test` compares it with the line of the Lean diagnostic, so the test pins the Lean error order.
Core reports only a Boolean, so that comparison is not evidence from Core.

### Mainnet headers

`lake test` also runs `AuxPow.check` on the six mainnet headers of `auxpow-headers.json`.
It passes each header's own block hash and chain ID, and `fStrictChainId` true.
All six chain IDs are `0x62`, and all six payloads are accepted.
The Core comparator checks all six payload verdicts with the same arguments, and both implementations accept.

## Header proof of work

`tests/KnownAnswers/HeaderPow.lean` runs `checkBlockHeader` and `checkAuxPowProofOfWork`, the specification of Core's `CheckBlockHeader` (D33) and `CheckAuxPowProofOfWork` (D6).
It reuses the fixtures above and adds none.

Chain acceptance supplies the expected acceptances:

- The six full headers of `auxpow-headers.json`, read in the witness-allowed mode. Each pure header has a checkpoint hash, and the explorer's decoded fields confirm the payload.
- The 312 headers at heights 144719 to 145030, which connect to checkpoint 145000. All have version 2, so they are legacy, and none has a payload.
- The headers at heights 1, 3000 and 4000 of `mainnet.json`.

Core's order of checks in D6, lines 89 to 125, supplies the expected rejections.
Each case names the line that it reaches:

| Mutation | Expected line |
| --- | --- |
| Parent `nBits` set to `0x1e0fffff`, set to the child's `nBits`, or increased by one. Parent `nNonce` or `nTime` increased by one | 119: the recomputed parent digest fails the unchanged child target |
| Child `nBits` set to `0x03000001`, the target 1 | 119 |
| Child `nBits` set to `0x1e0fffff`, the easiest target | 122: the parent digest passes, but the child's hash changes, so `AuxPow.check` finds no chain root |
| Child chain ID 0x63 on mainnet | 96 |
| Child chain ID 0x63 on testnet, where `fStrictChainId` is false | 122, no chain root |
| Payload removed, flag still set | 104 |
| Flag cleared, payload kept | 116 |
| Pre-AuxPoW header: `nNonce` increased by one, or version `0x00620002` | 108 |
| Pre-AuxPoW header: chain ID 0x63 | 96 |
| Pre-AuxPoW header: version `0x00620102` without a payload | 104 |

`AuxPow.check` reads no parent field except the Merkle root and the version.
So a changed parent `nBits`, `nNonce` or `nTime` can be rejected only at line 119.
Where a rejection depends on a changed digest failing its target, a random 256-bit digest would pass with probability about target / 2^256.
That probability is about 2^-20 for the initial target of the header at height 1, and about 2^-33 at heights 3000 and 4000.
For every other target here it is below 2^-41.
That argument supports these expectations only.

The test also reports, as an observation, whether each parent digest meets the parent's own `nBits`.
For the parents at heights 371337, 450000, 2000000 and 3000000 it does not.
Core accepted those headers, so Core does not require the parent's own target.
The specification takes the target from the child's `nBits`, as D6 line 118 does.

The mainnet records at heights 0, 145000 and 371337 give the same result on 13 headers.
They are the first four range headers, the three headers of `mainnet.json` and the six AuxPoW headers.
The theorem `checkAuxPowProofOfWork_getAuxPowParams` covers every header.

### Cost

On 2026-11-06, on the maintainer's machine with `taskset -c 0-7`, the 312 pre-AuxPoW headers took 512 ms, about 1.6 ms per header.
The six AuxPoW headers took 10 ms.
All of `lake test` took 5.4 seconds.

### Core comparison

The `block.check_pow` operation compares all 321 header verdicts with pinned Core.
The [Core report](core-header-pow.json) records their input identities, network, parameters and verdicts.

## Hand-written AuxPoW cases

`tests/KnownAnswers/Block.lean` writes byte strings from Core's format: a pure header with only the AuxPoW flag set, a one-input transaction and zero payload fields.
They check these behaviours:

- The base form and the extended form with one empty witness stack read as one header in the witness-allowed mode (D4, lines 210 to 243). The writer emits the base form (D4, lines 245 to 263).
- Base mode reads the extended form as a different transaction, with no inputs and one output, and leaves 35 bytes. With `fAllowWitness` false, Core reads the empty input list and then an output list (D4, lines 219 to 230).
- Flags `02` fail with `unknownOptionalData`. A branch count of `0x02000001` fails with `tooLarge`. A set flag with no payload bytes fails with `truncated`.
- Every proper prefix of each hand-written header is rejected.

## Deterministic Merkle cases

`merkle.json` uses the deterministic portion of `src/test/merkle_tests.cpp`, `merkle_test`, at Core commit `e0a1c157791544e818c901bd9341896965afbf9d`.
Each initial transaction has version 1, empty inputs, empty outputs and locktime equal to its zero-based position.
Its base bytes are `01 00 00 00 00 00` followed by four little-endian locktime bytes.
Sizes range from 0 through 16.
Each mutation duplicates the final `n & -n` leaves, unless that would duplicate the entire tree.

There are at most three successive mutations per initial list.
Core's loop excludes size zero through its early break.
This fixture adds the empty case with the zero root and a false mutation flag from `MerkleComputation`.
The resulting 34 records include odd levels, complete-subtree duplicates and final sweeps across several levels.

Python `hashlib` computes transaction IDs and roots independently of DogeLib.
Its mutation computation transcribes the production leaf pass and final sweep, rather than a scan of padded levels.
The test checks each record's root and mutation flag, and checks every unmutated leaf list against DogeLib's transaction IDs.

A local C++ driver also passed all 34 leaf lists to the pinned `ComputeMerkleRoot`.
Its roots and mutation flags agreed with every recorded expectation.
The build used unmodified `merkle.cpp`, `sha256.cpp`, `uint256.cpp` and `utilstrencodings.cpp` from the pin, with unused sections discarded.
The committed [Core harness and comparator](../../docs/core-harness.md#the-core-harness) repeat the fixture comparison and add generated subtree duplications.
These finite cases do not prove equivalence to Core for every input.

The Core compatibility domain has at most 2^31 leaves because larger lists can wrap its final sweep counter.
[docs/soundness/headers.md](../../docs/soundness/headers.md#pure-headers-and-transaction-merkle-roots) explains the wrap and undefined shift at the pinned revision.
The Lean definitions remain total on all finite lists without a rejection rule.

## Merkle branches

`merkle-branch.json` holds Merkle branches for `merkleBranch` and `merkleRootFromBranch`.
`derive_merkle_branches.py` writes it, and its docstring states the method and the inputs:

```bash
python3 -I tests/block/derive_merkle_branches.py tests/block/merkle-branch.json
```

**Method.** The script uses Python `hashlib` and its own readers, without DogeLib and without Core.
It holds every level of the tree, and it gives an odd level a copy of its last hash.
The branch of a position has the other hash of its pair at each level below the root.

Core's test has this method as `BlockGetMerkleBranch` (`src/test/merkle_tests.cpp`, lines 42 to 55, at commit `e0a1c157791544e818c901bd9341896965afbf9d`).
`merkle_test` compares it with `BlockMerkleBranch`, and folds each branch to the root (lines 118 to 131).
The production code builds a branch in one pass over the leaves instead.

**Inputs.** The file has two parts:

- `deterministic`: the leaf lists of the records of `merkle.json` with `mutation` 0 and a size from 1 to 16.
  The expected root is the root of that record.
- `mainnet`: the 85 transactions of the mainnet block at height 145,000, from `mainnet-blocks/rule-changes/blocks.bin`.
  The script reads the header and the transactions with its own reader.
  The header must have the hash of Core's checkpoint at that height (`src/chainparams.cpp`, line 184).
  The expected root is bytes 36 to 67 of the header.

The script fails unless its own root of each list equals the expected root.
So each tree has a root that the script did not choose.
The recorded branches themselves have one source, the script.
`lake test` checks the branch and the fold of each of the 221 positions.
The same script wrote the leaves and the branches, so the check does not test the reader of the script against a second reader.

**Made transactions for a branch of another depth.** The known answer `merkleBranchAlternatives` has no fixture file.
`tests/KnownAnswers/Block.lean` holds its bytes, and no transaction is from a chain.

- For a branch that is shorter than the depth, it uses the made transactions `a`, `b` and `t` of `merkleInnerTransaction`.
- For a branch that is longer than the depth, `make_branch_step_transactions.py` made the transactions `t4` and `u` and the hash `b4`.
  Its docstring states the method and the inputs.

```bash
python3 -I tests/block/make_branch_step_transactions.py
```

The script uses Python `hashlib` only.
It tries the lock times of a fixed transaction in the order 0, 1, 2.
It takes the first one whose ID has the byte 1 at offset 4.
That lock time is 42.

The 64 bytes of `u` are that ID and then 32 fixed bytes.
They have the layout of a transaction with one input and one output.
The script prints the bytes, the two IDs and the root, and the test compares the DogeLib results with them.

## Partial Merkle trees

`partial-merkle-tree.json` holds known answers for `PartialMerkleTree`, the model of Core's `CPartialMerkleTree`.
`derive_partial_merkle_trees.py` writes it, and its docstring states the method, the inputs and the reading of each hand-written tree:

```bash
python3 -I tests/block/derive_partial_merkle_trees.py
python3 -I tests/block/derive_partial_merkle_trees.py --check
```

**Method.** The script uses Python `hashlib` and the builder of `scripts/partial_merkle_tree.py`, without DogeLib and without Core.
That builder follows `CalcTreeWidth`, `CalcHash`, `TraverseAndBuild` and the serialization of Core at commit `e0a1c157791544e818c901bd9341896965afbf9d` (`src/merkleblock.h` and `src/merkleblock.cpp`).
Each expected root is the root of the full tree, which the script computes level by level.

**Inputs.** The file has five parts:

- `pmt_test1`: the rule of Core's test of that name (`src/test/pmt_tests.cpp`, lines 33 to 109).
  The twelve counts and the transaction IDs are Core's.
  Core takes its masks from `insecure_rand`. The file takes 14 masks for each count from Python's `random.Random` with the seed 20261210, with Core's inclusion chances.
- `malleability`: the twelve IDs and the mask of Core's `pmt_malleability` (lines 111 to 125).
- `node`: the five transaction IDs of the mainnet block at height 1034383, from `mainnet-blocks/rule-changes/blocks.bin`.
  The script requires that its tree for position 2 is the tree in the `gettxoutproof` result of [`mainnet-txoutproof`](mainnet-txoutproof/README.md).
- `accepted` and `rejected`: twelve trees that the script writes by hand from made hashes.
  The docstring gives the result of each tree with the line of Core that decides it.
- `builder_errors`: an empty list, and a mask that is shorter than the list.

`lake test` checks each part (`tests/KnownAnswers/PartialMerkleTree.lean`).
The serialized trees of `pmt_test1` have one source, the Python builder, which follows the same lines of Core as the model.
The node result is evidence of another kind: Core at v1.14.9 wrote its bytes.
No check runs Core.

## Licence

The mainnet headers, payloads and transactions are public chain data, not server software or explorer text.
The deterministic list construction adapts MIT-licensed Dogecoin Core test code.
The adaptation records fixed expectations and omits random sizes and branch tests.
Core's licence is in [`../../LICENSES/dogecoin-core-MIT.txt`](../../LICENSES/dogecoin-core-MIT.txt).
The original notice for `src/test/merkle_tests.cpp` is:

```text
Copyright (c) 2015-2016 The Bitcoin Core developers
Distributed under the MIT software license, see the accompanying
file COPYING or http://www.opensource.org/licenses/mit-license.php.
```

## Core header proof-of-work report

`core-header-pow.json` records a pinned Core `CheckAuxPowProofOfWork` run on all 321 full-header fixtures used by `HeaderPow.lean`.
The inputs are the three headers of `mainnet.json`, the 312 range headers and the six complete headers of `auxpow-headers.json`.
Each record identifies exact input bytes by SHA-256, height and selected parameter height.
The report gives the mainnet parameters and the generic scrypt build variant.

The recorded verdicts come directly from the built Core harness on these input bytes.
No Lean output supplies an expected result.
All 321 Core verdicts accept.
The oracle fixture runner checks that every identity still agrees with the committed inputs.
The Core comparator reruns the requests and checks the recorded verdicts.

`core-oracle --check-auxpow-fixtures` separately reconstructs the 26 deterministic `check_auxpow` cases using Core classes.
Every Core comparison checks the resulting bytes and arguments against `check-auxpow.json`, then checks Core's verdicts.
The harness adaptation is in `harness/core/auxpow_fixtures.inc`, with its source and licence notice.
This byte check closes the stage 3 item deferred to stage 5 on pull request #99.

The committed generator captures both reports from Core without invoking Lean:

```bash
python3 -I scripts/capture_header_pow.py build/core-harness/core-oracle .lane/header-pow-capture --capture-date 2026-11-06
```

The command writes `core-header-pow.json` and `auxpow-pow.json` into the scratch directory.
Tests compare the committed expectations and never replace them.
The reports record this generator and capture date.

`auxpow-pow.json` contains the 12 runtime-mined predicate cases from pinned Core's `auxpow_pow`, lines 360 to 450.
The harness ports `mineBlock` from lines 327 to 356, and reruns the entire construction on every Core comparison.
It checks all 11 mining assertions and both version/hash assertions.
The report records the exact pure bytes, optional payload bytes, Core verdicts and regtest parameters.

Two cases deliberately disagree between the flag and payload presence, so they cannot be serialized as full headers.
The split form of `block.check_pow` preserves those in-memory states and compares both implementations on identical components.
The ten serializable cases also pass through the complete full-header reader.
These snapshots record comparison evidence, rather than fixed source-test known answers.

## Contextual check headers

Three subdirectories hold public mainnet pure headers for the contextual header check.
Each has its own README, which records its sources, fetch date and anchor hash, and its own `SHA256SUMS`:

- `mainnet-auxpow-activation-headers/`: heights 371320–371340, around AuxPoW activation.
- `mainnet-bip65-headers/`: heights 3464739–3464760, around `BIP65Height`.
- `mainnet-bip66-headers/`: heights 1032483–1034390, around `BIP66Height`.
