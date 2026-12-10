# Model read: the coin set, CheckTxInputs and ConnectBlock

- Reader: Gemini 4 (Antigravity), an independent model reviewer, not a human
- Date: 2026-12-09
- DogeLib: 91f3b63. Core: e0a1c157791544e818c901bd9341896965afbf9d
- Scope: `DogeLib/Block/{Coins,TxInputs,SigOpCost,Connect,Validate}.lean`, `DogeLib/Script/Error.lean`, `DogeLib/Block/Exports/{Validate,Oracle,Snapshot}.lean`, `harness/core/core_block_validate.inc` and `docs/oracle.md` (section *Block validation*), with the specified dependencies, against the pinned Core source.

## Result

The read found no consensus-divergent verdict or state discrepancy in the Lean validation definitions (`Coins`, `TxInputs`, `SigOpCost`, `Connect`, `Validate` and `ScriptError.description`), including `getSigOpCountAccurate` over `foldOps` and `p2shSigOpCount` over `lastPushLoop`.
It found three domain-boundary discrepancies between the `block.validate` oracle adapter and the Core harness on edge requests outside mainnet ranges.
Confidence is high from line-by-line source inspection without execution.

## Findings

### 1. Carried tip height in `block.validate` bypasses the harness's `2147483645` predecessor limit after an accepted block

- **Lean:** [Oracle.lean:346–347](../../DogeLib/Block/Exports/Oracle.lean#L346-L347), [Validate.lean:251](../../DogeLib/Block/Exports/Validate.lean#L251), [Validate.lean:340](../../DogeLib/Block/Exports/Validate.lean#L340).
- **Harness:** [core_block_validate.inc:631](../../harness/core/core_block_validate.inc#L631), [core_block_validate.inc:846](../../harness/core/core_block_validate.inc#L846), [core_block_validate.inc:1007–1017](../../harness/core/core_block_validate.inc#L1007-L1017).
- **Difference:** The harness checks `height <= 2147483645` only when it parses the initial `chain` array.
  Lean checks `2147483646 ≤ prev.nHeight` inside `viewStates` on every step and every `reportVersionBits` call.
  When a request starts at predecessor height `2147483645` and accepts a block at height `2147483646`, the carried tip reaches `2147483646`.
  Lean then rejects a second block (or `version_bits_heights: [2147483646]`) with a request error, while the harness runs Core at candidate height `2147483647` (and if that block is accepted and a third block follows, `tip->nHeight + 1` at line 846 overflows 32-bit signed `int`).
- **Concrete reproducer:** Build a `block.validate` request with `check_pow: false`, a 32-byte `bip34_ancestor_hex`, and contiguous `chain` entries from `2147483509` to `2147483645` at time `1500000000`.
  Supply two linked valid coinbase-only blocks in `blocks_hex` (or one such block with `version_bits_heights: [2147483646]`).
- **Severity:** domain-boundary.
- **Confidence:** high.

### 2. Empty block lists skip `chain` height-bound and contiguity checks in the Lean oracle

- **Lean:** [Validate.lean:173–182](../../DogeLib/Block/Exports/Validate.lean#L173-L182), [Validate.lean:266–295](../../DogeLib/Block/Exports/Validate.lean#L266-L295), [Validate.lean:408–415](../../DogeLib/Block/Exports/Validate.lean#L408-L415).
- **Harness:** [core_block_validate.inc:617–636](../../harness/core/core_block_validate.inc#L617-L636).
- **Difference:** `validateStart` parses `chain` entry heights as `UInt32` and defers `Work.validateWorkView` and the `< 2147483646` bound to `viewStates` inside `runStates`.
  When `blocks_hex` is empty (or `blocks_file` has zero records) and `version_bits_heights` does not match the tip height, `runStates` never runs and the Lean oracle returns `ok` with `"blocks": []`.
  The Core harness enforces `0 <= height <= 2147483645` and consecutive heights while building `chain` before the block loop, returning a request error.
- **Concrete reproducer:** Send a `block.validate` request with `"blocks_hex": []`, `"coins": []`, `"bip34_ancestor_hex": null`, and `"chain": [{"height": 10, "time": 1500000000, "bits": 504365040}, {"height": 5, "time": 1500000000, "bits": 504365040}]`.
- **Severity:** domain-boundary.
- **Confidence:** high.

### 3. A first-period boundary in the CSV window returns a JSON spec error in Lean but aborts the Core harness

- **Lean:** [Validate.lean:191](../../DogeLib/Block/Exports/Validate.lean#L191), [Validate.lean:198–199](../../DogeLib/Block/Exports/Validate.lean#L198-L199).
- **Harness:** [core_block_validate.inc:739](../../harness/core/core_block_validate.inc#L739), [core_oracle.cpp:1465–1467](../../harness/core/core_oracle.cpp#L1465-L1467).
- **Difference:** `Validate.lean:191` states that a boundary of the first period (`height = 10079`) at or after the CSV start time gives an error as in the harness.
  Lean returns a structured JSON error response `{"kind": "version_bits", "reason": "first_period"}` and continues serving requests.
  The harness throws `UnmappedCoreError`, writes no JSON response to standard output, and exits with status 3.
  Mainnet's height-`10079` boundary is in 2014, below CSV's `1462060800` start time, so mainnet chains never enter this branch.
- **Concrete reproducer:** Build a synthetic `block.validate` request with contiguous `chain` entries from `0` to `10079`, all at `time: 1462060800`.
  Set `bip34_ancestor_hex: null`, `coins: []`, and one candidate block at height `10080`.
- **Severity:** domain-boundary.
- **Confidence:** high.

## Checked and agreeing

Core paths are relative to `src/`, and Lean paths are relative to `DogeLib/`.

| Core construct (file:lines) | Lean definition (file:line) | Notes |
| --- | --- | --- |
| `CCoins`, `FromTx`, `ClearUnspendable`, `IsAvailable`, `IsPruned`, `Spend` (`coins.h:74–234`, `coins.cpp:35–42`) | `TxCoins`, `ofTx`, `isPruned`, `available`, `spend` (`Block/Coins.lean:91–118`) | Stated omissions (`nVersion`, `Cleanup` trailing nulls, pruned entries, cache flags and cache layers) preserve every validation read. |
| `AccessCoins`, `HaveInputs`, `GetOutputFor`, `ModifyNewCoins` (`coins.cpp:72–162,265–296`) | `accessCoins`, `coin`, `haveUnspent`, `spend`, `addTx` (`Block/Coins.lean:131–168`) | Lookup, full-spend pruning and coinbase replacement agree. Non-coinbase unpruned overwrite is guarded by `newCoinsExist`. |
| `CScript::IsUnspendable` (`script/script.h:31,82,635–638`) | `isUnspendable` (`Block/Coins.lean:65–75`) | First byte `OP_RETURN` (`0x6a`) or script length strictly above `10,000`. |
| `UpdateCoins` (`validation.cpp:1366–1396`) | `spendInputs`, `addTx`, `createdCoins`, `connectTransaction` (`Block/Coins.lean:185–194`, `Block/Connect.lean:301–329`) | Non-coinbase inputs spent in input order before adding spendable outputs in output order. |
| `Consensus::CheckTxInputs` (`validation.cpp:1415–1460`) | `coinbaseMaturity`, `checkInputValues`, `checkTxInputs` (`Block/TxInputs.lean:67,114–141`) | Caller-supplied coins omit redundant `HaveInputs`. Maturity selected by coin height (`30` below `145,000`, `240` from `145,000`), `int64_t` overflow checked before `MoneyRange`, and reasons, DoS scores (`0` for premature coinbase spend, `100` otherwise) and codes (`0x10`) agree. |
| `CheckInputs` (`validation.cpp:1462–1519`) | `checkInputScript`, `checkInputScripts`, `checkInputs` (`Block/Connect.lean:253–288`) | `checkTxInputs` runs before all scripts. Scripts run in input order, and second-run reclassification keeps the first run's `ScriptError` with DoS `0`/code `0x40` (`non-mandatory`) or DoS `100`/code `0x10` (`mandatory`). |
| `STANDARD_NOT_MANDATORY_VERIFY_FLAGS` (`policy/policy.h:88–105`, `script/standard.h:43`, `script/interpreter.h:33–109`) | `standardNotMandatoryVerifyFlags` (`Block/Connect.lean:107–113`, `Script/Flags.lean:24–56`) | All 14 included bits and both excluded bits (`P2SH` and `SIGPUSHONLY`) match. |
| `ScriptErrorString` (`script/script_error.h:9–68`, `script/script_error.cpp:8–95`) | `ScriptError.description` (`Script/Error.lean:172–212`) | Every error string matches character for character, including `unknownError` and `cleanStack` falling through to `"unknown error"`. |
| `CScript::GetSigOpCount(true)` and `GetSigOpCount(const CScript&)` (`script/script.cpp:156–211`, `script/script.h:555–561`) | `opcodeSigOpsAccurate`, `accurateStep`, `getSigOpCountAccurate`, `lastPushLoop`, `p2shSigOpCount` (`Block/SigOpCost.lean:53–127`) | `foldOps` tracks `lastOpcode` from `0xff` (`OP_1..OP_16` decoded as `last - 0x50`, `OP_0` and failed reads taking `20` or stopping). `lastPushLoop` via `nextOp` returns `0` on failed reads or opcodes `> OP_16` and clears `data` on non-push opcodes `<= OP_16`. |
| `GetP2SHSigOpCount`, `GetTransactionSigOpCost`, `CountWitnessSigOps` (`validation.cpp:489–521`, `script/interpreter.cpp:1544–1550`) | `getP2SHSigOpCount`, `getTransactionSigOpCost` (`Block/SigOpCost.lean:134–148`, `Script/Verify.lean:95–96`) | Each `unsigned int * int` product wraps modulo `2^32` before widening to `int64_t`. Coinbase and `!p2sh` skip P2SH sigops, and witness sigops are `0` without `SCRIPT_VERIFY_WITNESS`. |
| `SequenceLocks` with `nLockTimeFlags = 0` (`validation.cpp:309–384`) | Sequence-lock omission and `csvActive` guard (`Block/Connect.lean:67–74,357`) | Stated reason holds: `flags = 0` makes `CalculateSequenceLocks` return `(-1, -1)`, which cannot fail `EvaluateSequenceLocks` against nonnegative block height and median time. |
| Mainnet constants (`chainparams.cpp:84–92,131,160`) | `coinbaseMaturity`, `bip66Height`, `bip65Height`, `bip34Hash?`, `genesisHash?` (`Block/TxInputs.lean:67`, `Block/Connect.lean:95–102`) | Heights (`145,000`, `1,034,383`, `3,464,751`), `BIP34Hash` and genesis hash match in internal byte order. |
| `ConnectBlock` up to `fJustCheck` (`validation.cpp:1783–2009`) | `addFee`, `connectTransaction`, `connectTransactions`, `connectBlock` (`Block/Connect.lean:233–240,309–369`) | `CheckBlock(!fJustCheck, !fJustCheck)`, genesis short-circuit, `fEnforceBIP30`, height script flags, `HaveInputs`, sigop limit `80,000`, `addFee` before `CheckInputs`, `UpdateCoins` and `bad-cb-amount` agree. Partial-view and `AbortNode` exclusions are documented. |
| `AcceptBlockHeader`, `AcceptBlock`, `TestBlockValidity` (`validation.cpp:3205–3267,3288–3366,3412–3433`) | `validateBlock` (`Block/Validate.lean:119–139`) | Five-check order, genesis skip of steps 1 and 2, `fJustCheck = true` in step 5, and documented index/disk/chain-selection omissions hold. |
| Coin inputs, snapshots, state carry and digests (`harness/core/core_block_validate.inc:68–102,189–298,329–414,466–504,883–1046`, `docs/oracle.md:644–902`) | `coinRecord`, `changesDigest`, `setDigest`, `coinEntry`, `argCoins`, `csvWindowState`, `validateStep` (`Block/Exports/Validate.lean:51–132,193–376`, `Block/Exports/Snapshot.lean:82–267`) | Coin bounds, snapshot checks, CSV window walk, accepted-block carry and rejected-block rollback agree inside the compared domain. Big-endian `txidKey` ordering and `SHA256d` `changes_digest_hex` and `set_digest_hex` bytes also agree. |

## Not checked

- `Proofs/`, which the brief excluded.
- Core statements in `ConnectBlock` after `if (fJustCheck) return true;` (undo files, transaction index writes, `SetBestBlock` inside `ConnectBlock`, and signals).
- Cryptographic internals of `coreVerifier` and Boost `mt19937` draws inside `getDogecoinBlockSubsidy` (covered in [crypto.md](crypto.md) and [subsidy.md](subsidy.md)).
- Harness-only extensions (`coins_db`, `snapshot_heights`, `digest_heights` and `force_csv_active`) that `dogelib-oracle` does not accept.
- No build, test or differential comparison ran.

## After the read

This section is an addendum, not part of the read.

- This read replaces the 2026-11-17 read at DogeLib `8748567` after [#183](https://github.com/dghelm/DogeLib/pull/183) defined `getSigOpCountAccurate` over `foldOps` with `accurateStep` and added `lastPushLoop` for `p2shSigOpCount`.
- The first two findings of the 2026-11-17 read concerned failed `connectBlock` calls.
  `connectBlock` returns no partially mutated `CoinSet` on failure, and it does not model `AbortNode` when `fJustCheck` is false.
  *What a failure leaves out* in `DogeLib.Block.Connect` (lines 60 to 65) now states both exclusions.
- After the third finding of the 2026-11-17 read, `core_block_validate.inc:631` and [docs/oracle.md](../oracle.md#block-validation) refused an initial `chain` entry at height `2,147,483,646` or above to match `viewStates`. Finding 1 above notes that an accepted block at `2,147,483,646` can still advance the carried tip to that height within a multi-block request.
- The fourth finding of the 2026-11-17 read claimed that `docs/oracle.md` was wrong to say `BIP34Hash` equality never occurs on mainnet.
  That finding was incorrect, and `docs/oracle.md` remains accurate.
  `BIP34Hash` (`80d13642…1e797a`, `src/chainparams.cpp:85`) is the hash of mainnet block `1,032,483` ([fixture](../../tests/block/mainnet-bip66-headers/README.md)), whereas block `1,034,383` (`BIP34Height`) has hash `251f53c3…39f7f6` in the committed rule-change fixture.
  So the ancestor at `BIP34Height` never equals `BIP34Hash` on mainnet ([design record 0010, section 2](../design/0010-block-validity.md#2-facts-at-the-pin)).
