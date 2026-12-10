# Model read: Transactions, serialization and legacy signature hashing

- Reader: Gemini 4 (Antigravity), an independent model reviewer, not a human
- Date: 2026-12-09
- DogeLib: 91f3b63. Core: e0a1c157791544e818c901bd9341896965afbf9d
- Scope: `DogeLib/Transaction/{Types,Serialization,Witness,Txid,LegacySighash,LegacySighashReference}.lean`, against the Core transaction, serialization and signature-hash code that the [brief](briefs/sighash.md) names. Both working trees matched the requested revisions and were clean.

## Result

The read found no consensus-divergent discrepancy, domain-boundary discrepancy or documentation discrepancy inside the declared domains.
The packed preimage writer `legacyPreimageBytes` and `legacySignatureHash` agree byte for byte with `legacyPreimage` and with Core's `SignatureHash` in `SIGVERSION_BASE`.
Confidence is high from line-by-line source inspection, without execution of Lean or Core.

## Findings

None.

## Checked and agreeing

Core paths below are relative to `src/`.
Lean paths are relative to `DogeLib/Transaction/`.

| Core construct (file:lines) | Lean definition (file:line) | Notes |
| --- | --- | --- |
| `primitives/transaction.h:26–41` | `Types.lean:51–60` | Outpoint fields, wire widths and null constant (`0xffffffff` index with zero hash). |
| `primitives/transaction.h:69–72,112–116` | `Types.lean:71–78`, `Serialization.lean:71,103,129,151,183` | Input field order (`prevout`, `scriptSig`, `nSequence`). Witness excluded from standalone input serialization. |
| `primitives/transaction.h:139–161` | `Types.lean:81–90`, `Serialization.lean:77,107,133,155,187`, `LegacySighash.lean:257` | Two's-complement `int64_t` amount bits preserved. Null output uses `-1` (`0xffffffffffffffff`) and empty script. |
| `primitives/transaction.h:296–299` | `Types.lean:92–105` | Signed 32-bit `nVersion` bits and unsigned 32-bit `nLockTime`. |
| `serialize.h:66–108,170–192`, `uint256.h:97–107` | `Serialization.lean:95–138` | Little-endian fixed-width integers and unchanged 32-byte hash order in list and packed codecs. |
| `serialize.h:26,220–274,569–698` | `Serialization.lean:143–197` | Canonical CompactSize, inclusive `MAX_SIZE = 0x02000000`, count rejection before element reads, and first-error order in list and slice readers. |
| `primitives/transaction.h:15,210–243` | `Serialization.lean:168–172,193–197,214–227` | Base mode (`SERIALIZE_TRANSACTION_NO_WITNESS`) reads no flags byte even when `vin` is empty. Prefix and complete readers match in list and slice forms. |
| `primitives/transaction.h:219–230` | `Witness.lean:111–129` | Empty initial `vin` reads one flags byte. Zero flags produce empty `vin` and `vout` without reading an output count. Nonzero flags read replacement `vin` and `vout`. |
| `primitives/transaction.h:231–242` | `Witness.lean:133–136,152–170` | Witness stack reads run when bit 0 is set and precede `unknownOptionalData` (`flags & 0xfe != 0`), which precedes `nLockTime`. |
| `script/script.h:647–660`, `primitives/transaction.h:371–379` | `Witness.lean:49–66,93–94` | Empty stack (`[]`) differs from a stack with one empty item (`[[]]`). `hasWitness` tests whether any stack is nonempty. |
| `primitives/transaction.h:245–272` | `Witness.lean:196–200` | Extended writer emits marker `0x00`, flags `0x01`, `vin`, `vout`, per-input stacks without an outer stack count, and `nLockTime` only when `hasWitness` holds. |
| `primitives/transaction.cpp:60–81`, `primitives/transaction.h:323,329–331`, `hash.h:21–31,130–170` | `Txid.lean:30–46`, `Witness.lean:207–209` | Double SHA-256 of base or witness serialization. Default-constructed `CTransaction()` zero-cache exception is documented on `txid` and `wtxid`. |
| `script/interpreter.h:22–28`, `script/interpreter.cpp:1064–1068` | `LegacySighash.lean:80–98` | `ANYONECANPAY` (`0x80`) and low-five-bit `NONE` (`2`) and `SINGLE` (`3`) tests, with all other low-five-bit values taking the `ALL` shape. |
| `script/script.h:497–552`, `prevector.h:34` | `LegacySighash.lean:106–165` | Direct pushes, `OP_PUSHDATA1/2/4` little-endian lengths, and cursor stop positions on short length fields or short data, within the documented `< 2^31`-byte script bound. |
| `script/interpreter.cpp:1072–1091` | `LegacySighash.lean:233–249` | `SerializeScriptCode` counts parsed `OP_CODESEPARATOR` opcodes and keeps `0xab` inside push data. On a trailing short push it writes the full count, then only the bytes up to the failed `GetOp` cursor. |
| `script/interpreter.cpp:1095–1113,1131–1134` | `LegacySighash.lean:264–285,358–384` | Selected input uses `scriptCodeBytes` and keeps its sequence. Other inputs use empty script and zero sequence under `NONE` or `SINGLE`. `ANYONECANPAY` writes count `1` and input `nIn`. Non-`ANYONECANPAY` reduces input count modulo `2^32`. List and packed writers agree. |
| `script/interpreter.cpp:1117–1123,1136–1139` | `LegacySighash.lean:294–303,386–400` | `NONE` writes count `0`. `SINGLE` writes `(nIn + 1) % 2^32` outputs with `TxOut.null` before `nIn`. `ALL` reduces output count modulo `2^32`. List and packed writers agree. |
| `script/interpreter.cpp:1128–1142,1225–1245`, `uint256.cpp:30–56` | `LegacySighash.lean:309–348,402–417` | Input-index check precedes `SINGLE` output-index check. Both return `legacyOne` (`01` followed by 31 zero bytes in wire order). Otherwise `legacyPreimageBytes` appends `version`, inputs, outputs, `lockTime` and little-endian `hashType`, and `legacySignatureHash` applies double SHA-256. |
| `script/script.h:570–596` | `LegacySighashReference.lean:54–127` | `FindAndDelete` removes nonempty matches at instruction boundaries and keeps `[pc2, end())` when `GetOp` stops. Both the `< 2^31`-byte script bound and the `int` count bound are documented. |
| `test/sighash_tests.cpp:28–88` | `LegacySighashReference.lean:147–225` | Transformation reference agrees with `SignatureHashOld` within the documented `< 2^32` input and output bounds, and documents the short-push difference from `CTransactionSignatureSerializer`. |

## Not checked

- `DogeLib/Transaction/Check.lean` and `DogeLib/Transaction/SigOps.lean`, which are outside the six modules of the brief and are covered in [blockcheck.md](blockcheck.md).
- `Proofs/` and `Exports/`, which the brief excluded. The three termination lemmas in `LegacySighash.lean` and the four length lemmas in `LegacySighashReference.lean` were checked only as termination and subtype obligations of those definitions.
- SHA-256 compression internals. Only double-SHA-256 composition and digest byte order were compared.
- The `SIGVERSION_WITNESS_V0` branch of `SignatureHash`, `TransactionSignatureChecker::CheckSig` and the interpreter's preparation of `scriptCode`, which the module explicitly excludes.
- `CDataStream` cursor wrapping across `2^32` bytes, which belongs to the stream and reader layer ([readers.md](readers.md)), and C++ allocation failures.
- No build, test or differential comparison ran.

## After the read

This section is an addendum, not part of the read.

- This read replaces the 2026-11-11 read at DogeLib `865754b` after [#173](https://github.com/dghelm/DogeLib/pull/173) added the packed preimage writer `legacyPreimageBytes` and defined `legacySignatureHash` over it.
- The 2026-11-11 read reported one domain boundary on Core's default constructor `CTransaction()`.
  That constructor initializes its cached hash to zero, and Core's copy constructor copies the cache, so `GetHash()` and `GetWitnessHash()` return zero on those objects.
  The doc comments of `Transaction.txid` and `WitnessTransaction.wtxid`, [docs/soundness/transactions.md](../soundness/transactions.md#transactions) and [COVERAGE.md](../../COVERAGE.md) now state that boundary.
- The doc comment of `readOp` (`LegacySighash.lean:123–128`) now also states the `< 2^31`-byte script bound from `prevector`'s `int32_t` iterator difference ([script.md](script.md#after-the-read)).
