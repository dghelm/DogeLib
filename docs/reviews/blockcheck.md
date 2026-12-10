# Model read: Block codec, CheckTransaction and CheckBlock

- Reader: Gemini 4 (Antigravity), an independent model reviewer, not a human
- Date: 2026-12-09
- DogeLib: 91f3b63. Core: e0a1c157791544e818c901bd9341896965afbf9d
- Scope: `DogeLib/Transaction/{Check,SigOps}.lean`, `DogeLib/Block/{Block,Check}.lean`, and the specified dependencies in `DogeLib/Transaction/LegacySighash.lean` and `DogeLib/Block/{AuxPow,Merkle,ProofOfWork}.lean`, against the pinned Core source.

## Result

The read found no consensus-divergent discrepancy, domain-boundary discrepancy or documentation discrepancy inside the declared domains.
The `Std.TreeSet` duplicate-input check `hasDuplicate` and the linear instruction fold `foldOps` in `Script.getSigOpCount` agree with Core's `CheckTransaction` and `CScript::GetSigOpCount(false)`.
Confidence is high from line-by-line source inspection without execution, subject to the exclusions below.

## Findings

None.

## Checked and agreeing

Core paths are relative to `src/`, and Lean paths are relative to `DogeLib/`.

| Core construct (file:lines) | Lean definition (file:line) | Notes |
| --- | --- | --- |
| `validation.cpp:527–536`, `consensus/consensus.h:17` | `Transaction/Check.lean:50,170–175` | Empty inputs, empty outputs, then base serialized size against `MAX_BLOCK_BASE_SIZE = 1000000` (`>` is strict, so `1,000,000` bytes passes). |
| `validation.cpp:539–549`, `amount.h:16–33` | `Transaction/Check.lean:53,111–119,176–178` | Signed `int64_t` output amounts checked in order for `< 0`, `> MAX_MONEY` (`10^18`, inclusive), and running total `> MAX_MONEY`. |
| `validation.cpp:546–548`, integer-addition rationale | `Transaction/Check.lean:21–25` | Stated reason holds: before `nValueOut += txout.nValue`, both operands lie in `[0, 10^18]`, so the sum lies in `[0, 2 * 10^18]` below `2^63 - 1` and cannot overflow `int64_t` or go negative. |
| `validation.cpp:552–559`, `primitives/transaction.h:43–47` | `Transaction/Check.lean:127–157,179–180` | `bytesValue o.hash.val < 2^256` makes `OutPoint.key` injective on 32-byte hash and 32-bit index, matching `std::set<COutPoint>` equivalence under `operator<`. `hasDuplicateFrom` over `Std.TreeSet Nat` respects `fCheckDuplicateInputs`. |
| `primitives/transaction.h:41,354–357` | `Transaction/Check.lean:56–62` | `isNull` requires zero hash and index `0xffffffff`. `isCoinBase` requires a single input whose prevout is null. |
| `validation.cpp:561–574` | `Transaction/Check.lean:181–189` | Duplicate check precedes coinbase and null-prevout checks. Coinbase `scriptSig` accepts 2 through 100 bytes inclusive, and non-coinbase rejects any null prevout. |
| `validation.cpp:530–571`, `consensus/validation.h:13,35–49` | `Transaction/Check.lean:65–104` | All nine reject reasons match, with DoS score 10 for `vinEmpty`, `voutEmpty` and `prevoutNull` and 100 otherwise, reject code `0x10`, and `corruptionPossible` false. |
| `script/script.h:497–552` | `Transaction/SigOps.lean:75–122`, `Transaction/LegacySighash.lean:130–148` | `dropExact`, `pushStep` and `nextOp` match `GetOp2` for direct pushes and `OP_PUSHDATA1/2/4` lengths and failure stops within the documented `< 2^31`-byte script domain. |
| `script/script.cpp:156–177`, `script/script.h:28,161–164` | `Transaction/SigOps.lean:49–72,166–184` | `foldOps` stops at end-of-script or first failed `nextOp` and preserves the accumulated count. `0xac` and `0xad` add 1, `0xae` and `0xaf` add 20, and push payloads are skipped. |
| `script/script.cpp:170–174`, inaccurate-mode rationale | `Transaction/SigOps.lean:31–32` | Stated reason holds: `fAccurate = false` skips the `lastOpcode` branch unconditionally. |
| `validation.cpp:475–487` | `Transaction/SigOps.lean:36–39,190–193` | Sums every input `scriptSig` (coinbase included) and every output `scriptPubKey`. Natural-number sum modulo `2^32` equals Core's `unsigned int` sum. |
| `primitives/block.h:37–48,87–91`, `serialize.h:245–274,676–692,801–805` | `Block/AuxPow.lean:146–180,210–224`, `Block/Block.lean:77–125` | Full header (with AuxPoW tail field order and missing-payload writer exclusion documented), bounded CompactSize `vtx` count rejecting `> 0x02000000` before reading transactions, ordered `CTransactionRef` reads in stream mode, and prefix/complete remainders agree. |
| `serialize.h:947–951`, `validation.cpp:535,2972` | `Block/Block.lean:133–142` | Both size limits measure base serialization (`SERIALIZE_TRANSACTION_NO_WITNESS`) with unsigned `size_t` comparisons. |
| `consensus/merkle.cpp:46–136,158–166` | `Block/Merkle.lean:31–116` | Empty root zero, singleton unchanged, odd-level duplication, and complete-aligned-pair mutation flag agree within the documented `<= 2^31`-leaf and non-default-`CTransaction` domain. |
| `validation.cpp:2927–2937`, `dogecoin.cpp:89–125` | `Block/ProofOfWork.lean:149–175`, `Block/Check.lean:147–148` | `fCheckPOW` gate, height-zero network parameters and `high-hash` rejection (DoS 50, code `0x10`, corruption false) agree. |
| `validation.cpp:2951–2963` | `Block/Check.lean:112–114,150–152` | Merkle root mismatch precedes mutation check under `fCheckMerkleRoot`. Reasons, DoS 100, code `0x10` and `corruptionPossible = true` agree. |
| `validation.cpp:2971–2980` | `Block/Check.lean:153–160` | Empty `vtx`, transaction count `> 1000000` and base byte size `> 1000000` (`bad-blk-length`) precede coinbase placement (`bad-cb-missing`, then `bad-cb-multiple`), all with DoS 100, code `0x10` and corruption false. |
| `validation.cpp:2983–2986`, `consensus/validation.h:35–54` | `Block/Check.lean:89–114,120–125,162–163` | First failing transaction stops the loop. `state.Invalid` adds 0 to `nDoS`, keeps `CheckTransaction`'s reason and code `0x10`, and keeps `corruptionPossible` false on a fresh state. |
| `validation.cpp:2988–2994`, `primitives/transaction.h:17`, `consensus/consensus.h:19` | `Block/Check.lean:39–41,62–65,128–129,165–167` | Stated modular reason holds: `nSigOps * WITNESS_SCALE_FACTOR` multiplies `unsigned int` by `int` in `unsigned int` (modulo `2^32`) before lossless widening to `int64_t` against `MAX_BLOCK_SIGOPS_COST = 80000` (inclusive). |
| `validation.cpp:2943–2944,2996–2997`, `primitives/block.h:74–98` | `Block/Check.lean:28–36,132` | Stated `fChecked = false` domain holds for a fresh `CBlock`, and deserialization into an already-checked object is explicitly excluded. |
| Witness stacks of `block.vtx` in `CheckTransaction` and `CheckBlock` | `Transaction/Check.lean:15–17`, `Block/Check.lean:25–26,142` | No statement of `CheckTransaction` or `CheckBlock` reads witness stacks of `block.vtx`: sizes, txids and legacy sigops read base fields only. |

## Not checked

- SHA-256 and scrypt compression internals, compiler substitutions, and `Proofs/` and `Exports/`. The termination lemmas in `Transaction/SigOps.lean` and `Block/Merkle.lean` were checked only as termination obligations.
- `CDataStream` cursor wrapping across `2^32` bytes ([readers.md](readers.md)), C++ allocation failures, and calls that pass a pre-populated `CValidationState`.
- No build, test or differential comparison ran.

## After the read

This section is an addendum, not part of the read.

- This read replaces the 2026-11-13 read at DogeLib `6ca6373` after [#183](https://github.com/dghelm/DogeLib/pull/183) defined `hasDuplicate` over `Std.TreeSet Nat` and `Script.getSigOpCount` over `foldOps` and `nextOp`.
- The 2026-11-13 read reported one documentation-only finding on `fChecked`.
  `CBlock::SerializationOp` reads the header and `vtx` without resetting `fChecked` (`src/primitives/block.h`, lines 87 to 91), so deserializing into an existing checked `CBlock` leaves `fChecked` true.
  The module documentation of `DogeLib.Block.Check` (lines 32 to 35) now states that `fChecked` is false for a new `CBlock`.
  It excludes a read into an object that already has `fChecked` set.
  [docs/soundness/blocks.md](../soundness/blocks.md#block-codec-checktransaction-and-checkblock) and [docs/oracle.md](../oracle.md#transaction-and-block-checks) state the same restriction.
  The Core harness reads each block into a new `CBlock`, and stops if `fChecked` is set before the call.
