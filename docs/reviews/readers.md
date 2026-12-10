# Model read: Bounded readers and base serialization

- Reader: Gemini 4 (Antigravity), an independent model reviewer, not a human
- Date: 2026-12-09
- DogeLib: 91f3b63. Core: e0a1c157791544e818c901bd9341896965afbf9d
- Scope: `DogeLib/Serialization/{Bytes,Reader,CompactSize,CountedList,Codec,PackedCodec}.lean` and `DogeLib/Base/{Bytes,ByteSlice}.lean`, against the Core code that the [brief](briefs/readers.md) names.

## Result

The read found no consensus-divergent discrepancy in the compared definitions, including the `(bs.take n).length = n` length tests of `Serialization.decodeBytes` and `CountedList.readBytes`.
It found two domain-boundary discrepancies in the stated correspondence with Core's `CDataStream` and `Unserialize_impl`.
Confidence is high from line-by-line source inspection without execution.

## Findings

### 1. `CompactSize` and `CountedList` byte readers omit `CDataStream`'s `2^32`-byte cursor bound

- **Lean:** [CompactSize.lean:218–256](../../DogeLib/Serialization/CompactSize.lean#L218-L256), [CompactSize.lean:269–288](../../DogeLib/Serialization/CompactSize.lean#L269-L288), [CountedList.lean:270–287](../../DogeLib/Serialization/CountedList.lean#L270-L287), [CountedList.lean:322–332](../../DogeLib/Serialization/CountedList.lean#L322-L332), [CountedList.lean:355–370](../../DogeLib/Serialization/CountedList.lean#L355-L370).
- **Core:** [streams.h:151](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/streams.h#L151), [streams.h:342–361](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/streams.h#L342-L361), [serialize.h:245–274](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L245-L274), [serialize.h:592–606](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L592-L606), [serialize.h:660–674](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L660-L674).
- **Difference:** `readFixed`, `decodeBitVecLE` and `readBitVecLE` require the read position plus the read size to stay below `2^32` for `CDataStream`.
  `CDataStream::read` computes `unsigned int nReadPosNext = nReadPos + nSize`.
  `CompactSize.decodeBounded` on one-byte markers (`< 253`), `CountedList.readByte`, `CountedList.readBytes`, `CountedList.decodeBoundedBytes` and their slice counterparts do not call `readFixed` or `decodeBitVecLE`, and do not state that bound.
  In addition, `CountedList.lean:281` says without a cursor bound that `CDataStream::read` fails whenever fewer than `n` bytes remain.
- **Concrete reproducers:** Take a platform with a 32-bit `unsigned int`.
  Advance a `CDataStream` of `2^32 + 2` bytes ending in `03 aa bb cc` to `nReadPos = 2^32 - 2`, and read a `std::vector<unsigned char>`.
  `ReadCompactSize` advances `nReadPos` to `2^32 - 1`, and the payload read wraps `nReadPosNext` to `2`.
  Core returns `[0xaa, 0xbb, 0xcc]` with `2^32` bytes left visible, whereas `decodeBoundedBytes` returns an empty remainder.
  Now take a `CDataStream` of `2^32` bytes at `nReadPos = 2^32 - 2` ending in `03 aa`.
  `nReadPosNext` wraps to `2 <= vch.size()`, so Core's `memcpy` reads past `vch` instead of throwing, whereas `decodeBoundedBytes` returns `truncated`.
- **Severity:** domain-boundary.
- **Confidence:** high from source inspection on a 32-bit-`unsigned int` platform.

### 2. `CountedList.readElemsBounded` omits the `sizeof(T) <= 5000000` termination bound of Core's general `Unserialize_impl`

- **Lean:** [CountedList.lean:241–246](../../DogeLib/Serialization/CountedList.lean#L241-L246), [CountedList.lean:306–317](../../DogeLib/Serialization/CountedList.lean#L306-L317).
- **Core:** [serialize.h:608–624](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L608-L624), [serialize.h:676–692](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/serialize.h#L676-L692).
- **Difference:** `CountedList.lean:241–245` says that `readElemsBounded` models `Unserialize_impl` for any element type except `unsigned char`.
  It also says that Core's step `5000000 / sizeof(T)` changes neither the elements read nor the error.
  Unlike the `unsigned char` specialization (`1 + 4999999 / sizeof(T)`), the general template computes `nMid += 5000000 / sizeof(T)` by integer division.
  When `sizeof(T) > 5000000` and `nSize > 0`, the quotient is `0`, so `nMid` remains `0` and Core's `while (nMid < nSize)` loop never terminates.
- **Concrete reproducer:** Define a serializable C++ struct `T` of `5,000,001` bytes and unserialize `std::vector<T>` from a stream starting with `0x01`.
  Core loops forever at `nMid = 0` before calling `Unserialize` on element `0`.
  Lean's `decodeBounded` calls `elem` once.
  Every Dogecoin protocol element type has `sizeof(T)` far below `5,000,000`.
- **Severity:** domain-boundary.
- **Confidence:** high from source inspection.

## Checked and agreeing

Agreement below holds inside the `nReadPos + nSize < 2^32` stream cursor bound and `1 <= sizeof(T) <= 5000000`.
Core paths are relative to `src/`, and Lean paths are relative to `DogeLib/`.

| Core construct (file:lines) | Lean definition (file:line) | Notes |
| --- | --- | --- |
| `ser_writedata8/16/32/64`, `serialize.h:66–84` | `Serialization/Codec.lean:125–127`, `Serialization/PackedCodec.lean:118–121` | Little-endian byte order and exact widths for all bit patterns. |
| `ser_readdata8/16/32/64`, `serialize.h:85–108` | `Serialization/Codec.lean:120–122,133–138`, `Serialization/PackedCodec.lean:110–115` | Values, consumed byte counts, suffixes and truncation on short input, with the `2^32` cursor bound stated. |
| Unsigned integer overloads, `serialize.h:172–190` | `Serialization/Codec.lean:146–159`, `Serialization/PackedCodec.lean:129–142` | Fixed-width instances for 8, 16, 32 and 64 bits. |
| `WriteCompactSize`, `serialize.h:220–242` | `Serialization/CompactSize.lean:98–102,145–149` | Exact thresholds at `253`, `2^16` and `2^32` across all `UInt64` values in list and packed writers. |
| `MAX_SIZE`, `serialize.h:26` | `Serialization/CompactSize.lean:178` | Inclusive bound `0x02000000`. |
| `ReadCompactSize`, `serialize.h:245–274` | `Serialization/CompactSize.lean:200–225,250–255,260–287` | Truncation precedes canonicality, and canonicality precedes `tooLarge`, in both list and slice readers. |
| Canonicality branches without size cap, `serialize.h:249–270` | `Serialization/CompactSize.lean:87–91,111–119,138–142,152–158` | Generic list and packed decoders explicitly omit `MAX_SIZE`. |
| Vector and `prevector` writers, `serialize.h:569–589,637–657` | `Serialization/CountedList.lean:123–124,178–179,202–203` | CompactSize count followed by ordered elements, including empty byte vectors. |
| General vector and `prevector` readers, `serialize.h:608–630,676–698` | `Serialization/CountedList.lean:247–268,306–316,334–353` | Bounded count first, then ordered elements in tail-recursive loop and first element error. |
| Byte vector and `prevector` readers, `serialize.h:592–606,660–674` | `Serialization/CountedList.lean:285–286,322–331,357–370` | `(bs.take n).length = n` and `n ≤ s.size` match `n`-byte availability for empty, exact and short payloads. |
| Pair serialization, `serialize.h:705–717` | `Serialization/Codec.lean:83–95`, `Serialization/PackedCodec.lean:86–92`, `Serialization/Reader.lean:55–63,80–88` | First component before second, with first failure returned. |
| `CDataStream::read` and `write`, `streams.h:342–361,381–385` | `Serialization/Bytes.lean:52–55,67–81`, `Serialization/Reader.lean:46–49,73–77` | `(bs.take n).length = n` and `n ≤ s.size` accept zero-length reads, exact exhaustion and prefixes, and reject short inputs. |
| Fixed-blob serialization, `uint256.h:97–107` | `Serialization/Bytes.lean:62–64,87–89` | Exact `n` bytes in unchanged wire order (`n = 32` for `Hash256`). |
| Blob construction, zero and display order, `uint256.h:25–28,43–46`, `uint256.cpp:13–27` | `Base/Bytes.lean:40–77` | Exact-length construction, 32-byte zero constant and reversed display bytes. |
| Stream suffix view progression, `streams.h:233–248,342–360` | `Base/ByteSlice.lean:41–56` | Slice extraction, clamped `take` and `drop`, and single-byte `uncons`. |

## Not checked

- Signed integer overloads, floating-point helpers, `ReadVarInt`, `WriteVarInt`, `LimitedString`, `map`, `set`, `unique_ptr` and `shared_ptr` in `src/serialize.h`, which have no counterparts here.
- `CAutoFile` and `CBufferedFile` in `src/streams.h`, which also have no counterparts here.
- C++ allocation failures, partial mutation of destination objects on exception, and stream reuse after a thrown exception.
- These definitions use no height, activation or network parameter.
- `Proofs/` and `Exports/`, which the brief excluded.
- No build, test or differential comparison ran.

## After the read

This section is an addendum, not part of the read.

- This read replaces the 2026-11-11 read at DogeLib `865754b` after [#173](https://github.com/dghelm/DogeLib/pull/173) changed the length tests of `Serialization.decodeBytes` and `CountedList.readBytes` to `(bs.take n).length = n`.
- The 2026-11-11 read reported `CDataStream` cursor wrapping above `2^32` bytes.
  The doc comments of `readFixed`, `decodeBitVecLE` and `readBitVecLE`, [docs/soundness/serialization.md](../soundness/serialization.md#codecs) and [COVERAGE.md](../../COVERAGE.md) then stated one bound: the read position plus the read size stays below `2^32`.
  That bound excludes both remainder wrapping above 4 GiB and wrapped out-of-bounds `memcpy` below 4 GiB.
  Finding 1 above notes the `CompactSize` and `CountedList` byte-reader doc comments that do not repeat that bound.
  Finding 2 notes the `sizeof(T) <= 5000000` condition on Core's general `Unserialize_impl`.
