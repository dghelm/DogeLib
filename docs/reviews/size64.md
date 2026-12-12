# Model read: the rule of `No64ByteTransactions`

- Reader: GPT-6 (Codex), an independent model reviewer, not a human
- Date: 2026-12-11
- DogeLib: c580dc8. Core: e0a1c157791544e818c901bd9341896965afbf9d. BIP 54: the quoted sentence only
- Scope:
  - `DogeLib/Proposals/No64ByteTransactions.lean`
  - The named definitions in `DogeLib/Proposals/Framework/Block.lean`
  - `DogeLib/Transaction/{Serialization,Types}.lean`
  - `DogeLib/Serialization/{Codec,CountedList,CompactSize,Bytes}.lean`
  - `Block.transactions` in `DogeLib/Block/Block.lean`
  - The four length definitions in `DogeLib/Transaction/Proofs/EncodeLength.lean`
  - Design record 0017, section 3.2
  - The specified pinned Core serialization and validation code
  - Supporting definitions in Lean’s `Base/Bytes.lean`, `Transaction/Witness.lean`, `Block/Check.lean`, `Block/ContextualBody.lean` and `Framework/Activation.lean`, and pinned Core’s `uint256.h` and `chainparams.cpp`

## Result

I found no discrepancy in the requested serialization comparison, revision application or 64-byte characterization. I found no transaction with corresponding Core fields that receives a different 64-byte decision, and no path through `validateBlockWithActive` that accepts an active-revision block containing a 64-byte transaction. Confidence is high from source inspection, without execution or a machine-checked cross-language equivalence proof.

## Findings

None. The documented choices listed in the request are accounted for below.

The serialization comparison identifies Lean’s unsigned version and amount with Core’s corresponding signed **bit patterns**. It does not reinterpret a negative amount as a positive numeric amount.

## Checked and agreeing

Core references below are to files read with `git show` at the specified pin. Lean references are relative to the DogeLib root.

| Source construct (file:lines) | Lean definition (file:line) | Notes |
| --- | --- | --- |
| `src/serialize.h:66–84,170–178`: fixed-width integer serialization | `DogeLib/Serialization/Codec.lean:125,140,146,150,154,158` | One, two, four and eight bytes, low byte first. Core’s signed version and amount serialize through unsigned writers, preserving their bits. |
| `src/primitives/transaction.h:296–299`: transaction field types | `DogeLib/Transaction/Types.lean:81,92` | Lean retains all 32 version bits, 64 amount bits and 32 lock-time bits. |
| Sequential `READWRITE` and stream writes in `src/primitives/transaction.h:34–38,111–116,151–155,249–271` | `DogeLib/Serialization/Codec.lean:93,106` | Product encoding concatenates fields in order. `Codec.ofEquiv` encodes the forward conversion without normalization. |
| `src/uint256.h:18–23,97–101`: raw blob serialization | `DogeLib/Serialization/Bytes.lean:62`; `DogeLib/Base/Bytes.lean:40,60` | Exactly 32 hash bytes, unchanged and without a prefix. No display-order reversal enters the encoder. |
| `src/primitives/transaction.h:34–38`: `COutPoint` | `DogeLib/Transaction/Serialization.lean:65,95` | Hash first, then the four-byte little-endian output index. |
| `src/script/script.h:373`: `CScriptBase`; `src/serialize.h:569–589`: `prevector` serialization | `DogeLib/Transaction/Types.lean:65`; `DogeLib/Transaction/Serialization.lean:99` | A script is its CompactSize byte count followed by its raw bytes. Script opcodes are not parsed or rewritten. |
| `src/primitives/transaction.h:111–116`: `CTxIn` | `DogeLib/Transaction/Serialization.lean:71,103` | Outpoint, counted `scriptSig`, then four-byte little-endian sequence. The input codec writes no witness stack. |
| `src/primitives/transaction.h:151–155`: `CTxOut` | `DogeLib/Transaction/Serialization.lean:77,107` | Eight amount bytes followed by counted `scriptPubKey`. |
| `src/serialize.h:637–657`: vector serialization | `DogeLib/Serialization/CountedList.lean:95,123,145` | CompactSize element count, then every encoded element in list order. |
| `src/serialize.h:220–241`: `WriteCompactSize` | `DogeLib/Serialization/CompactSize.lean:78,98` | Matching thresholds and markers: below 253, below `2^16`, below `2^32`, otherwise nine bytes. Payloads are little-endian. |
| `src/serialize.h:220`: unsigned 64-bit count argument | `DogeLib/Serialization/CountedList.lean:84,123` | The subtype requires length below `2^64`. Consequently `UInt64.ofNat` does not truncate any permitted list length. This applies to scripts too. |
| `src/primitives/transaction.h:245–272`: `SerializeTransaction` with `SERIALIZE_TRANSACTION_NO_WITNESS` | `DogeLib/Transaction/Serialization.lean:83,115` | Version, inputs, outputs, lock time. Core leaves `flags` zero, so neither the witness marker/flags nor witness data is written. |
| Same serializer, including an empty input vector | `DogeLib/Proposals/No64ByteTransactions.lean:73` | `size64` compares the actual base-encoding length with 64. It imposes no validity prerequisite and does not confuse an empty input count with a witness marker. |
| BIP 54’s quoted size sentence | `DogeLib/Proposals/No64ByteTransactions.lean:107` | With `active = true`, exactly the transactions with `size64 = true` receive `.rejected (.inr (.size64 index))`. All others pass this test. |
| Activation boundary requested for this revision | `DogeLib/Proposals/No64ByteTransactions.lean:107` | With `active = false`, every transaction passes this test. No baseline rejection rule is disabled. |
| No corresponding size rule in pinned Core’s `CheckTransaction`, `CheckBlock` or `ContextualCheckBlock` | `DogeLib/Proposals/No64ByteTransactions.lean:76` | `RevisionError` adds the indexed size rejection. It carries no invented Core reason, score or code. |
| Revision’s declared single-rule contract | `DogeLib/Proposals/No64ByteTransactions.lean:115`; `DogeLib/Proposals/Framework/Block.lean:208` | `blockRevision` changes `blockTxTest`. Its spend check is baseline, and the remaining fields retain their baseline defaults. |
| Every transaction of `block.vtx`, including the first: `src/validation.cpp:2975–2986,3138–3143` | `DogeLib/Block/Block.lean:65` | `Block.transactions` maps each witness transaction to its base transaction, preserving order and omitting no element. |
| Framework’s declared E5 interface | `DogeLib/Proposals/Framework/Block.lean:174,177,228` | The test receives an index and transaction. Its default accepts every transaction. There is no coinbase exclusion. |
| Ordered application of the quoted rule | `DogeLib/Proposals/Framework/Block.lean:183,495` | Traversal starts at index 0, increments once per transaction and stops at the first failure. The coinbase is tested at index 0. |
| Preservation of a failed test | `DogeLib/Proposals/Framework/Block.lean:192` | `andThen` preserves `.rejected` and `.unsupported`; only `.ok ()` calls the continuation. This revision’s test itself produces no unsupported result. |
| Core’s body finality loop and subsequent checks: `src/validation.cpp:3138–3180` | `DogeLib/Proposals/Framework/Block.lean:458,506` | The four preliminary checks run first. After they pass, E5 runs before connection. The size tests are outside the finality loop, as documented. |
| Requested genesis-path examination | `DogeLib/Proposals/Framework/Block.lean:458,506`; connection shortcut at `:388` | Genesis skips specified header checks, but does not skip the body check or E5. The connection shortcut is reached only after E5 accepts. Neither validation flag bypasses E5. |
| Framework rejection mapping | `DogeLib/Proposals/Framework/Block.lean:145,411,485`; `DogeLib/Proposals/No64ByteTransactions.lean:94,98` | The size rejection remains `.rejected`. `Sum.map .connect id` retains its right-hand `RevisionError`. No reject-reason classification is applied to that rejection. |
| `src/serialize.h:209–215`: `GetSizeOfCompactSize` | `DogeLib/Transaction/Proofs/EncodeLength.lean:36` | Matching lengths 1, 3, 5 and 9 throughout Core’s `uint64_t` domain. Lean’s additional `Nat` arguments above that domain have no corresponding Core argument and cannot occur as a `CountedList` length. |
| Script serialization: `src/serialize.h:569–575` | `DogeLib/Transaction/Proofs/EncodeLength.lean:83` | CompactSize prefix length plus script length. |
| Input serialization: `src/primitives/transaction.h:34–38,111–116` | `DogeLib/Transaction/Proofs/EncodeLength.lean:86` | Forty fixed bytes plus the prefixed script. This becomes 41 plus script length when that length is below 253. |
| Output serialization: `src/primitives/transaction.h:151–155` | `DogeLib/Transaction/Proofs/EncodeLength.lean:89` | Eight fixed bytes plus the prefixed script. This becomes 9 plus script length when that length is below 253. |
| Full base serializer and CompactSize writer | `docs/design/0017-no-64-byte-transactions.md:123–143` | Ten bytes outside inputs and outputs when both counts have one-byte prefixes. The table states those count qualifications. |
| Nonempty vectors required by `src/validation.cpp:530–533` | `docs/design/0017-no-64-byte-transactions.md:133–146` | Two inputs and one output require at least 101 bytes. One input and two outputs require at least 69. Therefore 64 bytes requires one of each, with script lengths summing to 4, and those conditions suffice for the size. |
| `CTransaction::IsCoinBase`, `src/primitives/transaction.h:354–357`; coinbase script bound, `src/validation.cpp:561–564` | `docs/design/0017-no-64-byte-transactions.md:155–157` | For a coinbase passing `CheckTransaction`, the size characterization leaves script-length pairs `(2,2)`, `(3,1)` or `(4,0)`. |
| Mainnet activation, `src/chainparams.cpp:84`; height prefix, `src/validation.cpp:3145–3152`; number encoding, `src/script/script.h:319–350,379–393,421,437–462` | `docs/design/0017-no-64-byte-transactions.md:159–166` | From height 1,034,383 through `2^23−1`, the height push occupies four bytes. A 64-byte coinbase must use that exact complete `scriptSig` and an empty output script. At `2^23`, the added sign byte makes the push five bytes, requiring at least 65 transaction bytes. |

The general byte count obtained independently from both encoders is:

```text
8 + C(number of inputs) + C(number of outputs)
  + Σinputs  (40 + C(scriptSig length)    + scriptSig length)
  + Σoutputs ( 8 + C(scriptPubKey length) + scriptPubKey length)
```

Here `C` is the canonical CompactSize length. Thus the record’s 10, 41 and 9 counts are correct under its short-prefix qualifications, which necessarily hold for a valid 64-byte transaction.

Two boundary cases also agree by inspection:

- No inputs and six zero-valued outputs with empty scripts produce 64 base bytes. Both serializers count them identically, while Core’s `CheckTransaction` rejects the empty input vector.
- At height `8,388,607`, the required height script is `03 ff ff 7f`, occupying four bytes. At height `8,388,608`, it is `04 00 00 80 00`, occupying five bytes. This accounts for the stated coinbase boundary.

The declared choices are documented:

- Base serialization, activation through `Activation`, and placement after the whole body check: `No64ByteTransactions.lean:28–35,54–57`.
- No signalling: `Framework/Activation.lean:29`, consistent with its height-only definition at lines 39–47.
- No Core rejection metadata: `No64ByteTransactions.lean:48`.
- Generic decoding above `MAX_SIZE`: `Transaction/Serialization.lean:110–116` and `Serialization/CountedList.lean:126–137`. The size rule reads only encoding.
- E5 belongs to validation. Calling `connectBlockWith` alone does not enforce it, as `Framework/Block.lean:56–59` explicitly states.

## Not checked

- BIP 54’s full pinned file could not be retrieved. The comparison uses the quoted sentence, as authorized.
- The separate Bitcoin reference implementation was not independently inspected. Its claimed interleaving with finality was checked as a documented choice, not established from that implementation.
- No requested Lean definition was omitted. Proof bodies, compiler behavior and comprehensive equivalence of the underlying baseline validators were not audited.
- No files were edited. No builds, tests, serializers or validation programs were executed. All executable verification gates were not run.
## After the read

This section is an addendum, not part of the read.

- The record is the last message of the reader.
- The read has no finding. It covers the definitions at DogeLib `c580dc8`. `DogeLib/Proposals/No64ByteTransactions.lean` has six later definitions: `BlockArgs`, `baselineValidate`, `revisedValidate`, `embedBaseline`, `baselineVerdict` and `RunsSizeTest`. They only name the two sides of the block-level theorems, and the read does not cover them.
- The reader did not fetch BIP 54, so the comparison with BIP 54 is with the one quoted sentence of its specification (SOURCES.md, P5).
- The read confirms section 3.2 of design record 0017 by source inspection. The theorems `Transaction.encode_length_eq_64_iff`, `coinbase_size64` and `coinbase_size64_bip34` state the same content for the Lean codec.
