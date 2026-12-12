# Brief of the read of the rule of `No64ByteTransactions`

This text is the prompt that produced [the record](../size64.md).
It is exact, except that placeholders replace the DogeLib and Core clone paths of the maintainer's machine.

````markdown
# Model read: the rule of `No64ByteTransactions` against BIP 54 and Dogecoin Core's serialization

You are an independent reviewer. You did not write this code. Read the Lean definitions line by line against the sources below, and report every place where they disagree. Don't trust doc comments, COVERAGE.md or SOURCES.md. Read the code on both sides. Do not edit any file, and do not build or run anything.

- DogeLib (read-only): <DogeLib clone> (at revision c580dc8)
- Core at the pin e0a1c157791544e818c901bd9341896965afbf9d (read-only): <Dogecoin Core clone>. Its working tree can be at another commit. Read each file with `git show e0a1c157791544e818c901bd9341896965afbf9d:<path>`.
- BIP 54: `bip-0054.md` in `bitcoin/bips` at commit 8d36efb3e056bce8ad90fa2e792645ac764e979e. Its rule for this read is one sentence of its specification: "Transactions whose witness-stripped serialized size is exactly 64 bytes are invalid." If you cannot fetch the file, use that sentence.

## Scope

**Lean**, definitions outside `Proofs/`: DogeLib/Proposals/No64ByteTransactions.lean (`size64`, `RevisionError`, `blockTxTest`, `blockRevision`, `connectEmbedding`, `validateEmbedding`). In DogeLib/Proposals/Framework/Block.lean: `BlockTxTest`, `BlockTxTest.accept`, `blockTxTestsFrom`, `BlockOutcome.andThen`, the field `blockTxTest` of `BlockRevision`, `blockTxTests`, and `validateBlockWithActive`. They use `Codec.encode` of a `Transaction`: DogeLib/Transaction/Serialization.lean (`instCodecTransaction` and the instances that it uses), DogeLib/Transaction/Types.lean, DogeLib/Serialization/Codec.lean, DogeLib/Serialization/CountedList.lean (`CountedList.encode`, `encodeElems`), DogeLib/Serialization/CompactSize.lean (`encode`) and DogeLib/Serialization/Bytes.lean. They also use `Block.transactions` of DogeLib/Block/Block.lean.

Also read these two definitions of the proof library, because theorem statements use them as the byte count: DogeLib/Transaction/Proofs/EncodeLength.lean (`compactSizeLength`, `Script.encodedLength`, `TxIn.encodedLength`, `TxOut.encodedLength`).

**Core**: src/primitives/transaction.h (`COutPoint`, `CTxIn` and `CTxOut` serialization, lines 34 to 38, 111 to 116 and 151 to 155; `SerializeTransaction`, lines 245 to 272; `CTransaction::IsCoinBase`); src/serialize.h (`GetSizeOfCompactSize` and `WriteCompactSize`, lines 209 to 241; the serialization of a vector and of a `prevector`); src/script/script.h (`CScriptBase`); src/validation.cpp (`CheckTransaction`, lines 527 to 574; `CheckBlock`, lines 2939 to 3000; `ContextualCheckBlock`, lines 3121 to 3180).

Core at the pin has no code of the rule. So the read has three questions:

1. Is `size64 tx` true exactly when the number of bytes that Core's `SerializeTransaction` writes for the same fields, with `SERIALIZE_TRANSACTION_NO_WITNESS`, is 64? Compare `Codec.encode` of a `Transaction` with Core's base serialization field by field: the order, the width and byte order of each integer, the CompactSize form of each count and of each script length, and the absence of the witness marker and of witness data.
2. Does the revision apply the sentence of BIP 54 to every transaction of a block, the coinbase included, when `active` is true, and to no transaction when `active` is false? Check `blockTxTest`, `blockTxTestsFrom`, `blockTxTests` and the place of the tests in `validateBlockWithActive`: the order of the transactions, the index that a rejection gets, the first failure, and that no case skips the tests after the four checks pass (such as a block with the genesis hash). Check that a rejection of the test stays a rejection through `validateEmbedding`, and is never an unsupported result or an acceptance.
3. Is the byte count of design record 0017, section 3.2 (docs/design/0017-no-64-byte-transactions.md), right for Core's serialization? Check: 10 bytes outside the inputs and the outputs; 41 bytes and the `scriptSig` for an input; 9 bytes and the `scriptPubKey` for an output; that a transaction that passes `CheckTransaction` has 64 bytes exactly when it has one input, one output and scripts whose lengths have the sum 4; that a coinbase that passes `CheckTransaction` and has 64 bytes has a `scriptSig` of 2, 3 or 4 bytes; that from `BIP34Height` (1,034,383) a 64-byte coinbase needs a height below 2^23, with `CScript() << nHeight` as its whole `scriptSig` and an empty `scriptPubKey`. Compare `compactSizeLength` with `GetSizeOfCompactSize`.

The module documentation states the declared choices. A documented choice is not a finding, but check that it is stated. Documented choices: the test reads the base serialization; the revision has an activation height through `Activation` and no signalling; the tests run after the whole body check and not inside the finality loop, so a block that fails two tests can report another reason than the reference implementation of BIP 54; the rejection has no reject reason, DoS score or reject code of Core; the generic codec accepts counts above `MAX_SIZE` on decode, which this rule does not read.

Pay special attention to any `Transaction` value on which `size64` and the 64-byte test of Core's base serialization would differ, and to any block on which the active revision would accept although a transaction of the block has 64 bytes. Where you find one, give a concrete input. For any you are unsure of, say so, and give the input that would settle it.

## Output

Your final message is the record. Write it as Markdown in this shape:

```
# Model read: the rule of `No64ByteTransactions`

- Reader: <model name and version>, an independent model reviewer, not a human
- Date: 2026-12-11
- DogeLib: c580dc8. Core: e0a1c157791544e818c901bd9341896965afbf9d. BIP 54: 8d36efb (or "the quoted sentence only")
- Scope: <files>

## Result
<two or three sentences: discrepancies found, yes or no; overall confidence>

## Findings
<one entry per discrepancy or suspected discrepancy: Lean file:line, source file:line, what differs, a concrete input if known, severity (consensus-divergent / domain-boundary / documentation-only), confidence>

## Checked and agreeing
| Source construct (file:lines) | Lean definition (file:line) | Notes |
<one row per function or step you actually compared>

## Not checked
<anything in scope you did not compare, and why>
```
````
