# Model reads

A *model read* is a comparison of the Lean definitions of one area with the source code of Dogecoin Core, by an AI model.
The model reads the source on both sides, line by line, and reports each place where the two disagree.
It executes nothing: no build, no test and no comparison with compiled Core.

A model read is not a review by a person, and it is not a proof.
A model can miss a difference, and it can report a difference that does not exist.
The [Script record](script.md#after-the-read) shows one finding whose stated mechanism a later check corrected.
[SOUNDNESS.md](../../SOUNDNESS.md#a1-a-wrong-definition) describes the gap that a read helps to narrow (A1).

## Records

Each record gives the reader, the date, the DogeLib and Core revisions, the scope, the findings, and what the read compared and did not compare.
Line numbers in a record refer to those revisions.

Each read covers its scope at the revision that it names.
After the reads, [#173](https://github.com/dghelm/DogeLib/pull/173) and [#183](https://github.com/dghelm/DogeLib/pull/183) changed definitions in the scope of `sighash.md`, `readers.md`, `blockcheck.md` and `connect.md`.
Each of the four records marks those definitions as stale at its top.

All reads except the coin set and `ConnectBlock` read (`connect.md`, GPT-5) are by GPT-6 through Codex, at Core `e0a1c157791544e818c901bd9341896965afbf9d`.
The first seven are of 2026-11-11, at DogeLib `865754b`.
The block subsidy read is of 2026-11-13, at DogeLib `4cd73bc`, and it also reads Boost 1.70.0.
The block check read is of 2026-11-13, at DogeLib `6ca6373`.
The version-bits and `ContextualCheckBlock` read is of 2026-11-13, at DogeLib `cc15d98`.
The coin set and `ConnectBlock` read is of 2026-11-17, at DogeLib `8748567`, and its record names its reader as GPT-5 through Codex.
The sequence locks read is of 2026-11-20, at DogeLib `58a30eb`. It reads a definition of the proposed revision `RelativeLockTime` against Core's code of a rule that never runs on mainnet:

| Area | Record | Brief | Findings |
| --- | --- | --- | --- |
| Script evaluation and verification | [script.md](script.md) | [briefs/script.md](briefs/script.md) | 3 domain boundaries |
| AuxPoW and header proof of work | [auxpow.md](auxpow.md) | [briefs/auxpow.md](briefs/auxpow.md) | 1 domain boundary |
| Difficulty retarget, next work and chain work | [retarget.md](retarget.md) | [briefs/retarget.md](briefs/retarget.md) | None |
| Transactions, serialization and legacy signature hashing | [sighash.md](sighash.md) | [briefs/sighash.md](briefs/sighash.md) | 1 domain boundary |
| Bounded readers and base serialization | [readers.md](readers.md) | [briefs/readers.md](briefs/readers.md) | 1 domain boundary |
| Contextual header validation and header sequences | [headerseq.md](headerseq.md) | [briefs/headerseq.md](briefs/headerseq.md) | None |
| Cryptography: secp256k1 verification and hashes | [crypto.md](crypto.md) | [briefs/crypto.md](briefs/crypto.md) | 4 domain boundaries |
| Block subsidy, with Boost's `mt19937` and `uniform_int` | [subsidy.md](subsidy.md) | [briefs/subsidy.md](briefs/subsidy.md) | None |
| Block codec, `CheckTransaction`, legacy sigop count and `CheckBlock` | [blockcheck.md](blockcheck.md) | [briefs/blockcheck.md](briefs/blockcheck.md) | 1 documentation-only |
| Version bits and `ContextualCheckBlock` | [contextualbody.md](contextualbody.md) | [briefs/contextualbody.md](briefs/contextualbody.md) | 3 domain boundaries, 1 documentation-only |
| Coin set, `CheckTxInputs`, sigop cost, `ConnectBlock` and block validation | [connect.md](connect.md) | [briefs/connect.md](briefs/connect.md) | 3 domain boundaries, 1 incorrect finding |
| Sequence locks of BIP 68, for the proposed revision `RelativeLockTime` | [sequencelocks.md](sequencelocks.md) | [briefs/sequencelocks.md](briefs/sequencelocks.md) | 1 documentation-only |

No read found a consensus-divergent discrepancy.
Each finding but four is a *domain boundary*: an input outside the domain on which a definition corresponds to Core.
The block check read has one finding about documentation alone: a sentence on Core's `fChecked` member that claimed too much.
The version-bits read has one such finding too, and so has the sequence locks read: its record corrects which sum of Core can overflow.
The coin set read has one finding that is not correct, about the hash `BIP34Hash`, and its record says why.
The AuxPoW and transaction records report the same boundary, Core's default-constructed transaction.
The section *After the read* of a record says where the repository states each boundary, and how that statement was checked.
That section is an addendum, not part of the read.

## Run a read again

Each file in [briefs/](briefs/) is the prompt that produced one record.
The only change is that placeholders, such as `<DogeLib clone>` and `<Dogecoin Core clone>`, replace the local paths.
The subsidy brief and the block check brief also have a placeholder for their DogeLib revision.

1. Check out DogeLib and Dogecoin Core at the revisions to compare.
2. Put the two paths and the DogeLib revision in the brief.
3. Give the brief to a model that did not write the definitions, with read-only access to both clones.
4. Record its last message as the record.

## When a record becomes stale

A record describes the Lean files of its scope at its DogeLib revision.
Any later change to a definition in that scope invalidates the record for that definition.
A pull request that changes a covered definition must say so in its description.
The pull request must then include a new read, or mark the record as stale at its top.

An editorial change to a comment does not make a record stale.
A comment change that alters a stated domain, a failure behaviour or a claim of correspondence with Core is not editorial.
Each brief tells the reader that a documented restriction is not a finding, so such a change can alter the conclusion of a read.
It needs a new read, or an addendum under *After the read* in the record.
The addendum names the change and the check behind it.
