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
Each read covers its scope at the revision that it names, and line numbers in a record refer to those revisions.
Every read compares against Dogecoin Core `e0a1c157791544e818c901bd9341896965afbf9d`.

Nine reads are by GPT-6 through Codex.
Five of them (`script.md`, `auxpow.md`, `retarget.md`, `headerseq.md` and `crypto.md`) are of 2026-11-11, at DogeLib `865754b`.
The block subsidy read (`subsidy.md`) is of 2026-11-13, at DogeLib `4cd73bc`, and it also reads Boost 1.70.0.
The version-bits and `ContextualCheckBlock` read (`contextualbody.md`) is of 2026-11-13, at DogeLib `cc15d98`.
The sequence locks read (`sequencelocks.md`) is of 2026-11-20, at DogeLib `58a30eb`.
It reads a definition of the proposed revision `RelativeLockTime` against Core's code of a rule that never runs on mainnet.
The read of the rule of `No64ByteTransactions` (`size64.md`) is of 2026-12-11, at DogeLib `c580dc8`.
Core has no code of that rule. The read compares the size test with Core's base serialization, and the rule with one sentence of BIP 54.

One read is by GPT-6.1-Sol through Codex: the read of the rule of `AuxPowCoinbaseBranchBound` (`auxpowbranch.md`), of 2026-12-13, at DogeLib `af57c06`.
Core has no code of that rule either. The read compares the test with the branch that Core stores.
It compares the place of the test with design record 0018 and with Core's order of header checks.
The reader line of that record names the model that the session ran, where the model's own line said GPT-6.

Four reads (`sighash.md`, `readers.md`, `blockcheck.md` and `connect.md`) are by Gemini 4 through Antigravity, of 2026-12-09, at DogeLib `91f3b63`.
They replace earlier Codex reads after [#173](https://github.com/dghelm/DogeLib/pull/173) and [#183](https://github.com/dghelm/DogeLib/pull/183) changed definitions in those scopes:

| Area | Record | Brief | Findings |
| --- | --- | --- | --- |
| Script evaluation and verification | [script.md](script.md) | [briefs/script.md](briefs/script.md) | 3 domain boundaries |
| AuxPoW and header proof of work | [auxpow.md](auxpow.md) | [briefs/auxpow.md](briefs/auxpow.md) | 1 domain boundary |
| Difficulty retarget, next work and chain work | [retarget.md](retarget.md) | [briefs/retarget.md](briefs/retarget.md) | None |
| Transactions, serialization and legacy signature hashing | [sighash.md](sighash.md) | [briefs/sighash.md](briefs/sighash.md) | None |
| Bounded readers and base serialization | [readers.md](readers.md) | [briefs/readers.md](briefs/readers.md) | 2 domain boundaries |
| Contextual header validation and header sequences | [headerseq.md](headerseq.md) | [briefs/headerseq.md](briefs/headerseq.md) | None |
| Cryptography: secp256k1 verification and hashes | [crypto.md](crypto.md) | [briefs/crypto.md](briefs/crypto.md) | 4 domain boundaries |
| Block subsidy, with Boost's `mt19937` and `uniform_int` | [subsidy.md](subsidy.md) | [briefs/subsidy.md](briefs/subsidy.md) | None |
| Block codec, `CheckTransaction`, legacy sigop count and `CheckBlock` | [blockcheck.md](blockcheck.md) | [briefs/blockcheck.md](briefs/blockcheck.md) | None |
| Version bits and `ContextualCheckBlock` | [contextualbody.md](contextualbody.md) | [briefs/contextualbody.md](briefs/contextualbody.md) | 3 domain boundaries, 1 documentation-only |
| Coin set, `CheckTxInputs`, sigop cost, `ConnectBlock` and block validation | [connect.md](connect.md) | [briefs/connect.md](briefs/connect.md) | 3 domain boundaries |
| Sequence locks of BIP 68, for the proposed revision `RelativeLockTime` | [sequencelocks.md](sequencelocks.md) | [briefs/sequencelocks.md](briefs/sequencelocks.md) | 1 documentation-only |
| The size test and the rule of the proposed revision `No64ByteTransactions` | [size64.md](size64.md) | [briefs/size64.md](briefs/size64.md) | None |
| The rule of the proposed revision `AuxPowCoinbaseBranchBound`, on the block path and on the header index | [auxpowbranch.md](auxpowbranch.md) | [briefs/auxpowbranch.md](briefs/auxpowbranch.md) | None |

No read covers the chain composition of `DogeLib/Block/ValidateChain.lean`: `chainContext`, `validateChainStep` and `validateChain`.
The scope of the connect read ends at `validateBlock`, which checks one block in a context that the caller supplies.
Its DogeLib revision `91f3b63` does not contain that file.

No read found a consensus-divergent discrepancy.
Each finding but two is a *domain boundary*: an input outside the domain on which a definition or an adapter corresponds to Core.
The version-bits read and the sequence locks read each have one finding about documentation alone.
The section *After the read* of a record says where the repository states each boundary, and how that statement was checked.
That section is an addendum, not part of the read.

## Run a read again

Each file in [briefs/](briefs/) stores the prompt of that area's initial read as a template for later reruns.
Placeholders such as `<DogeLib clone>` and `<Dogecoin Core clone>` replace local paths, except in [briefs/contextualbody.md](briefs/contextualbody.md).
The subsidy, block check and connect briefs also use `<DogeLib revision>` for the revision.
The four 2026-12-09 reads reused [briefs/sighash.md](briefs/sighash.md), [briefs/readers.md](briefs/readers.md), [briefs/blockcheck.md](briefs/blockcheck.md) and [briefs/connect.md](briefs/connect.md) as templates with the local paths supplied.
They ran at a DogeLib `91f3b63` checkout, replacing `865754b` or `<DogeLib revision>` with `91f3b63` and replacing `2026-11-11`, `2026-11-13` and `2026-11-17` with `2026-12-09`.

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
