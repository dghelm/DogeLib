# The intent register

**Status:** Proposed for maintainer review. Deferred by the maintainer on 2026-12-12.
Section 10 lists the open decisions.

**Date:** 2026-12-03
**Companions:** [Contribution policy](../../CONTRIBUTING.md), [sources](../../SOURCES.md), [coverage](../../COVERAGE.md), [soundness](../../SOUNDNESS.md), [design record 0004](0004-header-proof-of-work.md), [design record 0007](0007-proposed-revisions.md), [design record 0010](0010-block-validity.md), [design record 0011](0011-mainnet-ranges.md) and [design record 0012](0012-relative-lock-time.md).

## 1. Purpose and boundary

DogeLib specifies the behaviour of Dogecoin Core at the pin in [SOURCES.md](../../SOURCES.md).
[CONTRIBUTING.md](../../CONTRIBUTING.md#sources-of-truth) says that a published specification can explain a rule, but that it does not override historical compatibility.
So Core's behaviour is the rule, also where a document or an earlier program states another rule.
The repository does not say where that occurs.
It also does not say which rules have no stated intent at all.

This record proposes a register that answers those two questions, one rule at a time.
It has two parts:

- The method: what an entry holds, how a lane classifies a rule against a source, and where the register lives (section 3).
- The first entries: AuxPoW, the random block reward of the early chain, and DigiShield (sections 4 to 6).

The record does not change the authority rule.
Core at the pin stays the source of truth for existing consensus.
The register explains a rule, and it does not override one.
An entry of the class *differs* is not a proposed revision.
It is evidence that a proposal would need, and design record 0007 says how to state the proposal.

The record adds no Lean code and no fixture.
Each theorem and each measurement that it names is proposed work, not a result.

The record excludes these subjects:

- The serialization of the transactions in an AuxPoW payload. A block keeps the AuxPoW payload of its seed, as [design record 0013](0013-rejection-paths.md), section 4, requires.
- Node policy, the mempool and peer messages.
- Any security claim about a rule, and any statement about what a difference permits.
- The merits of any change to Dogecoin.
- A decision on which source states the true intent, where two sources disagree.

## 2. Sources

### 2.1 Reference software revision

Every Core citation below refers to commit `e0a1c157791544e818c901bd9341896965afbf9d`, the compatibility pin in [SOURCES.md](../../SOURCES.md).
The line ranges identify the inspected source:

| Reference | Pinned source and inspected lines | Subject |
| --- | --- | --- |
| C1 | [pureheader.h, lines 22–26 and 110–155](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/primitives/pureheader.h#L22-L155) | `VERSION_AUXPOW`, `VERSION_CHAIN_START`, `GetChainId`, `IsAuxpow` and `IsLegacy`. |
| C2 | [dogecoin.cpp, lines 89–125](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp#L89-L125) | `CheckAuxPowProofOfWork`. |
| C3 | [auxpow.cpp, lines 80–206](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/auxpow.cpp#L80-L206) | `CAuxPow::check`, `getExpectedIndex` and `CheckMerkleBranch`. |
| C4 | [validation.cpp, lines 3066–3090](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L3066-L3090) | The two version checks at the start of `ContextualCheckBlockHeader`. |
| C5 | [chainparams.cpp, lines 79–136](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparams.cpp#L79-L136), [lines 276–300](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparams.cpp#L276-L300) | The mainnet records at heights 0, 145,000 and 371,337, and the testnet AuxPoW fields. |
| C6 | [dogecoin.cpp, lines 16–21 and 127–149](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp#L16-L149) | `generateMTRandom` and `GetDogecoinBlockSubsidy`. |
| C7 | [dogecoin.cpp, lines 23–87](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp#L23-L87) | `AllowDigishieldMinDifficultyForBlock` and `CalculateDogecoinNextWorkRequired`. |
| C8 | [pow.cpp, lines 32–88](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/pow.cpp#L32-L88) | `GetNextWorkRequired`. |
| C9 | [dogecoin_tests.cpp, lines 196–210](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/test/dogecoin_tests.cpp#L196-L210) | The test `get_next_work_digishield_rounding`. |
| C10 | [pureheader.cpp, lines 25–30](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/primitives/pureheader.cpp#L25-L30) | `GetPoWHash`, the scrypt digest of the header. |
| C11 | [auxpow.h, lines 36–38 and 80–84](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/auxpow.h#L36-L84) | The field `hashBlock` of `CMerkleTx` and its place in the serialization. |
| C12 | [validation.cpp, lines 1996–2001](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L1996-L2001) | The coinbase limit of `ConnectBlock`: the fees plus the subsidy. |

The registry records these files as D10, D6, D55, D33, D14, D104, D17, D7, D40, D54 and D36.
The findings come from source inspection, without a Core comparison run.

### 2.2 Intent sources

The lane read each source on 2026-12-03.
A git source has its commit, and the wiki page has its revision number:

| Reference | Source | Revision | Subject |
| --- | --- | --- | --- |
| I1 | [Merged mining specification](https://en.bitcoin.it/wiki/Merged_mining_specification), Bitcoin wiki | Revision `oldid=58250`, last edited on 2015-08-08 | The AuxPoW block, the Merkle branch, the coinbase data and the slot of a chain. |
| I2 | [`namecoin/namecoin-legacy`](https://github.com/namecoin/namecoin-legacy), `src/auxpow.cpp` and `src/main.cpp` | Head `b043fba28018721b68c90edfc81b9eacb070b47d` (2015-01-22). The first merged-mining commit is `ffb5ff5595cbb7929bc33b7e49ca60778c8d1816` (2011-07-05). Commit `9ed975bc44c9e5c60e1843f33ee174e25eea9449` (2011-08-06) adds the marker. Commit `1c0c73d4fd2155529a86e9a993d7664c77cacc2a` (2014-11-22) is pull request 199 | The first implementation of merged mining. |
| I3 | [`namecoin/namecoin-core`](https://github.com/namecoin/namecoin-core), `src/auxpow.cpp`, `src/validation.cpp` and `src/primitives/pureheader.h` | `master` at `ba124bac741f6d7434339cb62ec563ad89b51518` (2026-11-30). Commit `9b7e14986655f914b2d0903ca1d79367c92c6c7e` (2014-11-13) adds the check | The code that Dogecoin 1.10 adapted. |
| I4 | Dogecoin 1.8.0, `src/auxpow.cpp`, `src/main.cpp` and `src/core.h` | Tag `v1.8.0`, commit `65228644e10328172e9fa3ebe64251983e1153b3` (2014-08-24) | The release that activated AuxPoW on mainnet. |
| I5 | Dogecoin commits "Merge AuxPoW support from Namecore" | `eabf633f13bef26d5775f00b9c5c59d72ad232cf` (2014-11-12) and `bc8cca48968dfa3f60b5eae6a2b92bdd2870eee3` (2017-08-13) | The adoption of I3 in Dogecoin 1.10 and 1.14. |
| I6 | Dogecoin commits on the parent's AuxPoW flag | `35ed1cfce1cf679ed051fa2ab8d00f8878fec576` (2015-07-24), `f6c90d8c93a084f7f226303b086d47db2bd0d960` and `227a0137cb90086f75523daefc042f706f525a57` (both 2016-03-12) | The removal of one check. |
| I7 | Dogecoin commits on activation and versions | `00423e36adb08bea2370106719e936d0701081ad` (2014-08-18), `c453bcc9e5fd98ae4aebd1f2fc85192b5fd7410a` (2015-07-05), `248dbdd1218f7f31e719112573c15126269a5a60` (2015-08-23) and `e9c0ac7afbbba108554927cb270a74b88fba7bbb` (2017-11-19) | The height 371,337, scrypt for the parent, the check before activation and the legacy version 2. |
| I8 | Dogecoin [`README.md`](https://github.com/dogecoin/dogecoin/blob/8bd7340773b86a0c6da23a79fe12d200c2b17c2e/README.md) | Commit `8bd7340773b86a0c6da23a79fe12d200c2b17c2e` (2014-04-24) | The reward schedule, and one paragraph on the change at height 145,000. |
| I9 | Dogecoin commit "Dogecoin 1.6 Release Candidate" | `09fc779c79edc6175715e3807545266fbe7e0857` (2014-03-12), in the tag `1.6` | The fixed rewards and DigiShield from height 145,000. |
| I10 | [Release note "Dogecoin 1.6 - Mandatory Update"](https://github.com/dogecoin/dogecoin/releases/tag/1.6) | Published on 2014-03-13. A release note has no commit | The reasons for the two changes at height 145,000. |
| I11 | The announcement of Dogecoin on bitcointalk.org, topic 361813, first post of 2013-12-08 | [Archive snapshot of 2013-12-08](https://web.archive.org/web/20131208202207/https://bitcointalk.org/index.php?topic=361813.0). The live page has later edits | The first reward schedule. |
| I12 | [`DigiByte-Core/digibyte`](https://github.com/DigiByte-Core/digibyte), `src/main.cpp` | Commit `1428c2434f39b9535536547271cbe3c3bd10ea6e` (2014-02-23), the last of the commits of 18 to 23 February 2014 that changed the retarget. Commit `25060c43fc2adcd4ac4e23f45a37fbd4cdc6a7dc` sets the final limits, and `fb1a6019f168df755ced24064b356686541cbef3` sets the height 67,200 | The retarget that Dogecoin adapted. |
| I13 | The page "What is DigiShield & How it Works to Retarget Difficulty" of digibyte.co | [Archive snapshot of 2014-06-25](https://web.archive.org/web/20140625090443/http://digibyte.co/digishield), the earliest one. The page has no date | The stated purpose of DigiShield. |
| I14 | [Discussion 3404 of `dogecoin/dogecoin`](https://github.com/dogecoin/dogecoin/discussions/3404), "1.8.x post-mortem: undocumented hard-fork caused by Dogecoin Core 1.10.0", by `patricklodder` | First post of 2024-02-03. The GitHub API returned its text on 2026-12-03 with no edit time. Its SHA-256 is `c8754dff387c84956659636120df5552222abda5ec93a764a5550bedf3ec6dd2` | The history of the marker rule between Dogecoin 1.8 and 1.10. |

Not every Dogecoin commit above is an ancestor of the pin, so each historical claim names its tag or branch:

| Commit | Ancestor of the pin | Release tags that contain it, of `1.6`, `v1.7.0`, `v1.8.0`, `v1.8.3`, `v1.10.0`, `v1.10.1-alpha-1` and `v1.14.0` |
| --- | --- | --- |
| `09fc779c` (I9) | No | `1.6`. It is on the branch `1.6-archive`. |
| `8bd73407` (I8) | No | `v1.7.0`, `v1.8.0` and `v1.8.3`. It is on the branches `1.7-archive` and `1.8-archive`. |
| `00423e36` (I7) | No | `v1.8.0` and `v1.8.3`. It is on the branch `1.8-archive`. |
| `65228644` (I4) | No | `v1.8.0`, whose commit it is, and `v1.8.3`. |
| `eabf633f` (I5), `35ed1cfc` (I6), `c453bcc9` and `248dbdd1` (I7) | Yes | `v1.10.0`, `v1.10.1-alpha-1` and `v1.14.0`. |
| `f6c90d8c` and `227a0137` (I6) | No | `v1.10.1-alpha-1` alone. |
| `bc8cca48` (I5) and `e9c0ac7a` (I7) | Yes | `v1.14.0`. |

`git merge-base --is-ancestor` gave each answer of the table.
The commits of I12 are in the old release tags of that repository, and not in its current development branch.
No BIP states a rule of these three areas.

## 3. The method

### 3.1 A rule

A *rule* is one condition that a DogeLib definition tests, with the lines of Core that the definition follows.
An entry names the rule by its DogeLib definition and by Core's file and lines at the pin.
A rule is as small as the comparison needs.
For example, "the chain branch has at most 30 hashes" is one rule, and `CAuxPow::check` is not.

The register covers consensus rules that DogeLib models.
A rule that DogeLib does not model gets no entry, because the entry would have no definition to cite.

### 3.2 An intent source

An *intent source* is a public text that states what a rule is for, or what it requires.
The register accepts these kinds:

1. A BIP, or another numbered proposal, at a commit of its repository.
2. A specification page, such as the merged-mining page of the Bitcoin wiki, with its revision.
3. The code of the project that Dogecoin adapted the rule from, at a named commit.
4. A Dogecoin release note, pull request, commit message or README, at a commit.
5. The code of an earlier Dogecoin release, at its tag.

Code states what a program did, and its comments and commit messages state why.
The register uses both and says which one an entry rests on.
An earlier Dogecoin release is a source because it is the program that ran when the rule activated.

A later account of what a released program did, such as I14, is not an intent source.
It states no purpose or requirement of the rule when the rule activated.
The register uses it as evidence for the history of a rule, beside the code of the release that it describes. It never gives a class.

A rule with no source of any kind has the source *none*.
The order of the list is not a rank.
The register does not decide which source states the true intent when two sources disagree.

### 3.3 The class of a rule against a source

A class belongs to a pair of a rule and a source, not to a rule.
One rule can conform to one source and differ from another.
The classes are:

- *Conforms*: Core tests what the source states.
- *Source silent*: the source says nothing about the condition, so Core's code defines the rule.
- *Differs*: Core tests another condition than the source states.

Two marks add to an entry. Each one describes a different object:

- *Source ambiguous* describes one statement of one source. The wording allows two readings, and the two readings give different rules. The entry quotes the wording and gives both readings, each with its evidence. It does not choose one. A source that states nothing for some inputs is *silent* for those inputs, not ambiguous.
- *Closed era* describes a rule on a named network. The rule applies only to heights below the present height of that network. Such a rule is part of history, and no proposed revision can change it. The mark does not depend on a source, so a rule with the source *none* can have it.

A rule with the source *none* has no class.

### 3.4 A difference

An entry of the class *differs* first states what it compares:

- *Verdicts*: the two conditions accept different inputs.
- *Outputs*: the two rules return different values, such as a chain ID, a subsidy or a target.
- *State effects*: the two rules leave different state, such as another coin set.

Two rules can return different outputs while both verdicts on a block agree.
For example, a block can claim less than each of two different subsidies.
So an entry on outputs answers two separate questions, and it never infers one answer from the other.

For verdicts, the entry names the verdict that it reports, such as the result of one check or of a whole block.
It also names the context: which rule the source replaces, and that every other rule is Core's.
Let `C` be the set of inputs that Core accepts at that level, and `S` the set that the source's condition accepts in that context.
The direction is one of three, and the three exclude each other:

- *Core narrower*: `C` is a proper subset of `S`. Every input that Core accepts satisfies the source's condition, and the source accepts an input that Core rejects.
- *Core wider*: `S` is a proper subset of `C`.
- *Neither*: the two sets are incomparable. Each one has an input that the other lacks.

An entry gives the argument for the inclusion that its direction claims.
A direction holds for the reported verdict and context alone.
It does not carry over to another level, such as from one check to a whole block.

The entry then answers the history question for what it compares:

- For verdicts: does mainnet have a block that only one of the two conditions accepts?
- For outputs: does mainnet have a height where the two rules return different values on the historical input?
- For state effects: does mainnet have a block after which the two states differ?

Each answer is one of three:

- *Used*: such a block or height exists. The difference is part of history, and Core's rule is fixed.
- *Not used to height h*: none exists to height `h`. Core's rule is still consensus. A proposed revision could replace it with the source's rule, and the compared quantity would not change on a historical block.
- *Not measured*: the entry proposes a measurement.

An answer names its input and its context.
The input is the historical chain below the block, as Core accepts it.
The context says at which heights the source's rule replaces Core's rule, and that every other rule is Core's.
The comparison does not build the chain that other nodes would have built after the first change (design record 0011, section 10.2).

The answer is a fact about blocks.
It is not a statement about what a miner could do.

### 3.5 How to measure use

**Verdicts, Core narrower.**
The recorded Core pass answers this direction without a new run, under two conditions.
The harness ran Core's own checks at the pin on every mainnet block to height 6,465,793, with proof of work.
Core accepted each block ([recorded run](../comparison-evidence.md#the-recorded-core-pass)).
So each of those blocks is in `C`.

Because `C` is a subset of `S`, each block is also in `S`, and no block to that height separates the two.
The first condition is the inclusion itself, which the entry argues.
The second is that the reported verdict is one that the pass ran, in the entry's context.
For *neither*, the pass does not answer the question, because a block in `C` can be outside `S`.

**Verdicts, Core wider or neither.**
The measurement is an *exact independent test*: a script that computes both conditions on each block, without DogeLib code.
Its count of the blocks that separate the two conditions is the answer.
The script and the form of its output are committed before the run.

The tooling of design records 0011 and 0012 gives a second, weaker instrument ([historical impact tooling](../core-harness.md#historical-impact-tooling)).
Its steps follow the self-test of design record 0011, section 10.3:

1. State the source's condition as a named revision in the `Proposals` library, with an activation height.
2. Write a script that lists the *candidate blocks* without DogeLib code, in the pattern of `scripts/impact_candidates.py`. A candidate list contains every block whose verdict can change, and it can contain more.
3. Commit the candidate list before the run.
4. Run `scripts/impact_run.py` with the revision. Every changed block must be a candidate.

The runner makes these checks for each block ([`scripts/impact_run.py`](../../scripts/impact_run.py), `check_response`):

- A block whose verdict changes is on the candidate list, and the change goes from accepted to rejected.
- A block that the revision accepts has the baseline's digest of coin changes. Another digest is an error, not a reported result.
- A block that the revision cannot evaluate is counted apart, as *unsupported*.

The runner does not check that each candidate changes.
It also does not check that the list is complete.
So a count of candidates is an upper bound on the changes only when the list is complete.
Two things establish that: an argument that the scan reads every place where the redefined rule can occur, and a congruence theorem for the revision.
The theorem says that a block outside the list has the baseline verdict, as `validateBlockWith_congr` does for a Script revision.
Without both, an entry reports the count as the result of the scan and not as a bound.

With both, an empty list is an exact zero for the blocks that the script read, if the run also has no unsupported block.
A list that is not empty is exact only when it comes from an exact independent test.

The tooling has three more limits today.
It revises the spend check alone (design record 0011, section 10.4), so a header rule or an AuxPoW rule needs an extension of `validateBlockWith`.
It reports verdicts, so it does not measure outputs or state effects.
The nine ranges of the conformance corpus are a sample.
The whole chain needs option W2 of design record 0011, section 10.5, or a scan on a node.

**Outputs and state effects.**
The measurement is an exact independent test of the two values at each height.
A measurement of the verdicts under the changed output is a separate item, with its own inputs.

### 3.6 What DogeLib states

Each entry lists what DogeLib already states about the rule: the definition, each theorem, and the soundness note.
It then lists what DogeLib should add.
An addition is a theorem that states the difference, a known answer on each side of it, or a sentence in the soundness document.
An entry never asks for a change to a baseline definition.

### 3.7 Where the register lives

The record proposes a directory `docs/intent/`:

```text
docs/intent/README.md      the method in short, the classes, and the index of entries
docs/intent/auxpow.md      the entries of section 4 of this record
docs/intent/subsidy.md     the entries of section 5
docs/intent/retarget.md    the entries of section 6
```

A later area gets its own file, such as `script.md` or `transactions.md`.
An entry has the identifier `IR-<area>-<number>`, and a number is never reused.
[SOURCES.md](../../SOURCES.md) gains a table *Intent sources* with the identifiers `I1`, `I2` and so on, in the form of its table of proposal documents.
The per-area files of `docs/coverage/` and `docs/soundness/` link to the entries of their operations.

The register is reference text, so it describes the rules as they are.
This record stays frozen after adoption, and the register changes with later lanes.

### 3.8 How a lane adds an entry

1. Choose one rule, and read the DogeLib definition and Core's lines at the pin.
2. Find the sources. Read each one, and record its URL or commit and the date.
3. Quote a short phrase at most. State the rest in your own words, and keep the force of the source.
4. Give the class for each source, with the marks of section 3.3.
5. For *differs*, give the direction and the history answer, or propose the measurement.
6. List what DogeLib states and what it should add.
7. Add the source to the table of SOURCES.md.
8. Add the entry to the file of its area and to the index.

An entry has these fields, in this order:

```text
Rule       the condition, in one sentence
Core       file and lines at the pin
DogeLib    the definition and its theorems
Sources    one line for each source: identifier, what it states, class and marks
History    for "differs": what it compares, the direction, the input and context, and the answer
Proposed   theorems, known answers, measurements
```

A lane that finds a difference with a possible effect on the safety of the network stops that entry.
It follows [SECURITY.md](../../SECURITY.md) before it writes the difference in any public place.

The gates of an entry are the writing check and the links that it adds.
An entry needs the ordinary independent review of a pull request.

## 4. First entries: AuxPoW

Design record 0004 gives the behaviour of the pin, item by item.
The entries below cite its items and do not repeat them.
`W` is the wiki page I1, `N` is Namecoin Core I3, and `D1.8` is Dogecoin 1.8.0, I4.

W describes a data format and a procedure for a miner.
It states few conditions for a verifier.
So many rules below have the class *source silent* against W, and the code of Namecoin is their only statement.

### 4.1 Version bits

**IR-auxpow-1: the AuxPoW flag and the chain ID field.**

- Rule: bit 8 of `nVersion` is the AuxPoW flag, and the chain ID is the part of `nVersion` from bit 16.
- Core: C1, lines 22 to 26 and 129 to 132.
- DogeLib: `PureBlockHeader.isAuxpow` and `PureBlockHeader.chainId`.
- Sources: W is silent. Its example shows the version bytes `01 01 01 00` and gives no rule. N conforms: it has the same two constants.

**IR-auxpow-2: the chain ID of a negative version.**

- Rule: the chain ID is `nVersion >> 16`, on a signed 32-bit value.
- Core: C1, lines 110 to 113.
- DogeLib: `PureBlockHeader.chainId`, with the arithmetic shift. [The AuxPoW check](../soundness/headers.md#the-auxpow-check) records the compiler assumption.
- Sources: N differs. It computes `nVersion / VERSION_CHAIN_START`, a division that rounds toward zero (I3, `pureheader.h`, lines 105 to 108). D1.8 differs in the same way (I4, `core.h`, lines 394 to 397). W is silent.
- History: outputs, on every network. The two computations agree on every version that is not negative. For a negative version, neither gives a positive chain ID. On mainnet, `fStrictChainId` is true, and a header that is not legacy must have the chain ID `0x62` (C2, line 95). So no header that mainnet accepts has a negative version under either computation. The output is not used on mainnet, and no verdict changes there. On testnet, where `fStrictChainId` is false, the chain ID of a negative version enters `getExpectedIndex`, and the two computations can give two indices.
- Proposed: a theorem about a header that `checkAuxPowProofOfWork` accepts with a mainnet parameter record, in which `fStrictChainId` is true and `nAuxpowChainId` is `0x62`. Its version is not negative, and the two computations agree on it. No measurement.

**IR-auxpow-3: the legacy versions.**

- Rule: a version is legacy when it is 1, or when it is 2 with chain ID 0.
- Core: C1, lines 150 to 155.
- DogeLib: `PureBlockHeader.isLegacy`, with `isLegacy_iff`.
- Sources: N states version 1 alone (I3, `pureheader.h`, lines 144 to 147), so Core's test is true for one more version than N's test. Dogecoin's commit `e9c0ac7a` of I7 has the subject "Handle legacy v2 block at #66064", and Core's comment says that the chain has "a random v2 block". So the source for version 2 is Dogecoin's own history, and Core conforms to it. W is silent.
- History: the verdict of the header checks on mainnet, with N's test in Core's place. Core wider. With N's test, a header of version 2 is not legacy. So it needs the chain ID `0x62` at every height (C2, line 95), and it has chain ID 0. Core accepts such a header below height 371,337. Both reject it from that height. Used, by the statement of the commit. The lane did not read block 66,064.
- Proposed: a known answer for the header at height 66,064, from a pinned source.

### 4.2 Activation

**IR-auxpow-4: legacy blocks end and AuxPoW blocks start at one height.**

- Rule: from height 371,337 on mainnet, a legacy version is rejected. Below it, a set AuxPoW flag is rejected.
- Core: C4, lines 3072 to 3086, and C5, lines 122 and 135 to 136.
- DogeLib: `checkVersion` and `getContextualParams`, with `allowLegacyBlocks_getConsensus`.
- Sources: the commit `00423e36` of I7 sets the height 371,337, and Core conforms. D1.8 conforms on the height. Below it, D1.8 rejects a header that has a payload (I4, `main.cpp`, lines 2424 to 2429), and Core rejects a set flag. `read_auxpow_isSome` shows that a decoded header has a payload exactly when its flag is set, so the two tests agree on decoded headers. The commit `248dbdd1` of I7 adds the test of the flag to the 1.10 code. N has its own start height, 19,200 (I3, `kernel/chainparams.cpp`, line 180). W is silent on a rule, and its example is the block at that height.

**IR-auxpow-5: the chain ID of a header.**

- Rule: when `fStrictChainId` is true, a header that is not legacy has the chain ID `nAuxpowChainId`, at every height.
- Core: C2, lines 95 to 99, and C5, lines 120 to 121 and 277.
- DogeLib: `checkAuxPowProofOfWork`, with `checkAuxPowProofOfWork_iff`.
- Sources: N conforms (I3, `validation.cpp`, lines 1886 to 1891). D1.8 differs below the activation height. D1.8 tests the chain ID from that height alone (I4, `main.cpp`, lines 2400 to 2407), and Core tests it at every height for a header that is not legacy. W is silent.
- History: the verdict of `CheckAuxPowProofOfWork` on mainnet below height 371,337, with D1.8's test in Core's place. Core narrower: Core adds a condition and removes none. Not used to height 6,465,793, by the recorded Core pass (section 3.5). So each mainnet header below 371,337 has version 1 or 2, or the chain ID `0x62`.

### 4.3 The parent block

**IR-auxpow-6: the parent's chain ID.**

- Rule: when `fStrictChainId` is true, the parent's chain ID differs from the header's chain ID.
- Core: C3, lines 87 to 88.
- DogeLib: `AuxPow.check`, item 15 of design record 0004.
- Sources: N conforms (I3, `auxpow.cpp`, lines 44 to 47). D1.8 conforms, with testnet as the exception in both. The comment of D1.8 gives the purpose: to prevent the "same work from being submitted twice" (I4, `main.cpp`, line 2402). W is silent.

**IR-auxpow-7: the parent's AuxPoW flag.**

- Rule: Core has no test of the AuxPoW flag of the parent's version.
- Core: C2, lines 113 to 122.
- DogeLib: `checkAuxPowProofOfWork` has no such test, as `checkAuxPowProofOfWork_iff` shows.
- Sources: N differs. N rejects a parent whose version has the flag (I3, `validation.cpp`, lines 1916 to 1922), and its comment calls the test a "Temporary check". In I2, the commit `1c0c73d4` adds the test, and the commit `d34714aee2de11371212e772ccbc6d9f2bea038d` (2014-12-04) merges it as pull request 199. D1.8 conforms in behaviour: its check has no such test (I4, `main.cpp`, lines 2409 to 2416). D1.8 states no purpose for the absence. W is silent.
- Dogecoin's history: the commit `eabf633f` of I5 has the test (`src/main.cpp`, line 1177, at that commit). The commit `35ed1cfc` of I6 removes it. Both are in the tag `v1.10.0`, so that tag does not have the test. On the line to the tag `v1.10.1-alpha-1`, `f6c90d8c` reverts `35ed1cfc`, and `227a0137` removes the test again. Its message says that the removal is repeated "for transparency". The pin has no such test (C2).
- The release claim: the error text of the test is in none of the tags `v1.8.0`, `v1.8.3`, `v1.10.0` and `v1.14.0`. The claim covers those four tags. The lane did not test another tag.
- History: the verdict of `CheckAuxPowProofOfWork`, with N's test added to Core's. Core wider: N's test removes inputs and adds none. Not measured. N is the rule of another chain, so the measurement shows only whether Dogecoin's history has a block that N's rule would reject.
- Proposed: measurement M1 of section 7.

**IR-auxpow-8: the parent's proof of work.**

- Rule: the scrypt digest of the 80 parent bytes satisfies the `nBits` of the merge-mined header. No check reads the parent's own target, and no check validates the parent on its chain.
- Core: C2, lines 118 to 119, and C10 for the digest. Items 11 and 26 of design record 0004.
- DogeLib: `checkAuxPowProofOfWork`, with `checkAuxPowProofOfWork_iff`.
- Sources: W conforms on the target. It says that the work "meets the difficulty level of the auxiliary blockchain", and its example parent does not meet the target of its own chain. W is silent on the hash function. N uses the double SHA-256 hash of the parent. The commit `c453bcc9` of I7 states the change to scrypt for Dogecoin, and Core conforms to it.

### 4.4 The coinbase transaction and its branch

**IR-auxpow-9: the index of the coinbase transaction.**

- Rule: `nIndex` is 0. That is the only test that the transaction is the coinbase of the parent.
- Core: C3, lines 84 to 85. Item 14 of design record 0004.
- DogeLib: `AuxPow.check`, with `AuxPow.check_ok_binding`.
- Sources: W is silent on a test. It calls the transaction the coinbase of the parent block. For the coinbase branch it says that the side mask "is always going to be all zeroes". N at the commit `9b7e1498` conforms: it has the same test (`auxpow.cpp`, lines 20 to 23, at that commit). N at `master` differs. It folds the branch at the fixed index 0 (I3, `auxpow.cpp`, lines 60 to 65), and it reads the field into a local value that no check reads (I3, `auxpow.h`, lines 97 to 101). D1.8 conforms.
- History: the verdict of `CAuxPow::check`, with the test of the index removed. Core narrower: Core adds a condition and removes none. Not used to height 6,465,793, by the recorded Core pass.

**IR-auxpow-10: the field `hashBlock`.**

- Rule: Core reads the field and never tests it.
- Core: C11, lines 38 and 82. `CAuxPow::check` (C3) does not read the field. Design record 0004, section 3.
- DogeLib: `BlockHeader.read` keeps the field, and `AuxPow.check` does not read it.
- Sources: W is silent on a test. It describes the field as the hash of the parent header, says that it "is not needed", and says that the Namecoin client does not check it. N conforms: its comment says that the field is never verified.

**IR-auxpow-11: the coinbase branch.**

- Rule: the fold of the transaction ID along the coinbase branch, at index 0, equals the parent's `hashMerkleRoot`. No test bounds the length of the branch.
- Core: C3, lines 99 to 102 and 189 to 206. Items 17 and 18 of design record 0004.
- DogeLib: `checkMerkleBranch`, with `checkMerkleBranch_eq_fold`.
- Sources: W conforms. It states the fold and the use of the mask bits from the least significant bit, and it states no maximum length. N conforms.

### 4.5 The chain branch and the coinbase script

**IR-auxpow-12: the length of the chain branch.**

- Rule: the chain branch has at most 30 hashes.
- Core: C3, lines 90 to 91.
- DogeLib: `AuxPow.check`, with `AuxPow.check_ok_binding`.
- Sources: W is silent. It states no limit on the tree. N and D1.8 conform.

**IR-auxpow-13: the byte order of the chain root.**

- Rule: the script holds the chain root with its bytes reversed.
- Core: C3, lines 94 to 97. Item 20 of design record 0004.
- DogeLib: `searchChainRoot`, with `searchChainRoot_eq_ok_iff`.
- Sources: W conforms. It tells the miner to reverse the bytes of the root before it inserts the root into the coinbase. N conforms.

**IR-auxpow-14: the tree size and the trailing bytes.**

- Rule: at least eight bytes follow the root. The first four, read little-endian, equal `2^h`, where `h` is the length of the chain branch.
- Core: C3, lines 143 to 152. Item 24 of design record 0004.
- DogeLib: `AuxPow.check`, with `AuxPow.check_ok_binding`.
- Sources: W conforms in part. It says that the size "Must be a power of 2". W is silent on the byte order of the two words, which its example alone shows. W is also silent on the relation between the size and the length of the branch. N conforms.

**IR-auxpow-15: the slot of the chain.**

- Rule: `nChainIndex` equals two steps of a linear congruential generator on the nonce and the chain ID, modulo `2^h`.
- Core: C3, lines 154 to 158 and 163 to 187. Items 25 and 27 to 30 of design record 0004.
- DogeLib: `getExpectedIndex`, with `getExpectedIndex_eq` and `getExpectedIndex_mod64`.
- Sources: W conforms. It gives the same computation in C, with an `unsigned int`. W does not state the width of the chain ID. N and D1.8 conform.
- A note on intent: Core's comment says that the slot prevents the use of the same work twice for one chain. It also says that the slot makes a clash of two chains less likely. W says of the nonce that two chains that clash for one nonce "still clash for all possible nonces". The two texts state different purposes for the nonce. The rule is the same in both.

**IR-auxpow-16: the marker and the position of the chain root.**

- Rule: the root occurs in the script. If the marker `fa be 6d 6d` occurs in the script, no second marker follows its first occurrence. The first occurrence of the root then starts just after that marker. If no marker occurs, the first occurrence of the root starts at an offset of at most 20 bytes. Core finds each first occurrence with `std::search` (C3, lines 113 to 117), and `searchChainRoot_eq_ok_iff` states the same.
- Core: C3, lines 113 to 138. Items 21 to 23 of design record 0004.
- DogeLib: `searchChainRoot` and `MarkerCondition`, with `searchChainRoot_eq_ok_iff`.
- Sources: N conforms (I3, `auxpow.cpp`, lines 92 to 115). Its branch without a marker has the comment "For backward compatibility". W has the mark *source ambiguous* for one phrase, and its class depends on the reading. W tells the miner to insert "exactly one" header, and says that the marker is "only required if over 20 bytes past the start of the script". The first reading counts the bytes before the root. A root at offset 20 is then not "over 20 bytes" past the start, and needs no marker. The second reading also counts the first byte of the root. A root at offset 20 is then 21 bytes past the start, and needs the marker. The phrase does not say which bytes it counts. Core does not require the marker at offset 20. Under the first reading W conforms, and under the second W differs at that offset. D1.8 differs. D1.8 rejects a script without the marker (I4, `auxpow.cpp`, lines 51 to 52). The tag `v1.8.3` has the same rejection.
- Dogecoin's history: I14 gives it. The code of 1.8 came from another project than Namecoin Core. The code of 1.10 came from Namecoin Core with the commit `eabf633f` of I5, which has no such rejection. The author of I14 found no document or announcement of the change. I14 names block 1,731,044 as the first mainnet block without the marker.
- History: the verdict of `CAuxPow::check`, with D1.8's rejection added to Core's. Core wider: the rejection removes inputs and adds none. Used. I14 counts 6,918 mainnet blocks without the marker to height 5,040,000. Section 7.1 gives a scan that agrees. So Core's rule is part of history and is fixed.
- Proposed: a known answer for the full header at height 1,731,044, from a pinned source. A stage 2 lane that commits the scan of section 7.1 as an exact independent test.

The entries above do not cover every item of design record 0004.
A later lane adds the others in the same form.

## 5. First entries: the random block reward

The rule applies to heights 1 to 144,999 on mainnet, so each entry has the mark *closed era*.
Design record 0010, section 2, gives the behaviour of the pin.
`R` is the README I8, `D1.6` is the commit I9, `N1.6` is the release note I10 and `A` is the announcement I11.

**IR-subsidy-1: the range of the reward.**

- Rule: the subsidy is `(1 + draw)` coins, and the draw lies in [1, `maxReward`]. `maxReward` is 999,999 below height 100,000 and 499,999 from it. So the subsidy is 2 to 1,000,000 coins, then 2 to 500,000 coins.
- Core: C6, lines 131 to 141.
- DogeLib: `getDogecoinBlockSubsidy` and `uniformInt`, with `uniformInt_preimages`.
- Sources: A and R differ. A gives "0-1,000,000 DogeCoin Reward" for the first range. R gives the same two ranges, and its text describes "a number between 0 and the maximum reward". D1.6 conforms: its code has the same two ranges as the pin.
- History: outputs, closed era. The printed-schedule comparison sets Core's range beside the range that A or R prints for a height. At each height for which A or R prints a range, Core's range lies in that range. At height 100,000, Core's range of 2 to 500,000 coins lies inside A's first range (IR-subsidy-4). So no such height can show a value that the printed range excludes. R prints no range for heights 99,001 to 99,999, and the printed-schedule comparison does not cover them. A and R state a range and no map from a seed to a reward, so they give no second value to compare. The `block.subsidy` run is a separate comparison of DogeLib with Core's code, not with a printed schedule. It covers each height from 1 to 145,000 on its real previous hash ([subsidy evidence](../comparison-evidence.md#block-subsidy-comparison-evidence)).
- Proposed: a theorem for a mainnet height from 1 to 144,999 at which `getDogecoinBlockSubsidy` succeeds, that is, the draw ends within its fuel. The subsidy is then at least 2 coins and at most `maxReward + 1` coins. [The block subsidy coverage](../coverage/blocks.md#block-subsidy) says that no theorem bounds a subsidy today.

**IR-subsidy-2: the seed.**

- Rule: the seed is the number that seven hexadecimal characters of the previous block hash give, characters 7 to 13 of its display form.
- Core: C6, lines 133 to 137.
- DogeLib: `subsidySeed`.
- Sources: R is silent. It names "a Mersenne Twister pseudo-random number generator" and no seed. A is silent, and says only "such random". R and N1.6 give the reason for the end of the rule. R says that large pools mined "only high reward blocks", and N1.6 says that the change will "prevent block cherry-picking". D1.6 conforms.
- A note on history: before D1.6, the code had four more ranges to height 600,000, and two of them took characters 6 to 12 (I9, the removed lines). No block reached those ranges.

**IR-subsidy-3: the draw.**

- Rule: the draw is one value of `boost::uniform_int<>(1, maxReward)` over `boost::mt19937`.
- Core: C6, lines 16 to 21.
- DogeLib: `generateMTRandom`, `Mt19937` and `uniformInt`, which follow Boost 1.70.0 ([SOURCES.md](../../SOURCES.md)).
- Sources: R is silent on the algorithm that maps a generator word to the range. No Dogecoin text states it. Core defines the rule through the Boost release of its build.

**IR-subsidy-4: the heights of the schedule.**

- Rule: the range changes at height 100,000, and the random reward ends at height 145,000.
- Core: C6, lines 129 to 142, and C5, lines 79 and 127 to 128.
- DogeLib: `subsidyMaxReward` and `getDogecoinBlockSubsidy`.
- Sources: A differs at one height. A gives the first range to "Block 1-100,000" and the second from block 100,001, and Core gives height 100,000 the second range. R conforms on the two heights that it states: its second range starts at 100,000, and its fixed reward starts at 145,000. R is silent on heights 99,001 to 99,999, because it prints the first range as "1–99,000". Core gives those heights the first range. The message of R's commit says that it corrects "an off-by-one error in the documentation", and gives no reading for those heights. D1.6 conforms, and its message says that the changes start "at block 145K". N1.6 conforms on 145,000.
- History: outputs against A, closed era. Used at one height: at height 100,000 the largest reward is 500,000 coins in Core and 1,000,000 coins in A. The verdict of block 100,000 under A's range is not measured.
- Proposed: measurement M3 of section 7.

**IR-subsidy-5: the fixed schedule.**

- Rule: from height 145,000 the subsidy is 500,000 coins shifted right by `height / 100000`, and 10,000 coins from height 600,000.
- Core: C6, lines 142 to 148.
- DogeLib: `getDogecoinBlockSubsidy`.
- Sources: R conforms. Its schedule gives 250,000 coins from 145,000, a half at each 100,000 blocks, and 10,000 coins from 600,000. D1.6 conforms. N1.6 conforms on the 250,000 coins and on the halves. A has the mark *source ambiguous* in two separate places. First, A prints height 600,000 in two lines: its last random range ends with "600,000", and its fixed reward is for "Block 600,000+". One reading gives that height the random range, and the other gives it 10,000 coins. Core gives it 10,000 coins. Second, A states "Max Coins: 100,000,000,000 DOGE" and a reward of 10,000 coins at every block from 600,000. One reading ends the reward at the maximum, and the other has no maximum. Core has no maximum. Under the second reading of each place, A conforms. This rule has no *closed era* mark, because its last clause applies to every later height.

## 6. First entries: DigiShield

The rule applies from height 145,000 on mainnet.
`R`, `D1.6` and `N1.6` are the sources I8, I9 and I10, as in section 5.
`G` is DigiByte's code I12, and `GP` is DigiByte's page I13.
G is the rule of another chain. A difference from G shows what Dogecoin changed when it adapted the code.

**IR-retarget-1: a retarget at each block.**

- Rule: from candidate height 145,000, Core computes the target again at each block. The timespan is the time of the previous block minus the time of the block before it. The computed target can equal the previous target.
- Core: C8, lines 49 to 87, C4, lines 3068 to 3070 and 3089, and C5, lines 127 to 130.
- DogeLib: `nextWorkRequired`. [Next-work selection](../soundness/work.md#next-work-selection-and-work-parameters) describes the two intervals.
- Sources: R conforms. It says that the retarget changed "from four hours to once per block". G conforms: its new interval is one block, from its own height 67,200. GP conforms. N1.6 says only that the new algorithm retargets "much faster". D1.6 conforms, by the argument below.
- The boundary: D1.6 takes the interval 1 when the candidate height is at least 145,000 (I9, `main.cpp`, the lines that set `fNewDifficultyProtocol`). Core has two sources for the interval. `ContextualCheckBlockHeader` selects the parameter record of the candidate height (C4, line 3070). Core's local flag reads the previous height (C8, line 50). At candidate height 145,000 the flag is false, so the interval comes from the record. That record is the DigiShield record, with a timespan and a spacing of 60 seconds, so its interval is 1 (C5, lines 127 to 130). From candidate height 145,001 the flag gives 1. So both programs compute a target at each block from candidate height 145,000. This argument is a reading of the two sources. `retargetInterval_no_recovery` and `retargetInterval_eq_record_of_nonretarget` describe Core's recovery branch, and no theorem compares Core's selection with that of D1.6.

**IR-retarget-2: the damped timespan.**

- Rule: the modulated timespan is the target timespan plus one eighth of the difference between the actual and the target timespan. The division rounds toward zero, also for a negative difference.
- Core: C7, lines 50 to 53.
- DogeLib: `calculateDogecoinNextWorkRequired`, with `Int.tdiv`, `modulatedTimespan_mem` and `filteredTimespan_rounding`.
- Sources: G differs. G has no such step: it applies its limits to the actual timespan (I12, `main.cpp`, lines 979 to 984). D1.6 conforms: it adds the expression, with the comment "amplitude filter". Core's comment credits the DigiShield code and the filter to named authors, and states no purpose for the divisor 8. R, N1.6 and GP are silent on the step. Core's test C9 says that the rounding "is not obvious from the code", and it pins one case.
- History: outputs against G, the target of a block. Not measured. The lane proposes no measurement, because D1.6 states the step for Dogecoin from the first DigiShield block.

**IR-retarget-3: the limits of one step.**

- Rule: the modulated timespan is at least three quarters and at most one and a half times the target timespan.
- Core: C7, lines 55 to 56 and 68 to 72.
- DogeLib: `modulatedTimespan_mem`, and the theorems of the DigiShield bounds ([compact encoding and difficulty retarget](../soundness/work.md#compact-encoding-and-difficulty-retarget)).
- Sources: G conforms on the two fractions, and applies them to the actual timespan. Core and D1.6 apply them to the modulated timespan. GP gets no class. It says that the difficulty can "decrease in larger movements" than it can increase, and it does not define a movement. Two illustrations show why the measure matters. Both use the ideal factors of the timespan limits, 3/4 and 3/2, before the rounding of the division and the cap at `powLimit`. As factors of the target, they lower it by a quarter and raise it by a half. If the difficulty is the inverse of the target, they are the factors 4/3 and 2/3, a rise and a fall of one third each. The illustrations do not decide what GP means. GP, R and N1.6 state no numbers.

**IR-retarget-4: the limits before DigiShield.**

- Rule: when Core retargets below DigiShield, every 240 blocks, the timespan is at most four times the target timespan. It is at least one sixteenth of it to candidate height 5,000, one eighth to 10,000, and one quarter above.
- Core: C7, lines 57 to 66, and C8, lines 49 to 73 for the interval.
- DogeLib: `calculateDogecoinNextWorkRequired`, with the four bound theorems.
- Sources: D1.6 conforms. It has the same three height ranges and the same limits (I9, `main.cpp`, lines 1236 to 1254). The lane found no statement of the purpose of the three ranges. The mark *closed era* applies.

**IR-retarget-5: the cap and the product.**

- Rule: the new target is the old target times the modulated timespan, divided by the target timespan, in 256-bit arithmetic that wraps. A result above `powLimit` becomes `powLimit`.
- Core: C7, lines 74 to 86.
- DogeLib: `retarget_decoded_le_powLimit`, `retarget_eq_of_no_wrap` and `no_wrap_of_le_powLimit`.
- Sources: G and D1.6 conform on the formula: a product, a quotient and a cap at the limit (I9, `main.cpp`, lines 1257 to 1263, and I12, `main.cpp`, lines 976 to 992). They differ in the arithmetic. G and D1.6 compute in `CBigNum`, and Core computes in `arith_uint256`, whose product wraps at `2^256`. R is silent.
- History: outputs, for one question alone: can the width of the product change the result on the same operands? The operands are the old target, the modulated timespan, the divisor and the cap. Core's product is `base_uint::operator*=` ([arith_uint256.cpp, lines 56–64](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/arith_uint256.cpp#L56-L64)), which drops the carry of the top word. `retarget_eq_of_no_wrap` shows that Core's result equals the exact result when the product does not wrap. `no_wrap_of_le_powLimit` and `mainnet_limit` show that it does not wrap for the mainnet parameters when the old target is at most `powLimit`. Core's target check gives that bound for a block that passed it (`validProofOfWorkTarget_iff`). So, under those hypotheses, the width alone does not change the result.
- What this does not show: that the earlier programs give Core's target on history. G supplies another modulated timespan (IR-retarget-2), so its operands differ. G's cap is in I12, `main.cpp`, lines 1001 to 1006.

## 7. Proposed measurements

The lane ran no measurement.
Each item below is a method, for the maintainer to approve or reject:

| Number | Entry | Question | Method |
| --- | --- | --- | --- |
| M1 | IR-auxpow-7 | Does a mainnet AuxPoW block have a parent version with bit 8 set? | A script reads the parent header of each AuxPoW payload and tests one bit. It uses no DogeLib code. On the ranges B, C, D, E1, E2, F and H of the conformance corpus it gives a sample. The whole chain from 371,337 needs a scan on a node. |
| M2 | IR-auxpow-3 | Which mainnet headers below 371,337 have version 2? | A script reads the version of each header. Headers suffice, from the Electrum source of the existing header fixtures. |
| M3 | IR-subsidy-4 | Does block 100,000 pass the coinbase limit when Core's draw uses the first range at that height? | The experiment substitutes one value in Core's rule: `maxReward` 999,999 at height 100,000. A gives a range and no map from a seed to a reward. So the result is a statement about Core's draw with A's range, not about A. A script computes that draw from the previous hash in the committed subsidy fixture, by Boost's algorithm and without DogeLib code. The subsidy is `(1 + draw)` coins (C6, line 141). The limit is the fees plus the subsidy (C12), so the script also needs the fees of the block. They need each output that the block spends, or a fee total that an independent source checks. No committed fixture holds block 100,000 or those outputs. |

M1 reads four bytes of each parent header, outside the transactions of the payload.

### 7.1 A result for IR-auxpow-16

One scan ran outside this lane, and its result came to the lane as a report.
The lane did not run it, and the repository has no record of it yet.

- Input: the full header of each mainnet block from height 371,337 to 6,483,459, read by read-only RPC from a node that runs the pin.
- Method: `block.header.read` of `dogelib-oracle`, built at commit `6ef0e12`, decodes each header. The scan then searches the first input script of each AuxPoW payload for the four marker bytes.
- Result: 6,918 blocks have no marker. Their heights lie from 1,731,044 to 2,269,478. In each one the root starts at offset 9. No later block to height 6,483,459 lacks the marker.

The scan reads the header through DogeLib's reader, so it is not an exact independent test in the sense of section 3.5.
I14 is the independent source: its author counts 6,918 blocks to height 5,040,000 and names the same first block.
The two counts agree.
The scan reads the script bytes of the first input alone, and it makes no statement about the transactions of a payload.

## 8. Stages and exit conditions

### Stage 1: the register

The stage adds `docs/intent/` with the entries of sections 4 to 6, and the table *Intent sources* in SOURCES.md.
It links the entries from `docs/coverage/` and `docs/soundness/`.
It exits when each entry has its fields, each source has its revision and date, and the writing check and the links pass.

### Stage 2: the measurements

One lane for each approved measurement of section 7.
Each lane commits its script and its expected form before the run, and records the run in [docs/comparison-evidence.md](../comparison-evidence.md).

### Stage 3: the proposed theorems

The theorems of IR-auxpow-2 and IR-subsidy-1, each in the proof library of its layer.

### Later stages

One area for each stage: the rules of design record 0010, Script, the transaction checks and the header times.
Each stage states its sources before it classifies a rule.

### Gates

This record needs the writing check and its links.
No stage changes a pin, a baseline definition or the trust policy.

## 9. Excluded and deferred

- The transactions of an AuxPoW payload (section 1).
- The first publication of the "amplitude filter" that Core's comment credits. The lane found it first in D1.6.
- The DigiByte announcement thread on bitcointalk.org, which the lane did not read.
- Testnet and regtest rules, except where an entry names them.
- The minimum-difficulty rule of testnet from height 157,500 (C7, lines 23 to 39).

## 10. Decisions

**Decision maker:** Maintainer.
Each row is a proposal:

| Number | Topic | Proposal | Status |
| --- | --- | --- | --- |
| 1 | The register | Adopt the method of section 3. It has one entry for each rule and a class for each pair of a rule and a source. It has the marks *source ambiguous* and *closed era*. | Proposed |
| 2 | Location | `docs/intent/` with one file for each area, an index, and a table *Intent sources* in SOURCES.md with identifiers `I1` on (section 3.7). | Proposed |
| 3 | Earlier Dogecoin releases as sources | The code of an earlier Dogecoin release is an intent source (section 3.2). | Proposed |
| 4 | Authority | The register never changes a baseline definition, and a *differs* entry is not a proposed revision. | Proposed |
| 5 | Measurements | Approve or reject M1, M2 and M3 of section 7, each as its own lane. | Proposed |
| 6 | Theorems | The two theorems of stage 3 as ordinary proof lanes. | Proposed |

## 11. Remaining risks

| Risk | Mitigation |
| --- | --- |
| A reader takes a *differs* entry as a statement that Core is wrong. | Section 1 and decision 4. The register states what each source says and what Core does, and no more. |
| A lane resolves an ambiguous source by a guess. | The mark *source ambiguous* of section 3.3, which keeps the wording and both readings. |
| A source changes after the lane reads it. | Each source has a commit, or a revision and the date. The wiki page has its revision number. |
| The class against code is taken as the class against intent. | Section 3.2: an entry says whether it rests on code or on a statement. |
| An empty result on the corpus ranges is read as an answer for the chain. | Section 3.5 states the limit, and each entry gives the height or the ranges of its answer. |
| The recorded Core pass is taken to cover a rule that the harness does not run. | The pass runs `CheckBlockHeader` with proof of work, `ContextualCheckBlockHeader`, `CheckBlock`, `ContextualCheckBlock` and `ConnectBlock` ([what the harness runs](../core-harness.md#what-the-harness-runs)). An entry for a rule outside those functions cannot cite the pass. |
| An entry discloses a difference that needs a private report first. | The stop rule of section 3.8 and SECURITY.md. |

There is no pin change, trust-policy exception, Lean change or fixture change in this record.
Adoption of the record does not establish any proposed theorem, and it does not authorize a measurement or the merge of a later lane.
