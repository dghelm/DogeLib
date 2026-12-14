# Brief of the read of the rule of `AuxPowCoinbaseBranchBound`

This text is the prompt that produced [the record](../auxpowbranch.md).
It is exact, with three exceptions.
Placeholders replace the DogeLib and Core clone paths of the maintainer's machine, and one scope paragraph is shortened.
The final instruction, which told the reader how to report that the record was written, is left out.

````markdown
# Model read: the rule of `AuxPowCoinbaseBranchBound` against design record 0018 and Dogecoin Core

You are an independent reviewer. You did not write this code. Read the Lean definitions line by line against the sources below, and report every place where they disagree. Don't trust doc comments, COVERAGE.md or SOURCES.md. Read the code on both sides. Do not edit any file in DogeLib or Core, and do not build or run anything.

- DogeLib (read-only): <DogeLib clone>, at revision af57c06. Read each file with `git -C <DogeLib clone> show af57c06:<path>`.
- Core at the pin e0a1c157791544e818c901bd9341896965afbf9d (read-only): <Dogecoin Core clone>. Its working tree can be at another commit. Read each file with `git show e0a1c157791544e818c901bd9341896965afbf9d:<path>`.
- The rule, in one sentence of design record 0018, section 1 (`docs/design/0018-auxpow-coinbase-branch-bound.md`): "From an activation height, a block is invalid if the coinbase branch of its AuxPoW has more than 30 hashes." Section 3 of the record (*The rule at the pin*) states what Core does today, and sections 5 to 8 state where the test runs on each path.

## Scope

**Lean**, definitions outside `Proofs/`: DogeLib/Proposals/AuxPowCoinbaseBranchBound.lean (all definitions); in DogeLib/Proposals/Framework/Block.lean the extension E6 (the header test field of `BlockRevision`, its accept form and its place in `validateBlockWithActive`); DogeLib/Proposals/Framework/Header.lean (the header index path with the test: `revisedStep`, `revisedSequence` and what they call). They use the AuxPoW types and `AuxPow.check` of DogeLib/Block/AuxPow.lean, the header type of DogeLib/Block/Header.lean (or where `BlockHeader` and its payload are), and `acceptBlockHeader` of DogeLib/Block/HeaderSequence.lean.

**Core**: src/auxpow.h and src/auxpow.cpp (`CAuxPow`, its serialization, `CAuxPow::check`, the bound on the chain branch, `CheckMerkleBranch`); src/primitives/pureheader.h and src/primitives/block.h (the header and its AuxPoW payload); src/validation.cpp (`CheckBlockHeader`, `ContextualCheckBlockHeader`, `CheckBlock`, `AcceptBlockHeader`, `CheckAuxPowProofOfWork`, or wherever Core calls `CAuxPow::check`).

Core at the pin has no code of the rule. So the read has three questions:

1. Does the Lean test count the hashes of the coinbase branch exactly as Core stores them (the vector of hashes that `CAuxPow` reads as its coinbase branch, not the chain branch, and not the index)? Is "more than 30" implemented as more than 30 (31 rejects, 30 accepts)? Does a header without an AuxPoW payload pass the test, as the record says?
2. On the block path: when `active` is true, does the test run for every block after the header checks the record names (place A), for both values of `fCheckPOW`, skipping only the mainnet genesis hash, and is a rejection a rejection through every embedding, never an unsupported result or an acceptance? When `active` is false, does it change nothing?
3. On the header index path: does the test run exactly where the baseline `acceptBlockHeader` would add a new entry for an ordinary header (not for the genesis hash, not for a known hash, not after a baseline failure), at height `prev.height + 1`, and does a rejection keep the input index? Compare with Core's `AcceptBlockHeader` order of steps.

The module documentation states the declared choices (for example the activation height without signalling, the rejection without a Core reject reason, DoS score or code). A documented choice is not a finding, but check that it is stated.

Stay on the two branches and their lengths. Other content of the AuxPoW is outside this read.

Give a concrete input for any discrepancy. For any you are unsure of, say so, and give the input that would settle it.

## Output

Write the record to the record file as Markdown in this shape:

```
# Model read: the rule of `AuxPowCoinbaseBranchBound`

- Reader: <model name and version>, an independent model reviewer, not a human
- Date: 2026-12-13
- DogeLib: af57c06. Core: e0a1c157791544e818c901bd9341896965afbf9d
- Scope: <files>

## Result
<two or three sentences: discrepancies found, yes or no; overall confidence>

## Findings
<one entry per discrepancy or suspected discrepancy: Lean file:line, source file:line, what differs, a concrete input if known, severity (consensus-divergent / domain-boundary / documentation-only), confidence>

## Checked and agreeing
| Source construct (file:lines) | Lean definition (file:line) | Notes |

## Not checked
<anything in scope you did not compare, and why>
```
````
