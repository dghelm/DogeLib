# Light-client proofs

**Status:** Adopted on 2026-12-09, with the decisions of section 14 and the amendment of section 16.
This record is frozen. Implementation status belongs in ROADMAP.md and COVERAGE.md.

**Date:** 2026-12-09
**Companions:** [Contribution policy](../../CONTRIBUTING.md), [sources](../../SOURCES.md), [coverage](../../COVERAGE.md), [soundness](../../SOUNDNESS.md), [the soundness of headers](../soundness/headers.md), [the soundness of work](../soundness/work.md), [the guide for a consumer](../consuming.md), [design record 0004](0004-header-proof-of-work.md), [design record 0006](0006-contextual-header-validation.md), [design record 0008](0008-header-sequence-validation.md) and [design record 0010](0010-block-validity.md).

## 1. Purpose and boundary

A *light client* holds block headers and no blocks.
For one transaction it gets a *Merkle branch*: the hashes that lead from the transaction ID to the Merkle root of a header.
The usual name for this evidence is simplified payment verification (SPV).
DogeLib has the header checks and the Merkle root, but no statement of what such a client can conclude.

This record proposes that statement and the stages that prove it.
It keeps three conclusions apart, because they rest on different hypotheses:

1. **The header checks passed.** Each header of a path that the client supplies passed the checks of `processNewBlockHeaders` (section 4).
2. **The branch commits to the transaction.** The transaction is in every transaction list that has the Merkle root of that header, apart from named alternatives (section 5).
3. **The path is the chain that the client trusts.** No check of the first two conclusions establishes it. Section 6 states the assumptions, and one claim about accumulated work.

The record proposes no combined predicate and no theorem that joins the three.
A reader of one theorem then sees which conclusion it gives.

The record adds no Lean code, no fixture and no oracle operation.
Each definition, theorem and comparison that it names is proposed work, not a result.
Adoption of the record establishes no result.

DogeLib models no chain selection.
So the record makes no claim about confirmations, finality or membership of the best chain, and it proposes no definition with such a name.
Section 7 lists what the three conclusions do not give.

The maintainer chose this milestone ahead of the regtest work on 2026-12-09.

## 2. Reference software revision

Core is Dogecoin Core at the pin `e0a1c157791544e818c901bd9341896965afbf9d` of [SOURCES.md](../../SOURCES.md).
The line ranges identify the inspected source:

| Reference | Pinned source and inspected lines | Subject |
| --- | --- | --- |
| C1 | [validation.cpp, lines 2927–2937](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L2927-L2937) | `CheckBlockHeader`. |
| C2 | [dogecoin.cpp, lines 89–125](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/dogecoin.cpp#L89-L125) | `CheckAuxPowProofOfWork`. |
| C3 | [auxpow.cpp, lines 80–206](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/auxpow.cpp#L80-L206) | `CAuxPow::check`, `getExpectedIndex` and `CheckMerkleBranch`. |
| C4 | [consensus/merkle.cpp, lines 46–187](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/consensus/merkle.cpp#L46-L187) | `MerkleComputation`, `ComputeMerkleRoot`, `ComputeMerkleBranch`, `ComputeMerkleRootFromBranch`, `BlockMerkleRoot` and `BlockMerkleBranch`. |
| C5 | [merkleblock.cpp, lines 12–181](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/merkleblock.cpp#L12-L181) | `CMerkleBlock` and `CPartialMerkleTree`: `TraverseAndBuild`, `TraverseAndExtract` and `ExtractMatches`. |
| C6 | [merkleblock.h, lines 50–155](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/merkleblock.h#L50-L155) | The fields and the serialization of `CPartialMerkleTree` and `CMerkleBlock`, and `CalcTreeWidth`. |
| C7 | [rpc/rawtransaction.cpp, lines 240–352](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/rpc/rawtransaction.cpp#L240-L352) | The RPCs `gettxoutproof` and `verifytxoutproof`. |
| C8 | [net_processing.cpp, lines 1128–1150](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/net_processing.cpp#L1128-L1150), [lines 1954–1977](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/net_processing.cpp#L1954-L1977) | The `merkleblock` message for a filtered block, and the `headers` message. |
| C9 | [primitives/block.h, lines 23–62 and 100–111](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/primitives/block.h#L23-L111) | `CBlockHeader` with its AuxPoW payload, and `CBlock::GetBlockHeader`. |
| C10 | [chain.cpp, lines 14–36 and 150–163](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chain.cpp#L14-L163) | `CBlockIndex::GetBlockHeader` and `GetBlockProof`. |
| C11 | [validation.cpp, lines 2780–2783](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/validation.cpp#L2780-L2783) | `nChainWork` and `pindexBestHeader` in `AddToBlockIndex`. |
| C12 | [test/merkle_tests.cpp, lines 67–134](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/test/merkle_tests.cpp#L67-L134), [test/pmt_tests.cpp, lines 111–125](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/test/pmt_tests.cpp#L111-L125) | The tests `merkle_test` and `pmt_malleability`. |
| C13 | [chainparams.cpp, lines 180–205](https://github.com/dogecoin/dogecoin/blob/e0a1c157791544e818c901bd9341896965afbf9d/src/chainparams.cpp#L180-L205) | The mainnet checkpoint table. |

The registry records C1, C2, C3, C4, C9, C10, C11 and C13 as D33, D6, D55, D42, D41, D75, D33 and D9.
It has no entry for `merkleblock.cpp`, `merkleblock.h` or the two RPCs of C7.
The stage that first specifies one of them adds its row.
The findings below come from source inspection, without a Core comparison run.

## 3. What a light client is given

### 3.1 Headers

Core's `headers` message holds full headers (C8, lines 1954 to 1960).
A full header is the 80-byte pure header and, when the version has the AuxPoW flag, the AuxPoW payload (C9, lines 36 to 48).
For such an entry Core reads the header with its payload from disk (C10, lines 20 to 27).

The 80 bytes of a merge-mined header do not suffice for its proof of work.
`CheckAuxPowProofOfWork` rejects a header with the AuxPoW flag and no payload (C2, lines 102 to 105).
With a payload it reads the parent header, the coinbase transaction of the parent block, the coinbase branch and the chain branch (C2, lines 118 to 122, and C3).
So a client that checks proof of work holds each of these parts for each merge-mined header of its path.
The block hash is the digest of the 80 bytes alone, so it does not cover the payload ([full headers](../soundness/headers.md#full-headers-and-the-auxpow-payload)).

`BlockHeader` and `BlockHeader.read` are DogeLib's full header and its reader.
This record takes decoded `BlockHeader` values as the client's input.
It excludes the serialization of the transactions in an AuxPoW payload, as design record 0014 does.

### 3.2 The evidence for a transaction

At the pin, Core gives a light client a *partial Merkle tree*, not a single branch.
The `merkleblock` message and the RPC `gettxoutproof` both serialize a `CMerkleBlock` (C8, lines 1128 to 1140, and C7, lines 313 to 316).
A `CMerkleBlock` holds a full header and a `CPartialMerkleTree` (C6, lines 129, 130, 152 and 153).
The tree holds a transaction count, a list of hashes and a list of flag bits (C6, lines 54 to 60).

`ExtractMatches` computes a root from the three fields and returns the matched transaction IDs with their positions (C5, lines 150 to 181).
The transaction count comes from the sender.
It fixes the height of the tree that `ExtractMatches` walks (C5, lines 165 to 167, and C6, lines 66 to 68).
The header's Merkle root does not hold the count ([transaction lists with one Merkle root](../soundness/headers.md#transaction-lists-with-one-merkle-root)).

Core also has the functions of a single branch.
`ComputeMerkleBranch` builds the branch of one position, and `ComputeMerkleRootFromBranch` folds a leaf along a branch (C4, lines 139 to 156).
At the pin, the only caller of the first outside the tests is the AuxPoW initializer, through `BlockMerkleBranch` (`auxpow.cpp`, line 42).
The second has no caller outside the tests.
C12 tests both against the root of the block.

A single branch is the form that other servers of public chain data give, and the form that a contract or a circuit checks.
Each match of a partial Merkle tree also reduces to a single branch of the tree height (section 5.6).
So the record takes the single branch as its first object, and the partial Merkle tree as a later stage.

`verifytxoutproof` shows what Core itself concludes from a `CMerkleBlock`.
It compares the extracted root with the header's `hashMerkleRoot` (C7, line 341).
It then requires that its own block index holds the header's hash on its active chain (line 346).
It runs no proof-of-work check on the received header.
The node's own validated chain takes the place of conclusions 1 and 3 there.
A light client has no such chain, so it needs both conclusions from other sources.

### 3.3 An anchor

Mainnet has several million headers, and a light client seldom starts at the genesis block.
Design record 0008, section 5.3, lets a block index start at an *anchor*: an entry without a predecessor above height 0.
The client supplies the anchor, its height and its chain work.
Section 4.3 says what that means for the claim.

## 4. Conclusion 1: the header checks passed

### 4.1 The existing statements

`processNewBlockHeaders` specifies Core's `ProcessNewBlockHeaders` on the block-index model ([the sequence](../soundness/headers.md#the-sequence-processnewblockheaders)).
For each header that the index lacks, the step `acceptBlockHeader` runs these checks:

- `checkBlockHeader`: `CheckBlockHeader` with proof of work (C1), which is `CheckAuxPowProofOfWork` (C2) with `CAuxPow::check` (C3).
- The index holds the header's `hashPrevBlock`, and that entry has no failure flag.
- `contextualCheckBlockHeader` on the view of that entry. It tests the version gates, the required `nBits`, the last checkpoint in the index, the two time checks and the outdated versions.

`process_linear` states the result for a path.
Let the headers link in order from an entry `tip` of a well-formed index.
Let the index hold none of their hashes, let the hashes differ, and let none be the genesis hash.
Let `tip` and its ancestors in the index have no failure.
Then the call succeeds exactly when each header passes `checkBlockHeader` and the contextual check on its view.

`checkAuxPowProofOfWork_iff` and `AuxPow.check_ok_binding` then state what an accepted merge-mined header gives ([header proof of work](../soundness/headers.md#header-proof-of-work)).
The scrypt digest of the 80 parent bytes meets the target of the header's own `nBits`.
The parent's Merkle root is the fold of the coinbase transaction ID along the coinbase branch.
The coinbase script holds the chain root, and the chain root is the fold of the header's hash along the chain branch.
These three statements are equalities of computed digests.
[The AuxPoW check](../soundness/headers.md#the-auxpow-check) states their limits, and this record adds nothing to them.

### 4.2 The statement for a client

Conclusion 1 is a restatement of `process_linear` for a client, with no new header rule.
The proposed target `process_path_checked` has this form:

- Hypotheses: the hypotheses of `process_linear`, and a successful call.
- Conclusion: for each position `i`, the header passed `checkBlockHeader`. It passed `contextualCheckBlockHeader` on the `i` earlier headers followed by the view of `tip`. Its entry is at height `tip.height + i + 1`.

The conclusion is about DogeLib's definitions.
Source review and the header comparisons connect them to Core, not a theorem ([comparison evidence](../comparison-evidence.md#header-sequence-comparison-evidence)).

Three limits belong to the statement.

**Known headers.** A header whose hash the index holds is accepted without a check (`accept_known`).
So a successful call says nothing about a header that the index held before the call.
It also says nothing about the payload that the client sent with such a header, because the hash does not cover the payload.
`process_path_checked` therefore requires that the index lacks every hash of the path.
The client can test that condition before the call.

**Adapter errors.** Where the contextual check needs an entry below the anchor, the step returns an adapter error, not a verdict.
On mainnet from height 145,000 the view has 11 entries (`contextualViewDepth_eq`).
Below that height it has 241 entries.
So the client supplies the anchor and at least the entries of that view above it, or the first headers fail with `shortView`.

**The adjusted time.** The time checks compare a header with the adjusted time of the context.
The client supplies it from its own clock.
`process_adjustedTime_mono` covers a later time for the whole call.

### 4.3 What a supplied anchor means

Every entry that the client puts into the index is a hypothesis of conclusion 1.
`checkWellFormed` tests the hash of each entry and the links between entries.
It does not test an anchor's height or its chain work, and it cannot test that the anchor is a block of any chain.

The contextual check reads the height, the time and the `nBits` of the entries of the view.
The height selects the parameter record, and so the AuxPoW gate, the retarget rule and the version thresholds.
A wrong height of the anchor gives the result of another era.
The 80-byte header does not hold the height.

The client can reduce the supplied entries to one trusted fact.
Suppose that the client trusts one hash at one height, and supplies the entries below it that the view needs.
In a well-formed index each key is the hash of its header, and each entry links to the entry under its `hashPrevBlock` one height below.
So two supplied views below one trusted hash are equal, or two of their 80-byte header encodings collide.
The proposed target `ancestorView_eq_or_collision` states this, and it names the two encodings.
The trusted fact is then the hash, its height and, for section 6, its chain work.

**Checkpoints.** `lastCheckpointInIndex` finds a checkpoint only when the index holds an entry under its table hash (C13).
An index that starts at an anchor above every checkpoint holds none.
Check 4 then rejects nothing, by `contextualCheck_no_checkpoint`.
So conclusion 1 above such an anchor includes no checkpoint test.
A client that wants one supplies the checkpoint entry, or compares its anchor with the table itself.

When the index holds a checkpoint entry, check 4 rejects each header at a height below that of the last such entry.

## 5. Conclusion 2: the branch commits to the transaction

### 5.1 Definitions

The record proposes two definitions in a specification module `DogeLib.Block.MerkleBranch`:

- `merkleRootFromBranch leaf branch index`: Core's `ComputeMerkleRootFromBranch` (C4, lines 145 to 156), with a 32-bit unsigned index. Step `k` puts the branch hash on the left when bit `k` of the index is set.
- `merkleBranch leaves position`: Core's `ComputeMerkleBranch` (C4, lines 139 to 143), stated over the levels of `merkleLevel`, as `merkleRoot` is.

`AuxPow.checkMerkleBranch` is the same fold with a signed index and the special value −1 (C3, lines 189 to 206).
A target relates the two folds for an index from 0 to 2^31 − 1.

The *depth* of a list of `n` transactions is the least `d` with `n ≤ 2^d`.
A list of one transaction has depth 0, and its root is its transaction ID.

### 5.2 Completeness

The target `merkleRootFromBranch_merkleBranch` covers a branch from real leaves.
Take a nonempty list of leaves and a position below its length and below 2^32.
The fold of that leaf along `merkleBranch` gives the root of `computeMerkleRoot`.
`merkleBranch_length` gives the length of the branch as the depth of the list.
Neither target needs a hypothesis about the hash.

In an odd level, the last node has no right neighbour, and Core pairs it with itself (C4, lines 102 to 112).
So the branch of the last leaf of `[A, B, C]` starts with the ID of `C` itself.
A branch hash that equals the running hash is therefore normal at a step whose index bit is 0.

### 5.3 What the fold does not check

Four facts limit what a successful fold shows.
Each one gives the client an obligation or the theorem an alternative.

**The fold ignores the high bits of the index.** The fold reads one bit of the index for each branch hash and ignores the higher bits (C4, lines 147 to 154).
So every index with the same low bits gives the same root.
*The client checks that the index is below 2^length*, or it cannot use the index as a position.

**A position is known only up to odd duplication.** The leaves `[A, B, C]` have the root of `[A, B, C, C]` (`computeMerkleRoot_duplicate_last`).
So the branch of `C` at position 2 also folds to the root with index 3.
A list of five leaves has depth 3, and the indexes 4, 5, 6 and 7 can all fold the fifth leaf to the root.

The *real position* of an index is the position that a walk from the root reaches.
The walk follows the bits of the index, and it takes the left neighbour of each node that the tree lacks.
An index below the number of transactions is its own real position.
The client does not know that number, because the root does not hold it.
*The client treats the index as a position up to this duplication.*
Index 0 is exact, because index 0 never names a node that the tree lacks.

A second check makes every position exact.
In a copy position, some step with index bit 1 has a branch hash that equals the running hash, or two named inputs collide.
A list that does not set the mutation flag has no such step at a real position (`merkleMutated_iff`).
`checkBlock` rejects a block whose list sets the flag.
So a client can reject a branch with such a step.

`TraverseAndExtract` has a related test for a partial Merkle tree, and it is not the same test (C5, lines 119 to 128).
It rejects equal children at each node that it expands, when the node has a right child.
That rejection does not depend on the side of the match.
It allows the copy of an odd level, where the node has no right child.
C12 tests the rejection (`pmt_malleability`).

**The root does not fix the depth.** A branch can be shorter or longer than the depth of the list.
Section 5.4 gives one alternative for each case.

**A digest does not say what its input is.** A transaction ID and an inner node are both double SHA-256 digests.
A transaction of 64 bytes has the form of the input of an inner node ([transaction lists with one Merkle root](../soundness/headers.md#transaction-lists-with-one-merkle-root)).

### 5.4 Soundness

The target `branch_sound` has these hypotheses:

- `ts` is a nonempty list of transactions, and `t` is a transaction.
- `merkleRootFromBranch t.txid branch index` is the root of `blockMerkleRoot ts`.
- The index is below 2^length.

It quantifies over every such list.
It does not say that a list with that root exists, or that Core accepts a block with it.
Its conclusion is one of four statements:

1. **Membership.** The branch has the depth of `ts`. `t` is the transaction of `ts` at the real position of the index.
2. **`BranchCollision`.** Two different byte strings have the same double SHA-256 digest. Each is an input of the tree over `ts` (`MerkleInput`) or an input of the fold. An input of the fold is the base serialization of `t`, or the 64 bytes of one of its steps.
3. **`EncodesInnerNode t ts`.** The branch is shorter than the depth. The base serialization of `t` is the 64 bytes of two nodes of one level of the tree over `ts`. The definition exists in `Block.Proofs.MerkleLeafList`.
4. **`LeafEncodesBranchStep`.** The branch is longer than the depth. Some transaction `u` of `ts` has a base serialization of 64 bytes. They are the two hashes of one step of the fold. The two hashes are the running hash and the branch hash, in the order of the index bit.

Statements 2, 3 and 4 name their byte strings among the inputs of the theorem.
A statement that some two byte strings collide holds for every hash with a fixed output length, so no target uses it.
The record proposes no hypothesis about SHA-256, and it does not assume that any of the three statements is false ([A4](../../SOUNDNESS.md#a4-idealisations)).

The argument for statements 3 and 4 compares the fold with the tree from the root down.
At each level the two 64-byte inputs are equal, or they collide.
If the branch ends first, the ID of `t` is the value of an inner node.
If the tree ends first, the ID of a leaf `u` is the digest of a step of the fold.
In each case the serialization of a transaction and a 64-byte node input have one digest.
They are equal, or they collide.

The two cases differ in which transaction has 64 bytes.
In statement 3 it is `t`, the transaction that the client holds.
In statement 4 it is `u`, a transaction of the list, which the client does not hold.

The target `branch_position_exact` adds the check of section 5.3.
Suppose that no step with index bit 1 has a branch hash that equals the running hash.
Then in statement 1 the index is below the length of `ts`.
The three other statements stay in the conclusion, `BranchCollision` among them.

The target `checkBlock_branch_sound` carries the result to a block.
Let `checkBlock` accept a block with the Merkle check, and let the fold give the `hashMerkleRoot` of its header.
Then the conclusion holds for the transaction list of the block.
`checkBlock_ok_merkle` gives the root and the clear mutation flag.

### 5.5 The client domain of transactions that are not 64 bytes

A client can test the transaction that it holds.
The target `branch_sound_of_length_ne_64` adds the hypothesis that the base serialization of `t` is not 64 bytes.
Statement 3 is then false, and the conclusion has statements 1, 2 and 4.

This hypothesis is a *client domain*.
It restricts the transactions for which the client accepts a branch.
It is not a consensus rule.
At the pin, no rule of Core rejects a transaction because it has 64 bytes ([the record of that reading](../soundness/headers.md#transaction-lists-with-one-merkle-root)).
DogeLib makes no claim about which transactions the mainnet chain holds.
A client with this domain refuses a branch for a real transaction of 64 bytes.

The domain does not remove statement 4.
There the 64 bytes belong to a transaction of the block, and the transaction of the client can have any length.
Three sources can remove it, and each is outside a single branch:

- The block, on which the client can test each transaction. A light client does not hold it.
- The depth of the list from an authenticated source. The header does not hold it.
- A second branch for the coinbase, with the same length.

The third source is the target `branch_depth_of_coinbase`.
Let `c` be a coinbase whose branch at index 0 folds to the same root.
Let the first transaction of `ts` be a coinbase `u`.
The target concludes one of four statements:

1. The branch of `c` has the depth of `ts`.
2. `BranchCollision` holds for `c` and its branch.
3. The branch is shorter, and `MerkleCoinbasePattern ts` holds. The serialization of `c` is the 64 bytes of two nodes of the tree. So two digests of inputs of the tree hold the start of a coinbase. That pattern fixes 296 bits of the two digests, as `CoinbaseAtInnerNode` does.
4. The branch is longer, and `CoinbaseEncodesBranchStep` holds. The serialization of `u` is the 64 bytes of one step of the fold of `c`. They are the running hash, then the branch hash.

Statement 4 is `LeafEncodesBranchStep` for the coinbase `u`, and `MerkleCoinbasePattern` does not cover it.
The running hash is the digest of an input of the fold.
The branch hash comes from the sender, and no hypothesis gives it a preimage or makes it a node of the tree.
`isCoinBase_encode_pattern` fixes bytes 4 to 40 of the serialization of `u`.
So the running hash ends with the byte 1 and 27 zero bytes, which are 224 bits of one digest.
The branch hash starts with 5 zero bytes and 4 bytes `0xff`, and the sender can choose those bytes.

Statements 3 and 4 are conditions on digests, not collisions, and the target keeps both as conclusions.

The client holds every hash of statement 4, so it can test it.
The corollary `branch_depth_of_coinbase_checked` adds one hypothesis.
No step of the fold of `c` has the coinbase pattern at bytes 4 to 40 of its 64 bytes.
Statement 4 is then false.
That test is a third obligation of a client that uses the corollary.

Suppose that statement 1 holds, and that a branch for `t` has the same length.
`branch_sound` then gives statement 1 or 2 of section 5.4 for `t`, because the two other statements need another length.

Whether this target is worth its stage is decision 11.

### 5.6 The partial Merkle tree

A later stage can specify `CPartialMerkleTree`: its codec, `TraverseAndBuild` and `ExtractMatches` (C5 and C6).
The proposed targets are two theorems about built trees, one about the empty tree and a reduction.
Core's builder can make a tree that Core's extractor rejects.
The builder has no test of equal children (C5, lines 78 to 94 and 134 to 146).
`pmt_malleability` builds a tree from twelve leaves and requires that `ExtractMatches` returns the null hash (C12).
So the completeness theorem needs a domain.

Both builder targets have the same preconditions on the input of the builder:

- The list of leaves is not empty. On an empty list, Core's constructor still starts the walk, and the walk reads a leaf at height 0 (C5, lines 61 to 64 and 134 to 146). C++ leaves that read undefined, so the empty list is outside the builder's domain.
- The number of leaves is at most 2^30, a conservative limit of the model. Up to that number, every language version that Core's build allows gives the mathematical width (C6, lines 66 to 68). Section 16.1 gives the amendment.
- The match mask has at least as many entries as the list has leaves. The builder reads one entry for each leaf and no other entry (C5, lines 81 and 82). A shorter mask makes it read past the end.

A definition that refuses an input outside these preconditions returns an adapter error.
That error is a result of the model, not a failure of Core's extractor.

Under the preconditions, each target names its own condition:

- `extractMatches_build`: let the number of leaves be at most `MAX_BLOCK_BASE_SIZE / 60`. Let no node that the walk expands have a right child that equals its left child. Then `ExtractMatches` of the built tree returns the root and the matched IDs with their positions.
- `extractMatches_build_rejects`: let the number of leaves be above `MAX_BLOCK_BASE_SIZE / 60` (C5, line 156). Or let some node that the walk expands have a right child that equals its left child (lines 119 to 125). Then `ExtractMatches` of the built tree fails.

The second target states its two conditions, and it is not the complement of the first.
A mask with more entries than leaves is an example.
The leaf `A` with the mask `[true, false]` gives the tree of the mask `[true]`, and `ExtractMatches` returns `A` at position 0.

An empty tree is a separate case, and no call of the builder gives it.
A tree with the count 0 comes from the default constructor or from the reader (C5, line 148, and C6, lines 89 to 98).
The target `extractMatches_empty` says that `ExtractMatches` fails on each tree with the count 0, at the count test (C5, lines 153 and 154).

The stage does not change the extractor to get a round trip on every list.
The definition returns a typed failure where Core returns the null hash.

The reduction `extractMatches_branch` says that each returned match has a branch of the tree height that folds to the returned root.
`branch_sound` then applies to each match.

`ExtractMatches` has tests that a single branch lacks:

- It fails on an empty tree, and on a count above `MAX_BLOCK_BASE_SIZE / 60` (C5, lines 153 to 157).
- It fails when the tree holds more hashes than the count, or fewer flag bits than hashes (lines 159 to 163).
- It fails when the walk needs a bit or a hash that the tree lacks (lines 97 to 109).
- It fails on equal children of an expanded node with a right child, as section 5.3 describes (lines 119 to 125).
- It fails unless the walk used every hash (lines 178 and 179).
- It fails unless the flag bits fill exactly the bytes that the used bits need (lines 175 and 176). The test compares the two numbers of bytes. So the unused bits of the last byte are padding, and the test accepts each value of them.

The sender chooses the count, so the tree height is the sender's claim.
The reduction does not change the alternatives of section 5.4.

## 6. Conclusion 3: the path is the chain that the client trusts

### 6.1 Why the first two conclusions do not give it

Conclusion 1 is about a path that the client supplied.
Every valid path above the anchor passes the same checks, on any branch of the block tree.
A party with enough hash power can make a path that passes them and that no node has on its active chain.
Conclusion 2 is about a root in a header.
The header checks never read a transaction, so they do not show that a block with that root exists or that Core accepts it.

So conclusion 3 is a set of assumptions, and DogeLib proves none of them:

- The anchor is a block of the chain that the client trusts, at the stated height.
- The path that the client holds is part of that chain. A node decides this by chain work among the headers that it knows, and by the validity of the blocks. DogeLib models neither decision.
- A block with the header's Merkle root exists, and the nodes that the client trusts accept it.

The record proposes no theorem with these assumptions as named hypotheses.
A consumer that needs one states its own model, as [CONTRIBUTING.md](../../CONTRIBUTING.md#proofs) requires for a network assumption.

### 6.2 Accumulated work

One part of conclusion 3 has an exact statement: the work of the path.
`IndexEntry.chainWork` is Core's `nChainWork`, and `addToBlockIndex` adds `blockProof` of each new header's `nBits` (C10, lines 150 to 163, and C11, line 2780).
The addition is modulo 2^256.
An anchor holds the chain work that the client supplies, and `WellFormed` does not constrain it ([chain work](../soundness/work.md#chain-work)).

The record proposes two targets in the setting of `process_linear`, after a successful call:

- `process_chainWork`: let `s` be the sum of `blockProof` of the first `i + 1` headers. The chain work of the entry at position `i` is the chain work of `tip` plus `s`, modulo 2^256.
- `process_chainWork_exact`: if the chain work of `tip` plus `s`, as a natural number, is below 2^256, the chain work is that number.

The hypothesis of the second target is the *no-overflow condition*.
The client can test it, because it can compute the sum without the reduction.
Without it, a path with more work can have a smaller `chainWork` value.
`blockProof` of a nonzero target is at most 2^255, so two headers can reach 2^256 in the model.
A target `blockProof_le_of_powLimit` can bound each term from the target check, as `validProofOfWorkTarget_iff` bounds the target.

The claim has two limits.
The chain work of `tip` comes from the client, so the sum is the work above the anchor plus a supplied number.
The difference of two entries of one path does not depend on that number, under the no-overflow condition.
The claim also compares nothing.
DogeLib does not model `pindexBestHeader` (C11, lines 2782 and 2783, and design record 0008, decision 8).
So no target says that a path has more work than another path, or than every other path.

## 7. What the conclusions do not give

The three conclusions together do not give these facts about the transaction:

- **Script validity.** No check runs a script. The inputs of the transaction can fail `verifyLegacySpend`.
- **An unspent output.** An output of the transaction can be spent in the same block or in a later block.
- **No conflicting spend.** Another transaction that spends the same coins can be in another block of the path, or of another path.
- **Valid amounts.** No check reads the coins that the inputs spend.
- **A valid block.** `checkBlock`, `contextualCheckBlockBody` and `connectBlock` do not run. The other transactions of the block are unknown.
- **The same view as a node.** A node rejects a header whose block it found invalid. The client's index has no such flag unless the client supplies it.

They also give no fact about the future: a node can replace the path by a path with more work.

## 8. Hypotheses and who can establish them

| Hypothesis | Conclusion | Who can establish it |
| --- | --- | --- |
| Each header is a decoded `BlockHeader` with its payload | 1 | The client, with `BlockHeader.read`. |
| The index is well formed | 1 | The client, with `checkWellFormed` (`checkWellFormed_iff`). |
| The index lacks every hash of the path, and the hashes differ | 1 | The client, by a lookup of each hash. |
| The headers link in order from `tip` | 1 | The client, by the hash of each header. |
| No entry of the index has a failure flag | 1 | The client, when it builds the index without one. |
| The adjusted time | 1 | The client's clock. No theorem says that it is the time of a node. |
| The checkpoint option, and the checkpoint entries in the index | 1 | The client's choice. A checkpoint counts only when the index holds its entry. |
| The anchor's hash is a block of the trusted chain at its height | 1, 3 | Authenticated information. For a table height of C13, the client can compare the hash with Core's table. |
| The entries of the view below the trusted hash | 1 | The client, by their hash links, apart from a collision of two named header encodings (section 4.3). |
| The anchor's chain work | 3 | Authenticated information. Nothing in a header commits to it. |
| The no-overflow condition | 3 | The client, by the sum as a natural number. |
| The index is below 2^length | 2 | The client. |
| No step with index bit 1 has a branch hash equal to the running hash | 2, for an exact position | The client. |
| The base serialization of the transaction is not 64 bytes | 2, against statement 3 | The client, on the transaction that it holds. |
| No transaction of the block encodes a step of the fold | 2, against statement 4 | Not the client alone. The block, an authenticated depth, or the coinbase branch of section 5.5 with its own alternatives. |
| No step of the fold of the coinbase has the coinbase pattern | 2, against statement 4 of section 5.5 | The client, on the coinbase branch that it holds. |
| No two named inputs collide | 1, 2 | Nobody. It is an assumption about SHA-256 for those inputs, and DogeLib does not make it. |
| A block with the root exists, and nodes accept it | 3 | An assumption about the miners of the path. |
| The path is part of the chain that nodes follow | 3 | An assumption. DogeLib models no chain selection. |

The compiled code that runs the checks is a further boundary, as for every use of DogeLib ([gap B](../../SOUNDNESS.md#gap-b-does-the-code-that-runs-match-the-definitions)).

## 9. Relation to the block-validity spine

A separate lane proves part 1 of the block-validity spine.
Its targets are a characterization of `validateBlock` and a theorem for each input of an accepted `connectBlock`.
That theorem says that the input spent a present coin, and that a coinbase coin was mature.
It also says that the amounts suffice and that `verifyLegacySpend` accepted the input.
No stage of this record before stage 8 uses those targets or imports their modules.

Stage 8 links inclusion to them, for a party that validates blocks and serves light clients.
Let `validateBlock` accept a block, and let a branch for `t` fold to the root of its header.
`checkBlock_branch_sound` then gives membership of `t` in the block, apart from its alternatives.
The spine's theorem then gives its facts for each input of `t`.
The result is about a block that the party validated on a coin set that it supplied.
It gives a light client nothing by itself, because the client did not run `validateBlock`.

## 10. Theorem targets

Each target is a proposal.
A stage can change a name or split a target, and it states the change in its pull request.

| Target | Statement | Stage | Section |
| --- | --- | --- | --- |
| `merkleRootFromBranch_merkleBranch` | The fold of a real leaf along its built branch gives the root. | 1 | 5.2 |
| `merkleBranch_length` | A built branch has the depth of the list. | 1 | 5.2 |
| `merkleRootFromBranch_index_mod` | Two indexes that agree modulo 2^length give one result. | 1 | 5.3 |
| `checkMerkleBranch_eq_merkleRootFromBranch` | The AuxPoW fold equals the fold for an index from 0 to 2^31 − 1. | 1 | 5.1 |
| `merkleRootFromBranch_duplicate` | The example of `[A, B, C]`: the branch of position 2 folds to the root with index 3. | 1 | 5.3 |
| `branch_sound` | Membership, `BranchCollision`, `EncodesInnerNode` or `LeafEncodesBranchStep`. | 2 | 5.4 |
| `branch_position_exact` | With the check on equal hashes, the index is below the length of the list. | 2 | 5.4 |
| `branch_sound_of_length_ne_64` | For a transaction that is not 64 bytes, statement 3 is false. | 2 | 5.5 |
| `checkBlock_branch_sound` | `branch_sound` for the list of a block that `checkBlock` accepts. | 2 | 5.4 |
| `leafEncodesBranchStep_example` | Made transactions with statement 4, as `blockMerkleRoot_inner_transaction` has for statement 3. | 2 | 5.4 |
| `process_path_checked` | The checks of each header of a path, with its height. | 3 | 4.2 |
| `ancestorView_eq_or_collision` | Two views below one hash are equal, or two named header encodings collide. | 3 | 4.3 |
| `process_chainWork` | The chain work of a path entry, modulo 2^256. | 3 | 6.2 |
| `process_chainWork_exact` | The exact sum under the no-overflow condition. | 3 | 6.2 |
| `blockProof_le_of_powLimit` | A bound of one block proof from the target check. | 3 | 6.2 |
| `branch_depth_of_coinbase` | A coinbase branch has the depth of the list, or `BranchCollision`, `MerkleCoinbasePattern` or `CoinbaseEncodesBranchStep` holds. | 6 | 5.5 |
| `branch_depth_of_coinbase_checked` | With the client's test of each step of the coinbase fold, `CoinbaseEncodesBranchStep` is false. | 6 | 5.5 |
| `extractMatches_build` | Under the builder's preconditions, a count within the bound and no equal children at an expanded node give the root and the matches. | 7 | 5.6 |
| `extractMatches_build_rejects` | Under the same preconditions, a count above the bound, or equal children at an expanded node, makes `ExtractMatches` fail. | 7 | 5.6 |
| `extractMatches_empty` | `ExtractMatches` fails on a tree with the count 0. | 7 | 5.6 |
| `extractMatches_branch` | Each returned match has a branch that folds to the returned root. | 7 | 5.6 |
| `validateBlock_branch_input` | The spine's facts for each input of an included transaction. | 8 | 9 |

No target needs an axiom beyond the three standard ones, a tactic that trusts compiled code, or a hypothesis about a hash.

## 11. Evidence plan

**Known answers.** Stage 1 takes expected roots and branches from sources other than DogeLib.
C12 gives the rule of `merkle_test`: for each size from 1 to 16, each branch folds to the root.
An independent Python computation gives the branch of a transaction of a committed mainnet block.
The committed rule-change blocks are a source of such blocks ([fixtures](../../tests/block/mainnet-blocks/README.md)).

**Core comparison.** Stage 4 adds oracle operations for the builder and the fold, and the harness calls Core's `ComputeMerkleBranch` and `ComputeMerkleRootFromBranch`.
The cases include each mutation of section 5.3.
They are an index with high bits, a copy position, a branch that is too short and a branch that is too long.
The 64-byte cases use made transactions, as the known answer `merkleInnerTransaction` does.
The comparison is finite evidence, not a theorem about Core.

**Node output.** Stage 5 takes a `gettxoutproof` result for one transaction from a node that runs the pin.
The fixture records the node version, the block hash and the command.
A Python script reads the partial Merkle tree and derives the single branch without DogeLib code.

## 12. Stages and exit conditions

Each stage is one lane unless it says otherwise.
The sizes are estimates from the existing modules, and stage 2 and stage 7 can each need a second lane.
Stage 8 is the only stage that needs part 1 of the block-validity spine.
Stages 1 to 7 import nothing of it and can start before it merges.

### Stage 1: branch definitions

Size: small, about 400 lines of Lean. Needs: nothing outside `main`.

The stage adds `DogeLib.Block.MerkleBranch` and its proof module, with the stage 1 targets of section 10.
It exits when:

1. The targets are proved, and `lake exe check-decls` passes.
2. `lake test` has the known answers of section 11, each with its provenance.
3. SOURCES.md has the lines of C4, and COVERAGE.md and `docs/soundness/headers.md` have the two operations.

### Stage 2: branch soundness

Size: medium to large, about the 960 lines of `MerkleLeafList.lean`. Needs: stage 1.

The stage proves the stage 2 targets in the proof library.
It exits when:

1. The targets are proved with the statements of section 5.4, or the pull request states each change of a statement.
2. Each alternative has a definition that names its inputs. Its doc comment says that DogeLib does not assume it false.
3. `lake test` has made transactions for statements 3 and 4.
4. `docs/soundness/headers.md` states the two client obligations of section 5.3 and the client domain of section 5.5.

### Stage 3: the header path and its work

Size: medium, about 600 lines of Lean. Needs: nothing outside `main`. It can run beside stages 1 and 2.

The stage proves the stage 3 targets.
It exits when:

1. The targets are proved.
2. `lake test` runs one mainnet path above an anchor from the committed full headers. It checks the chain work against a Python sum.
3. `docs/soundness/headers.md` and `docs/soundness/work.md` state the limits of sections 4.2, 4.3 and 6.2.

### Stage 4: oracle and Core comparison

Size: medium, mostly harness and scripts. Needs: stage 1 and a build of the Core harness.

The stage adds the operations and the comparison of section 11.
It exits when:

1. The oracle and the harness agree on the committed cases and on generated cases with a recorded seed.
2. The comparator fails on a planted fault of each operation.
3. AGENTS.md and `scripts/release_gates.json` have the gate, and CI runs it.

### Stage 5: the downstream example and the client document

Size: small to medium. Needs: stages 2 and 3.

The stage extends `tests/downstream` with a second library.
It holds one mainnet transaction, its branch, its header and a header path above an anchor, from committed fixtures.
It has three theorems, and each cites one target with its hypotheses:

- The header checks of the path, from `process_path_checked`.
- Membership of the transaction with the alternatives of section 5.5, from `branch_sound_of_length_ne_64`. The membership is conditional on a list with that root.
- The exact accumulated work of the path, from `process_chainWork_exact`.

No theorem of the example states conclusion 3.
That the path is the chain that the client trusts stays an assumption, and the example says so in its module comment.
Its program runs the header path and the fold through the compiled code.
The example names no downstream project.

The stage also adds the client document of decision 19, with the table of section 8.
It exits when:

1. The package builds with warnings as errors in CI, as a consumer builds it.
2. The fixture has the node output and the independent derivation of section 11.
3. The document states what the conclusions do not give, with the list of section 7.

### Stage 6: the depth from a coinbase branch

Size: medium, about 400 lines of Lean. Needs: stage 2. Only with decision 11.

The stage proves `branch_depth_of_coinbase` and `branch_depth_of_coinbase_checked`.
It exits when:

1. Both targets are proved, with the four statements of section 5.5.
2. `lake test` has a made coinbase for statement 4, or the pull request says why it has none.
3. The client document says what the second branch adds, and states the client's test of the coinbase fold.

### Stage 7: the partial Merkle tree

Size: large, two lanes: the codec and the definitions, then the theorems and the comparison. Needs: stages 1 and 4. Only with decision 12.

The stage specifies `CPartialMerkleTree` and proves its four targets.
The builder has the preconditions of section 5.6, and an input outside them gets an adapter error, not a failure of Core.
It exits when:

1. The targets are proved.
2. The oracle and the harness agree on `ExtractMatches`, with the cases of Core's `pmt_tests.cpp` and mutations of each rejection.
3. The cases hold built trees that the extractor accepts and built trees that it rejects, `pmt_malleability` among them. One accepted case has a mask with more entries than leaves. The empty tree is a case of the reader, not of the builder.
4. The cases hold both forms of padding. The unused bits of the last flag byte are zero in one and set in the other. They also hold a tree with one flag byte too many.
5. SOURCES.md has the rows of C5, C6 and C7.

### Stage 8: inclusion in a validated block

Size: small after the spine. Needs: stage 2 and part 1 of the block-validity spine, merged.

The stage proves `validateBlock_branch_input`.
It is not scheduled before the spine's part 1 merges, and its statement waits for the spine's final statements.

### Gates

This record needs the writing check and its links.
Each Lean stage needs the build, the declaration check, `lake test` and the downstream consumer.
Stage 4 and stage 7 also need the Core comparison.
No stage changes a pin, a baseline definition or the trust policy.

## 13. Excluded

- Chain selection, reorganization, `pindexBestHeader` and any rule that compares two paths.
- Confirmations, finality and any probability of a replaced path.
- The serialization of the transactions in an AuxPoW payload (section 3.1).
- Any security claim about a rule of `CAuxPow::check`, beyond the text of [the AuxPoW check](../soundness/headers.md#the-auxpow-check).
- Bloom filters, `CBloomFilter` and the peer messages that set one.
- Compact blocks and the short transaction IDs of BIP 152.
- The witness Merkle root, which Core never checks on mainnet at the pin (design record 0010, section 2).
- A model of the network, of miners or of hash power.
- A hypothesis about SHA-256 or scrypt.
- Downstream and DogeOS properties.

## 14. Decisions

**Date:** 2026-12-09. **Decision maker:** Maintainer.
The maintainer adopted every proposal, as its status states:

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | Scope | Three separate conclusions. No combined predicate, and no definition named for confirmations, finality or the best chain. | One theorem that joins the three under named network hypotheses. | Adopted (2026-12-09) |
| 2 | Header checks | Conclusion 1 reuses `processNewBlockHeaders` and `process_linear` on an index with an anchor. No new header rule. | A separate light-client header check. | Adopted (2026-12-09) |
| 3 | Known headers | The claim covers only headers that the call added. `process_path_checked` requires that the index lacks each hash. | A new step that checks a known header again. | Adopted (2026-12-09) |
| 4 | Anchor | The anchor of design record 0008. The trusted fact is one hash at one height, with its chain work. `ancestorView_eq_or_collision` covers the entries below it. | An index that reaches the genesis block. | Adopted (2026-12-09) |
| 5 | Checkpoints | A checkpoint counts only when the index holds its entry. The documents state what the claim lacks above an anchor without one. | A rule that compares the anchor with the table. | Adopted (2026-12-09) |
| 6 | Branch form | The single branch of `ComputeMerkleRootFromBranch` first, with `ComputeMerkleBranch` as its builder. | The partial Merkle tree first, because Core serves it. | Adopted (2026-12-09) |
| 7 | Client obligation: the index | The client checks that the index is below 2^length. `branch_sound` has that hypothesis, because Core's fold ignores the higher bits. | A fold that rejects such an index, which is not Core's function. | Adopted (2026-12-09) |
| 8 | Client obligation: the position | The client treats an index as a position only up to odd duplication, except for index 0. For an exact position, the client also rejects a step with index bit 1 whose branch hash equals the running hash (`branch_position_exact`). | No statement about positions. | Adopted (2026-12-09) |
| 9 | Alternatives | `branch_sound` concludes membership, `BranchCollision`, `EncodesInnerNode` or `LeafEncodesBranchStep`. Each alternative names its inputs. | A hypothesis that double SHA-256 has no collision. | Adopted (2026-12-09) |
| 10 | Client domain | A transaction that is not 64 bytes removes statement 3 alone. The documents call it a client domain, not a consensus rule, and say that statement 4 stays. | No such theorem. | Adopted (2026-12-09) |
| 11 | Depth | Stage 6: a coinbase branch of the same length fixes the depth, apart from `BranchCollision`, `MerkleCoinbasePattern` and `CoinbaseEncodesBranchStep`. The client can test the last one on its coinbase branch. | Leave statement 4 as a conclusion, with no second theorem. | Adopted (2026-12-09) |
| 12 | Partial Merkle tree | Stage 7: specify `ExtractMatches` with its failures, and the builder with the preconditions of section 5.6. State the accepted and the rejected built trees by explicit conditions, and reduce each match to a single branch. | Exclude the partial Merkle tree. | Adopted (2026-12-09) |
| 13 | Work | `process_chainWork` modulo 2^256, and `process_chainWork_exact` with the no-overflow condition. No best header and no rule of comparison. | Specify `pindexBestHeader`, option W3 of design record 0008. | Adopted (2026-12-09) |
| 14 | Hash policy | No hypothesis about SHA-256 or scrypt. Every alternative is a conclusion that is local to the inputs. | Not applicable: the rule of [A4](../../SOUNDNESS.md#a4-idealisations) already binds. The row records that it applies here. | Adopted (2026-12-09) |
| 15 | Networks | The targets hold for every network where the existing theorems do. The fixtures and the example use mainnet. | Mainnet alone. | Adopted (2026-12-09) |
| 16 | Oracle and comparison | Stage 4: additive oracle operations for the builder and the fold, each against Core's function in the harness. Stage 7 adds `ExtractMatches`. | Known answers alone, with no Core comparison. | Adopted (2026-12-09) |
| 17 | Downstream example | Stage 5: a second library of `tests/downstream`, with fixtures from a node at the pin and an independent derivation. | An example in `tests/` of the root package. | Adopted (2026-12-09) |
| 18 | Block-validity spine | Stage 8 alone needs part 1 of the spine. It is not scheduled before that part merges. | Wait for the spine before stage 1. | Adopted (2026-12-09) |
| 19 | Client document | A section of [docs/consuming.md](../consuming.md) with the three conclusions and the table of section 8. | A new file `docs/light-client.md`. | Adopted (2026-12-09) |

Decisions 7 and 8 state obligations of a client, not rules of DogeLib, and decision 11 adds a third for its corollary.
A client that skips one of them is outside the hypotheses of the targets.

## 15. Remaining risks

| Risk | Mitigation |
| --- | --- |
| A reader takes conclusions 1 and 2 as a proof that a payment is final. | Sections 1, 6 and 7, decision 1, and the client document of stage 5. No definition has a name that suggests it. |
| A client uses the index as a position without the two checks. | Decisions 7 and 8, the table of section 8, and the known answer of `[A, B, C]`. |
| A reader takes the client domain of 64 bytes as a consensus rule, or as a complete defence. | Section 5.5 states both limits, and stage 2 has made transactions for statement 4. |
| A statement of section 5.4 does not hold as written. | The statements are proposals from an argument, not from a proof. Stage 2 states each change in its pull request. |
| A supplied anchor is wrong, and every check passes. | Section 4.3 and the table of section 8 state the anchor as authenticated information. |
| The exact work claim is read as a comparison of chains. | Section 6.2 states that no target compares two paths. |
| An alternative of `branch_sound` holds for every input, so the theorem says nothing. | Each alternative is local to the inputs. Stage 2 proves each one false on a small example, as `not_merkleCollision_singleton` does. |
| A single branch is not the form that Core serves, so the comparison tests a function with no production caller. | Section 3.2 states it. Stage 7 covers the partial Merkle tree, and stage 5 derives the branch from `gettxoutproof`. |
| A stage discloses a difference that needs a private report first. | [SECURITY.md](../../SECURITY.md) takes precedence, and the lane stops and reports privately. |

There is no pin change, trust-policy exception, Lean change or fixture change in this record.
Stage 4 and stage 7 add oracle operations under the 0.x policy.
Adoption of the record does not establish any proposed theorem, and it does not authorize the merge of a later lane.

## 16. Amendments

### 16.1 The builder's bound on the number of leaves

**Date:** 2026-12-10. **Decision maker:** Maintainer.
Section 5.6 first gave the builder the precondition that the number of leaves is below 2^32, because the count is an `unsigned int` (C6, line 54).
The amended precondition is that the number of leaves is at most 2^30.
The builder returns the adapter error `tooManyLeaves` above it.

The bound is a conservative limit of the model.
It is the number up to which every language version that Core's build allows gives the mathematical width.
It is not the limit of Core's defined behaviour.

`CalcTreeWidth` computes `(nTransactions + (1 << height) - 1) >> height` (C6, lines 66 to 68).
The sum is in 32-bit unsigned arithmetic, and `1 << height` is a shift of an `int`.
The constructor reads the width at each height from 0 until a width is at most 1 (C5, lines 140 to 142).
Core's `configure.ac` allows C++11, C++14 and C++17 (lines 60 to 82).

- **At most 2^30 leaves.** The loop reads heights up to 30. No sum reaches 2^32, and no shift reaches the sign bit. The width is the mathematical width in each language version.
- **From 2^30 + 1 to 2^31 leaves.** The loop reads the height 31 and the shift `1 << 31`. The first wording of C++11 leaves that shift undefined. The corrected rule of [CWG 1457](https://cplusplus.github.io/CWG/issues/1457.html), which C++14 and later contain, defines it through the unsigned type. A build under that rule gives the mathematical width.
- **Above 2^31 leaves.** The sum wraps modulo 2^32 at some height. Core's width is then not the mathematical width, and the loop stops at another height.

A probe of the expression of `CalcTreeWidth` gave these values with GCC in C++11 mode and in C++17 mode, and with Clang in C++17 mode.
Each build had the sanitizer of undefined behaviour, which reported nothing.
The probe computes the width and the height only, and it holds no list of that size:

| Count | Height of the loop | Core's width at that height | Mathematical width at that height |
| ---: | ---: | ---: | ---: |
| 2^30 | 30 | 1 | 1 |
| 2^30 + 1 | 31 | 1 | 1 |
| 2^31 | 31 | 1 | 1 |
| 2^31 + 1 | 31 | 0 | 2 |
| 2^32 − 1 | 1 | 0 | 2^31 |

So the model refuses some inputs for which Core has a defined result on a supported build.
They are the counts from 2^30 + 1 to 2^31 under the corrected rule.
The limit keeps the model independent of the language version, and it uses natural-number arithmetic.
A later decision of the maintainer can raise it to 2^31 with that reading of the shift.

No valid block reaches the bound.
`ExtractMatches` rejects a count above `MAX_BLOCK_BASE_SIZE / 60`, which is 16,666, before its own height loop (C5, lines 156, 157 and 165 to 167).
So the extractor needs no such precondition, and both builder targets of section 5.6 keep their conditions on 16,666 leaves.

The amendment narrows the domain of the builder targets `extractMatches_build` and `extractMatches_build_rejects`.
It changes no other target.
