# Consuming DogeLib

This guide is for a project that checks its own Dogecoin code against DogeLib.
It says how to depend on a release, which library to import for each purpose, and what the project then trusts.
[`tests/downstream/`](../tests/downstream/) is a worked example, and CI builds it on every pull request.

A project can check its implementation in two ways:

- **In Lean**: import the specification and the theorems, and state its own theorems about them.
- **From any language**: send requests to the oracle `dogelib-oracle`, and compare its responses with the project's own results.

## Pin a release

DogeLib publishes releases as git tags, such as `v0.4.0`.
[docs/release-notes/](release-notes/) holds the notes of each release, with its breaking changes.
Pin the commit of a tag, not the tag name, so that the dependency cannot move:

```bash
git ls-remote https://github.com/dghelm/DogeLib.git 'refs/tags/v0.4.0^{}'
```

The output gives the commit of the tag.

In `lakefile.toml`, require DogeLib at that commit:

```toml
[[require]]
name = "DogeLib"
git = "https://github.com/dghelm/DogeLib.git"
rev = "<commit of the tag>"
```

In `lakefile.lean`, the same requirement is:

```lean
require DogeLib from git "https://github.com/dghelm/DogeLib.git" @ "<commit of the tag>"
```

Copy DogeLib's `lean-toolchain` at that commit into the project.
DogeLib builds only with the toolchain that it pins, and Lake builds a dependency with the toolchain of the project that requires it.
The root DogeLib package has no Lake dependencies, so the requirement adds no other package.
The separate package under `Refinement/` owns Aeneas and Mathlib, and a consumer does not require it.
The separate package under `CurveProofs/` requires Mathlib, and the requirement above does not fetch it either ([the optional package](#the-optional-package-curveproofs)).

Lake builds DogeLib from source on the first build of the project.
DogeLib publishes no build cache.

## Choose the library to import

DogeLib is several Lake libraries in one package.
[ARCHITECTURE.md](../ARCHITECTURE.md#lake-libraries) lists them and the import boundaries between them.
For a consumer, they have these uses:

| Library | Module names | Use |
| --- | --- | --- |
| `DogeLib` | `DogeLib.<Layer>.<Module>`, such as `DogeLib.Script.Verify` | The specification: the types and executable definitions. It imports no proof. |
| `Proofs` | `DogeLib.<Layer>.Proofs.<Module>`, such as `DogeLib.Script.Proofs.CoreVerifier` | The theorems about the specification |
| `Exports` | `DogeLib.Exports` and `DogeLib.<Layer>.Exports` | The IO adapter of the oracle. Do not import it. Run the executable `dogelib-oracle` instead. |
| `Proposals`, `ProposalProofs` | `DogeLib.Proposals` | Proposed revisions of the baseline and their theorems. No baseline library imports them, so import them only to reason about a proposed revision. |

Import the module that defines a declaration, or the root of its layer, such as `DogeLib.Script` or `DogeLib.Script.Proofs`.

DogeLib uses the Lean module system.
The files of `tests/downstream/` start with `module` and use `public import`, as DogeLib's own files do.
A proof that unfolds a DogeLib definition needs the definition's body to be exposed.
`multisigRecoveryScript_eq_core` in the example checks one such body.

### The optional package `CurveProofs`

`CurveProofs/` is a third Lake package in the repository, for the arithmetic of the signature verifier ([design record 0016](design/0016-verifier-arithmetic-proofs.md)).
It requires DogeLib from the working tree and Mathlib at the revision of `Refinement/`, and not Aeneas.
Its theorems state that the Lean arithmetic of `Ecdsa.verify` computes the group law of secp256k1, in Mathlib's group of the curve.
`Ecdsa.verify_iff` states when `Ecdsa.verify` accepts. R and S must be in range, and the key a point of the curve other than infinity. The equation of SEC 1 must hold in that group.

The theorems are not a proof of libsecp256k1's C code, and they add Mathlib's definitions of the curve to what a reader trusts.

The package is optional, and a build of the root package does not check it.
Build it in a DogeLib checkout of the pinned commit, after the root package:

```bash
lake build --wfail
lake -d CurveProofs exe cache get
lake -d CurveProofs build --wfail
lake exe check-decls --package CurveProofs
```

The second command downloads the Mathlib cache, about 7 GB on disk.
No package of the repository requires `CurveProofs` from outside it, so the repository has no example of that requirement.

## Check an implementation in Lean

A Lean project states its theorems with DogeLib's definitions and cites DogeLib's theorems.
[`tests/downstream/Consumer.lean`](../tests/downstream/Consumer.lean) has three examples:

- `multisigRecoveryScript_eq_core`: the builder `multisigRecoveryScript` gives the redeem script of a Core fixture. The kernel checks the equality by `decide`.
- `accepted_lowLockTime_ordinary`: a corollary of `multisigRecovery_sound_coreVerifier`. If `verifyLegacySpend` with `coreVerifier` accepts a spend of the template, and the lock time is below 1,000,000, the ordinary branch holds.
- `accepted_block_recovery_spend`: a corollary of `validateBlock_inputs_checked`. Take a block that `validateBlock` accepts with `coreVerifier`, whose hash is not the hash of the mainnet genesis block. Take an input of a transaction of it that is not a coinbase. If the input meets the premises of the template, one of the two branches of `multisigRecovery_sound_coreVerifier` holds. The caller supplies no hypothesis that the script check passed.

A project can also run the compiled specification on its own bytes.
[`tests/downstream/KnownAnswers.lean`](../tests/downstream/KnownAnswers.lean) decodes two Core-signed transactions and runs `verifyLegacySpend` with `coreVerifier`.
It compares each result with the verdict and the `ScriptError` name that Core recorded.

DogeLib's own proofs use no `native_decide`, as [CONTRIBUTING.md](../CONTRIBUTING.md#proofs) requires.
A consumer that uses it in its own proofs adds the trust in the compiler to its own claims.

## Check an implementation from another language

`dogelib-oracle` reads one JSON request per line of standard input.
It writes one JSON response per line of standard output.
[docs/oracle.md](oracle.md) defines the record format `dogelib-oracle/1` and each operation.
Build the oracle at the pinned commit, and send it the same input that the implementation gets:

```bash
lake build dogelib-oracle
jq -c 'select(.id == "recovery") | {id, op: "script.verify_legacy", tx_hex, input_index,
       prevout_script_hex: .script_pubkey_hex, flags, checker: "transaction"}' \
  tests/script/signed-spends/recovery.jsonl | .lake/build/bin/dogelib-oracle
# {"id":"recovery","ok":{"result":"accepted","script_error":"OK"}}
```

`script.verify_legacy` checks one input against a previous-output script that the caller supplies ([legacy Script verification](oracle.md#legacy-script-verification)).
It does not find that output in a coin set, and it does not derive the flags from a network or an activation state.
The caller supplies both.

A comparison with the oracle covers only the inputs that the project sends.

The comparison drivers of the repository can also run such an implementation as a *third program* next to the oracle and the Core harness.
The implementation declares the operations that it implements, and the driver compares each of its responses with both references.
[The third program](core-harness.md#the-third-program) gives the arguments, the drivers that have the mode, and the summary.
The campaigns `existing`, `generated` and `rejection` of `scripts/campaign.py` have the mode too ([campaigns](core-harness.md#campaigns)).
The summary of a campaign holds the messages of the third program's failures, so it stays private under `build/campaign/` with the saved candidates.
[The comparison with a third program](soundness/oracle-and-harness.md#the-comparison-with-a-third-program) says what a summary with the status `complete` does and does not show.

## Changes between releases

In 0.x releases, DogeLib can change a public name, a theorem statement, an oracle operation or a record shape.
The policy is in [AGENTS.md](../AGENTS.md#pull-requests) and [docs/oracle.md](oracle.md#format-stability):

- A change to the behavior or the record shape of an existing operation, or to a public contract, has `!` in its pull request title.
- Its commit ends with a `BREAKING CHANGE:` footer that says what consumers change.
- The release notes of the next release name it.
- The oracle format stays `dogelib-oracle/1` through 0.x, so the format name does not show such a change.

Each release supports one format implementation, with no aliases for older interfaces.
So use the oracle, the harness and the comparison tools of the pinned release.
Move to a new release on purpose: read its release notes, change the pin and run the project's checks again.

## What a consumer trusts

DogeLib's theorems are about its Lean definitions.
A consumer trusts that those definitions say what Dogecoin Core does, and that the code that runs matches them.
[SOUNDNESS.md](../SOUNDNESS.md#summary) names each trust gap and the uses that it applies to.
A Lean proof that imports DogeLib is the use **P**, and a program that runs the specification is **R**.
A comparison with the fixtures is **F**.
[COVERAGE.md](../COVERAGE.md#operations) gives the evidence and the unsupported cases of each operation.

These limits often matter to a consumer:

- **The verifier**: `coreVerifier` follows the steps of Core's `CPubKey::Verify`, and theorems cover each step except one. No theorem relates its point arithmetic to libsecp256k1's `secp256k1_ecmult`. The optional package `CurveProofs` proves the group law of the Lean side of that step. Source review and finite comparisons with Core support the agreement with Core ([the verifier](soundness/cryptography.md#secp256k1-public-key-parser-and-cores-verifier)).
- **Comparisons**: a comparison with Core covers only the inputs that it sent ([B4](../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).
- **Node policy**: DogeLib specifies consensus rules, not the relay and mining policy of a node. For example, the Script coverage lists relay policy as unsupported ([COVERAGE.md](../COVERAGE.md#operations)).
- **Protocol context**: an operation applies only in the mode, network and era that [SOURCES.md](../SOURCES.md) records for it ([A5](../SOUNDNESS.md#a5-protocol-context)).
- **The input domain**: a client that calls an operation outside its input domain gets a result that DogeLib does not describe ([D1](../SOUNDNESS.md#d1-misuse-by-a-client)).

## A light client

A *light client* holds block headers and no blocks.
For one transaction it gets a *Merkle branch*: the hashes that lead from the transaction ID to the Merkle root of a header.
[Design record 0015](design/0015-light-client-proofs.md) states what such a client can conclude from DogeLib.
It keeps three conclusions apart, because they rest on different hypotheses.
DogeLib has no combined predicate and no theorem that joins the three.

1. **The header checks passed.** `process_path_checked` takes a path of headers that link in order from an entry of the client's block index.
   After a successful call of `processNewBlockHeaders`, each header passed `checkBlockHeader` and the contextual check.
   Its entry is at the stated height.
   `checkBlockHeader` includes the proof of work with the AuxPoW payload ([a header path above an entry](soundness/headers.md#a-header-path-above-an-entry)).
2. **The branch commits to the transaction.** `branch_sound` takes a transaction whose fold along the branch gives the Merkle root of a transaction list.
   The transaction is then in that list at the position `realPosition`, or one of three named alternatives holds.
   `realPosition` takes the low bits of the index and follows each odd duplication of the tree, so it can differ from the index.
   `branch_sound_of_length_ne_64` removes one alternative for a transaction that is not 64 bytes ([Merkle branches](soundness/headers.md#merkle-branches)).
3. **The path is the chain that the client trusts.** No theorem gives this conclusion, because DogeLib models no chain selection.
   It stays a set of assumptions of the client.
   One part has an exact statement: `process_chainWork_exact` gives the chain work of a path entry, under the no-overflow condition ([chain work](soundness/work.md#chain-work)).
   That theorem compares no two paths.

### Who can establish each hypothesis

A client meets a hypothesis in one of three ways.
It runs a check, it brings authenticated information, or it makes an assumption.
The table gives each hypothesis of the three conclusions, as section 8 of the record lists them:

| Hypothesis | Conclusion | Who can establish it |
| --- | --- | --- |
| Each header is a decoded `BlockHeader` with its payload | 1 | The client, with `BlockHeader.read`. |
| The index is well formed | 1 | The client, with `checkWellFormed` (`checkWellFormed_iff`). |
| The index lacks every hash of the path, and the hashes differ | 1 | The client, by a lookup of each hash. |
| The headers link in order from `tip` | 1 | The client, by the hash of each header. |
| No entry of the index has a failure flag | 1 | The client, when it builds the index without one. |
| The adjusted time | 1 | The client's clock. No theorem says that it is the time of a node. |
| The checkpoint option, and the checkpoint entries in the index | 1 | The client's choice. A checkpoint counts only when the index holds its entry. |
| The anchor's hash is a block of the trusted chain at its height | 1, 3 | Authenticated information. For a height of Core's checkpoint table, the client can compare the hash with that table. |
| The entries of the view below the trusted hash | 1 | The client, by their hash links, apart from a collision of two named header encodings (`ancestorView_eq_or_collision`). |
| The anchor's chain work | 3 | Authenticated information. Nothing in a header commits to it. |
| The no-overflow condition | 3 | The client, by the sum as a natural number. |
| The index of the branch is below `2 ^ branch.length` | 2, for an exact position (`branch_position_exact`) | The client. |
| No step with index bit 1 has a branch hash equal to the running hash | 2, for an exact position (`branch_position_exact`) | The client. |
| The base serialization of the transaction is not 64 bytes | 2, against `EncodesInnerNode` | The client, on the transaction that it holds. |
| No transaction of the block encodes a step of the fold | 2, against `LeafEncodesBranchStep` | Not the client alone. It needs the block, an authenticated depth of the transaction list, or [a second branch for the coinbase](#a-second-branch-for-the-coinbase) with its own alternatives. |
| No step of the fold of the coinbase has the coinbase pattern | 2, against `CoinbaseEncodesBranchStep` (`branch_depth_of_coinbase_checked`) | The client, with `branchCoinbaseStep` on the coinbase branch that it holds. |
| No two named inputs collide | 1, 2 | Nobody. It is an assumption about SHA-256 for those inputs, and DogeLib does not make it. |
| A block with the root exists, and nodes accept it | 3 | An assumption about the miners of the path. |
| The path is part of the chain that nodes follow | 3 | An assumption. DogeLib models no chain selection. |

The compiled code that runs the checks is a further boundary, as for every use of DogeLib ([gap B](../SOUNDNESS.md#gap-b-does-the-code-that-runs-match-the-definitions)).

Two rows are obligations of a client that uses the index as a position.
They are hypotheses of `branch_position_exact` only.
`branch_sound` and `branch_sound_of_length_ne_64` do not have them, and they give the position `realPosition`, not the index.
`merkleRootFromBranch` never rejects, and it ignores the bits of the index above the length of the branch.
So such a client tests that the index is below `2 ^ branch.length`.
It also rejects a step with index bit 1 whose branch hash equals the running hash.

A client that skips one of the two tests is outside the hypotheses of `branch_position_exact`.
The index is then not shown to be the position of the transaction.

### A second branch for the coinbase

A single branch leaves the alternative `LeafEncodesBranchStep`, which the client cannot test.
There the branch is longer than the depth of the transaction list, and the root does not hold that depth.
A second branch gives the depth.
The client asks for the coinbase of the block with its branch, and it makes four checks:

- The transaction that it got is a coinbase: `Transaction.isCoinBase`.
- The fold of its ID along its branch with index 0 gives the same Merkle root.
- The two branches have the same length.
- `branchCoinbaseStep` is `false` on the fold of the coinbase.
  So no step of that fold has the pattern of a coinbase at bytes 4 to 40 of its 64 bytes.

`branch_sound_with_coinbase` states what the checks add.
It takes a transaction list with that root whose first transaction is a coinbase.
The transaction of the client is then in that list at the position `realPosition`, or one of three statements holds.
Two are a `BranchCollision`, of the fold of the transaction or of the fold of the coinbase.
The third is `MerkleCoinbasePattern`, with a coinbase branch that is shorter than the depth.

So the second branch removes `LeafEncodesBranchStep` from the conclusion.
It also removes `EncodesInnerNode` for the transaction, also when that transaction has 64 bytes.
It does not remove every alternative.
`MerkleCoinbasePattern` says that two digests of inputs of the tree hold the start of a coinbase, which fixes 296 bits of them.
It is a condition on the tree, and a client without the block cannot test it.
DogeLib does not assume it false.

The last check is the client's own obligation.
Without it the conclusion has a fourth statement, `CoinbaseEncodesBranchStep`: the coinbase of the block has the 64 bytes of one step of the fold.
The sender of the branch chooses one of the two hashes of that step.
A client that skips the check is outside the hypotheses of `branch_sound_with_coinbase`.
The two obligations for an exact position stay as they are ([soundness](soundness/headers.md#a-second-branch-for-the-coinbase)).
The example below has no coinbase branch.

### What the conclusions do not give

The three conclusions together do not give these facts about the transaction:

- **Script validity.** No check runs a script. The inputs of the transaction can fail `verifyLegacySpend`.
- **An unspent output.** An output of the transaction can be spent in the same block or in a later block.
- **No conflicting spend.** Another transaction that spends the same coins can be in another block of the path, or of another path.
- **Valid amounts.** No check reads the coins that the inputs spend.
- **A valid block.** `checkBlock`, `contextualCheckBlockBody` and `connectBlock` do not run. The other transactions of the block are unknown.
- **The same view as a node.** A node rejects a header whose block it found invalid. The client's index has no such flag unless the client supplies it.

They also give no fact about the future: a node can replace the path by a path with more work.
So DogeLib makes no claim about confirmations, finality or membership of the best chain.

### A client with a partial Merkle tree

Core gives a light client a partial Merkle tree, not a single branch: in the `merkleblock` message and in the result of `gettxoutproof`.
`PartialMerkleTree.extractMatches` specifies Core's `ExtractMatches`, which returns a root and the matched transaction IDs with their positions.
`extractMatches_branch` reduces each match to a single branch.
The match has a position below the count of the tree.
It also has a branch of the height of the tree that folds to the returned root.
So conclusion 2 applies to each match, with the alternatives of `branch_sound`.

A client has two more obligations with a tree:

- It compares the returned root with the Merkle root of a header that passed conclusion 1. The extractor compares the root with nothing.
- It treats the count of the tree as a claim of the sender. The height of the tree comes from that count, and no header holds it.

[The partial Merkle tree](soundness/headers.md#the-partial-merkle-tree) states the theorems and their limits.

### A party that validates blocks

Stage 8 of the record is for a party that validates blocks and holds a branch for one transaction.
`validateBlock_branch_input` takes a block that `validateBlock` accepted, and a branch for `t` that folds to the root of its header.
It concludes that `t` is a transaction of the block, apart from the alternatives of `branch_sound`.
For such a `t` that is not a coinbase, each input spent a present coin, and `verifyLegacySpend` accepted it.
`validateChain_branch_input` states the same for a block of an accepted chain.

The result is about a block that the party validated on a coin set that it supplied.
It gives a light client nothing by itself, because the client did not run `validateBlock`.
[A Merkle branch to a validated block](soundness/blocks.md#validateblock_branch_input-a-merkle-branch-to-a-validated-block) states the theorems and their limits.

### The example

The library `LightClient` of [`tests/downstream`](../tests/downstream/) is a worked example on mainnet data.
It holds one transaction of the block at height 1034383 and its Merkle branch.
It also holds a path of 27 full headers above an anchor at height 1034352.
The anchor is the trusted fact of the example, and the [fixture](../tests/block/mainnet-txoutproof/README.md) records its source.
That the path is the chain that a client trusts stays an assumption, and no theorem of the example states it.

The library has three theorems, and each cites one theorem of DogeLib with its hypotheses:

| Theorem of the example | Cites | Conclusion |
| --- | --- | --- |
| `examplePath_checked` | `process_path_checked` | 1 |
| `exampleTransaction_member` | `branch_sound_of_length_ne_64` | 2, conditional on a transaction list with the Merkle root of the header |
| `examplePath_work` | `process_chainWork_exact` | The exact work of the path, a part of 3 |

The facts that need a hash stay hypotheses of the three theorems.
They are the setting of the path, the success of `processNewBlockHeaders`, the fold of the branch and the no-overflow condition.
The kernel does not evaluate them, because a header check runs scrypt and the fold runs double SHA-256.
The program `light-client-known-answers` evaluates each of them on the data through the compiled code.
Its result is a compiled check of one input, not a Lean proof.

The branch comes from the result of `gettxoutproof` of a Dogecoin Core node.
`scripts/txoutproof_branch.py` derives it from the partial Merkle tree of that result, and compares it with the committed block, without DogeLib code.
It also writes the data module of the library, so the package builds without a network connection.

## The worked example

`tests/downstream/` is a separate Lake package that requires DogeLib from the working tree with `path = "../.."`.
A project that depends on a release uses the `git` requirement above instead.
The package has the library `Consumer` and the executable `consumer-known-answers`, both with `autoImplicit = false`.
It also has the library `LightClient` and the executable `light-client-known-answers` of the [light-client example](#the-example).
It imports only the specification and `Proofs`.

Build it after the root package, and run its program:

```bash
lake build --wfail
cd tests/downstream
lake build --wfail
lake exe consumer-known-answers
lake exe light-client-known-answers
```

The program prints `downstream known answers: 2 records, 0 failures` when both records give Core's results.
The second program prints `light-client known answers: a path of 27 headers and one Merkle branch, 0 failures`.
CI runs these steps in the `ci` / `lean` job.
A failure of the package can reveal an incompatible change to the public surface that it uses.
A changed fixture, the package's own code or the build environment can also make it fail, so find the cause first.
An intended change to that surface keeps the old declaration, statement or exposed body, or it updates the package and is marked breaking.
