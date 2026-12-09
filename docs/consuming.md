# Consuming DogeLib

This guide is for a project that checks its own Dogecoin code against DogeLib.
It says how to depend on a release, which library to import for each purpose, and what the project then trusts.
[`tests/downstream/`](../tests/downstream/) is a worked example, and CI builds it on every pull request.

A project can check its implementation in two ways:

- **In Lean**: import the specification and the theorems, and state its own theorems about them.
- **From any language**: send requests to the oracle `dogelib-oracle`, and compare its responses with the project's own results.

## Pin a release

DogeLib publishes releases as git tags, such as `v0.3.0`.
[docs/release-notes/](release-notes/) holds the notes of each release, with its breaking changes.
Pin the commit of a tag, not the tag name, so that the dependency cannot move:

```bash
git ls-remote https://github.com/dghelm/DogeLib.git 'refs/tags/v0.3.0^{}'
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

- **The verifier**: `coreVerifier` follows the steps of Core's `CPubKey::Verify`, and theorems cover each step except one. No theorem relates its point arithmetic to libsecp256k1's `secp256k1_ecmult`. Finite comparisons with Core support that step ([the verifier](soundness/cryptography.md#secp256k1-public-key-parser-and-cores-verifier)).
- **Comparisons**: a comparison with Core covers only the inputs that it sent ([B4](../SOUNDNESS.md#b4-the-oracle-and-foreign-boundaries)).
- **Node policy**: DogeLib specifies consensus rules, not the relay and mining policy of a node. For example, the Script coverage lists relay policy as unsupported ([COVERAGE.md](../COVERAGE.md#operations)).
- **Protocol context**: an operation applies only in the mode, network and era that [SOURCES.md](../SOURCES.md) records for it ([A5](../SOUNDNESS.md#a5-protocol-context)).
- **The input domain**: a client that calls an operation outside its input domain gets a result that DogeLib does not describe ([D1](../SOUNDNESS.md#d1-misuse-by-a-client)).

## The worked example

`tests/downstream/` is a separate Lake package that requires DogeLib from the working tree with `path = "../.."`.
A project that depends on a release uses the `git` requirement above instead.
The package has the library `Consumer` and the executable `consumer-known-answers`, both with `autoImplicit = false`.
It imports only the specification and `Proofs`.

Build it after the root package, and run its program:

```bash
lake build --wfail
cd tests/downstream
lake build --wfail
lake exe consumer-known-answers
```

The program prints `downstream known answers: 2 records, 0 failures` when both records give Core's results.
CI runs these steps in the `ci` / `lean` job.
A failure of the package can reveal an incompatible change to the public surface that it uses.
A changed fixture, the package's own code or the build environment can also make it fail, so find the cause first.
An intended change to that surface keeps the old declaration, statement or exposed body, or it updates the package and is marked breaking.
