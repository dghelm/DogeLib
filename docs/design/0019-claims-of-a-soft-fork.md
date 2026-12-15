# The claims of a soft fork

**Status:** Adopted on 2026-12-16, with the decisions that section 8 records.
This record is frozen.
Implementation status belongs in ROADMAP.md and COVERAGE.md.

**Date:** 2026-12-15

**Companions:** [Design record 0007](0007-proposed-revisions.md), [0011](0011-mainnet-ranges.md), [0012](0012-relative-lock-time.md), [0017](0017-no-64-byte-transactions.md) and [0018](0018-auxpow-coinbase-branch-bound.md).

## 1. Purpose and boundary

A proposed revision rejects a block that the baseline accepts.
Does the reference software revision accept that block with every check on?
Did any past block have the property that the rule forbids?
Can a miner still construct a block after activation?

Each question needs its own evidence.
For example, a proof of strictness can use a made block with the proof of work check off.
That block alone answers none of the three questions.

This record proposes how to state and assess the claims of a consensus soft fork.
It covers one rule, a bundle of rules and the decision to apply them to a candidate block.
It proposes no change to consensus and establishes no result.
The [coverage of proposed revisions](../coverage/proposals.md) records what DogeLib implements.

## 2. Sources and terms

The *reference software revision* is Dogecoin Core at the [pin in SOURCES.md](../../SOURCES.md), commit `e0a1c157791544e818c901bd9341896965afbf9d`.
The *baseline* is the Lean specification of the selected behaviour at that pin.
A *proposed revision* names a different rule in Lean and the conditions for its activation.
Each proposal identifies its source text, the baseline checks it changes and which source decides each difference.

[Record 0007](0007-proposed-revisions.md) defines the compatibility classes.
[Record 0011](0011-mainnet-ranges.md), stage 6, adds the block level and the comparison on history.
Three records illustrate different kinds of evidence.

| Record | Example | Limit |
| --- | --- | --- |
| [0012](0012-relative-lock-time.md) | `RelativeLockTime` compares three rules with dormant code in Core | The harness forces the deployment state |
| [0017](0017-no-64-byte-transactions.md) | `No64ByteTransactions` has external size vectors and a theorem for a client of a Merkle branch | The vectors test transaction size alone |
| [0018](0018-auxpow-coinbase-branch-bound.md) | `AuxPowCoinbaseBranchBound` has a mined example, a patched build and counts on history | Each comparison covers its own inputs and checks |

The [worked examples](../in-practice.md) explain the evidence.
The [hypotheses of the theorems](../soundness/proposals.md) and the [recorded comparisons](../comparison-evidence.md) give the limits of each result.

## 3. Claims for one rule

Each claim names the operation, network, era, activation, flags, verifier, input domain and result.
The protocol context includes the predecessor, ancestor view and coin set wherever the check reads them.
A claim states who supplies each input and what establishes its preconditions.
It identifies each path, for example the header index and block validation.

A *proof* concerns the Lean definitions under the hypotheses of a theorem.
A *finite comparison* reports the results of named programs on specified inputs.
A *measurement* counts events or measures a quantity on a stated population.
An *argument* explains why a model or an assumption fits the intended use.
A claim outside the model stays open even if all four kinds of evidence exist for other claims.

### 3.1 What to record

The table gives a separate entry for each claim.
A proposal can report a gap, a counterexample or a reason why a claim does not apply.
An empty entry gives no assurance.

| Claim | Evidence to seek | What DogeLib has | What each revision must add |
| --- | --- | --- | --- |
| The rule has a precise meaning | Source argument and proof of the exact result | `BlockRevision` and examples such as `no64ByteTransactions_eq` | A total check and a characterization of success, failures and state effects on each path |
| A second implementation agrees | Finite comparison | The patched harness of record 0018 | An independent reading of the rule, a pinned build and cases for every changed path |
| Nothing changes before activation | Proof | `InactiveEq` and `validateBlockWithActive_inactive` | The inactive hypotheses for the rule and a proof that the activation decision supplies false |
| Acceptance only narrows | Proof | `RestrictsAcceptance` and `validateBlockWithActive_restricts` | The local hypotheses and preservation of the state that a baseline node sees |
| The restriction is strict | Proof | `StrictnessWitness` and block witnesses for the three revisions | A baseline success and an active rejection by this rule on one input |
| The rule can run and pass | Proof | `UseWitness` | An active success and a predicate that shows where the check ran |
| The premise holds at the pin | Finite comparison | The mined case of record 0018 | An unpatched acceptance with all relevant checks on and a rejection by the active rule |
| No past block changes in a stated range | Measurement and finite comparison | Counts for individual rules and `scripts/impact_run.py` | A public count, a check of completeness and a comparison with the revised verdicts |
| The rule prevents a stated outcome | Proof | Rule-specific consequences such as `relativeLock_enforced` | A property in the terms of the consumer and its residual assumptions |
| Validation stays within a bound | Proof of cost and separate measurements | Bounds on branch lengths for accepted headers | A cost model and bounds for every exit from the check |
| Old outputs remain spendable | Conditional proof or a narrower argument | A coin set and checks of supplied spends | A class of outputs and a construction of a spend for each member |
| Presigned transactions remain usable | Conditional proof or finite comparison | Validation of supplied transaction bytes in context | A class of fixed transactions, their dependencies and the conditions for inclusion |
| Block production stays possible | Conditional proof and finite examples | Use witnesses at particular contexts | A construction for every context in the claim and a statement of what the miner must supply |

### 3.2 The exact result and the soft fork

A characterization states both directions.
For example, `no64ByteTransactions_eq` gives the rejection at the first transaction of 64 bytes if the checks before connection pass.
In every other case it gives the embedded baseline result.
An exact statement can distinguish a change of error from a change of acceptance.

The [framework](../../DogeLib/Proposals/Framework/Compatibility.lean) calls a revision a `SoftFork` at one check when four obligations hold.
They quantify over the same domain.

| Obligation | Statement |
| --- | --- |
| Inactive equality | For every input the inactive result equals the entire baseline result under the declared embedding |
| Restriction | For either value of `active`, every input that the revision accepts, the baseline accepts |
| Strictness | For some input the baseline accepts and the active revision rejects |
| Use | For some input the active revision accepts and the rule runs |

The embedding must preserve successful results, individual errors and reasons outside the model.
An unsupported result gives no verdict.
It cannot serve as a rejection or as evidence of unchanged acceptance.
A rule that rejects everything when active can meet restriction and fail use.

At the block level the claim also names the state effects.
For example, [the block proofs](../../DogeLib/Proposals/Framework/Proofs/Block.lean) give the same `ConnectResult` under three conditions.
The revised spend check implies baseline acceptance under the flags of the two checks.
The flags agree on Pay to Script Hash.
After the contextual header check passes, the revised lock-time cutoff is at most the baseline cutoff.
Each revision must discharge those hypotheses or supply its own proof.

A revision that changes the representation needs a `LegacyProjection` of messages and states.
Let `M` map a message to what a baseline node receives and `P` map the state to what it sees.
The proposed target `step_projects` relates successful steps for every admissible state `s`, message `b` and successor `t`.

```text
revisedStep(s, b) = ok(t)  ⇒  baselineStep(P(s), M(b)) = ok(P(t))
```

The proof must justify the maps from the protocol and preserve the conditions for the next step.
The identity maps suffice when messages and state effects stay the same.
For a path, the initial states must correspond and each step must derive its context from the corresponding prefix.
Induction then gives the projected path.
[The connection theorem](../../DogeLib/Proposals/Framework/Proofs/Chain.lean) covers connection on supplied contexts under spend and flag hypotheses.
It does not derive the contexts or check the whole path.

### 3.3 The premise and the patched build

The premise concerns what the reference software revision accepts.
The [mined blocks of record 0018](../comparison-evidence.md#the-mined-auxpow-blocks) illustrate the distinction.
The Lean strictness witness has `fCheckPOW` false.

A separate mined block has a branch of 31 hashes.
The unpatched harness and baseline oracle accept it with `fCheckPOW` and `fCheckMerkleRoot` both true.
The active revision rejects by the rule.
The block with 30 hashes supplies a control.

The second comparison asks whether a patch implements the revision.
Record 0018 compares a patched harness with the proposal executable.
One project wrote both implementations, so the comparison has the label *shared authorship* here.
Their agreement on the four blocks leaves open an independent reading of the rule and the order of errors on multiple failures.

For an independent comparison, a second author implements the rule from its source text.
The report identifies shared code, authorship, the patch digest, build options and the commits of all programs.
It supplies the same bytes and context to each side.
The cases cover each side of the rule and activation boundaries, inactive controls, earlier failures and simultaneous failures.

Expected results come from the rule or independent vectors.
The report compares verdicts, state changes and the declared error mapping, with a separate entry for each discrepancy.
Neither a patch nor a forced deployment state supplies evidence of ordinary behaviour at the pin.

### 3.4 History

A future activation gives an easy zero on earlier blocks by inactive equality.
A different question asks what the rule would have changed had it applied to those blocks.
The report gives both the activation used and the range where the rule actually ran.

A public tool must read reproducible inputs such as block files.
Its manifest names the network, inclusive endpoints, block hashes, file digests, starting state, tool revision and exact command.
A field outside the block hash needs its own commitment to the input bytes.
The tool checks continuity and reports missing, duplicate, malformed and unsupported records separately.
A claim for a whole prefix requires every block in that prefix.

An independent count lists candidates by height, hash, position and cause.
A rule that reads spent scripts needs the coins at each spend, including outputs from earlier transactions of the block.
The count must reconstruct those coins or check them against a stated source.
A scan of transaction bytes alone cannot answer that question.

As in record 0011, the replay runs both checks on the historical state before each block.
Only the baseline advances that state.
The report gives totals, changed verdicts, differences in state and every exclusion.
It records the first difference with the bytes, context and reason.

For a necessary and sufficient candidate test, the two lists must agree in both directions on the supported domain.
A broader filter must account for each extra candidate.
A missing block or unknown verdict precludes a claim of zero changes across the range.
After the first difference the replay says nothing about the chain that miners would have built.

### 3.5 Benefit and cost

The proposed target `benefit` states what an active acceptance implies for a consumer.
It names the inputs that the consumer controls and any cryptographic hypotheses.
For example, `relativeLock_enforced` gives a lower bound on the age of a spent coin under its script, operand and block hypotheses.
The opcode constrains a sequence number and the sequence lock relates that number to the chain.
The age bound needs both rules.

A resource claim names the operation, its entry point, its input limits and the unit of work.
For example, `auxPowCoinbaseBranchBound_path_folds` assumes `LinearSetting` and success of the revised sequence.
At an active height the two branches of each auxiliary proof of work on that path have at most 60 hashes together.
The check can do work before it rejects a longer branch.

The proposed target `cost_bound` gives an upper bound for every input in the domain, including rejection and unsupported results.
An instrumented check counts operations such as bytes hashed or signature checks.
A proof must recover the original result when it discards the counts.
The bound includes work before the rule, repeated checks and activation work within the stated entry point.

A bound on memory needs a separate model of allocation and release.
Measurements of elapsed time identify the build, hardware, input corpus, repeat count and baseline.
The largest observation gives no upper bound on untested inputs.

### 3.6 Outputs, presigned transactions and block production

For these claims, fix the allowed ancestors and continuations, the available keys and data, and any time limit.
A construction must preserve the rights of the spender.
It cannot assume access to another signature or a secret that the baseline spend did not need.

| Proposed target | Quantifiers and conclusion |
| --- | --- |
| `output_spendable` | For every old output in the class with a feasible baseline spend, some active continuation spends it under the same assumptions |
| `presigned_usable` | For every feasible baseline package in the class, some active continuation includes the same signed bytes in dependency order within the stated time |
| `block_possible` | For every reachable predecessor in the domain, there is a candidate that passes all active checks under the stated production assumptions |

A spend with a different transaction can meet the first target and fail the second.
The second claim fixes the inputs, signatures and transactions on which later spends depend.
The proposal must specify whether it promises inclusion at the same height or allows a delay.
A count of unspent outputs describes one state.
No chain scan enumerates private presigned transactions.

A construction for `block_possible` gives the body, coinbase, commitments and header constraints.
It must show that the constraints leave room for a solution under the stated assumption about proof of work.
A construction of a template alone stops before that assumption.
An accepted block at one predecessor proves existence there alone.
A claim of continued production also needs the successor to satisfy the invariant for another step.

## 4. A bundle of rules

### 4.1 Composition and removal

The framework takes one `BlockRevision`.
For example, `relativeLockTime_softFork` gives three use predicates for one combined validator.
It makes no claim for arbitrary subsets of its rules.
This section proposes a composition theorem for independent tests with the identity projection.

Fix an ordered list of distinct rules, a common domain and one activation decision.
Let `x` hold the candidate and the entire protocol context before validation.
Let `B(x)` be the baseline result and `R(S,x)` the active result for a sublist `S`.
For each rule `i`, let `Q(i,x)` mean that its additional condition holds, with a true value outside its scope.
The condition may read intermediate values if the proof shows that they agree with the baseline values at that point.

The first target, `bundle_ok_iff`, is an obligation on the executable validator.
For every sublist, context and successful result `r`, it states the equivalence below.

```text
R(S,x) = ok(r)  ⇔  B(x) = ok(r) ∧ ∀ i ∈ S, Q(i,x)
```

The reverse implication prevents an extra rejection that no rule specifies.
The forward implication gives restriction with the same result.
It also gives each retained condition.
The empty list must return the entire embedded baseline result, as must any inactive bundle.

For `T` a sublist of `S`, `bundle_drop` takes success for `S` to success for `T` with the same result.
Each retained rule must keep its predicate, inputs and position relative to the others.
Its benefit transfers if the proof uses only baseline facts and conditions that remain in `T`.
A bound on cost must account for checks that an earlier rejection used to skip.
History counts, comparisons and arguments about deployment must name the exact selection of rules they cover.

For example, removal of the sequence lock removes a premise of the age bound in section 3.5.
Such a benefit belongs to the group.
A proposal must declare the dependency and restrict its claim to selections that contain the group.
If rules change one another's flags, state or interpretation of bytes, separate restriction proofs do not establish the equivalence.
Those rules need a proof for the combined operation, with projections where necessary.

### 4.2 Strictness and use of each rule

Two restrictions can each permit a block and together permit none.
For example, one test could require an even number of transactions and another an odd number.
A compatibility proof for a bundle needs more than the intersection law.

The target `bundle_use` requires a witness for each rule under the full active bundle `S`.
Let `Runs(S,i,x)` mean that the validator for `S` executes the test of rule `i` on input `x`.

```text
∀ i ∈ S, ∃ xᵢ r, R(S,xᵢ) = ok(r) ∧ Runs(S,i,xᵢ)
```

The block and context can differ from one rule to another.
For example, two rules can apply to disjoint sets of header versions.
Neither can run on the other's witness.
Where the scopes overlap, one accepted block on which every rule runs gives a stronger witness.
The comparison supplies a block for each rule with all validation checks on and a trace of the tests that ran.

Let `T` be a sublist of `S` that retains `i`.
On the witness for `i`, `bundle_drop` gives acceptance by `T` with the same result.
The target `runs_drop` states that on any success for `S`, `Runs(S,i,x)` implies `Runs(T,i,x)`.
Together the two targets give a `UseWitness` for each retained rule.

For each rule `i`, `bundle_strict_at` gives a baseline success that all other tests pass.
Every selection that contains `i` must reject that input by `i`.
The same input must pass after removal of `i` from that selection.
These witnesses and the per-rule use witnesses give strictness and use for every nonempty independent sublist.
A redundant rule may lack an isolated witness.
The bundle can still have a strictness witness, but the claim that each rule makes a distinct change stays open.

### 4.3 Order and joint activation

Each path declares the order of baseline checks and revised checks, with the iteration order of transactions and inputs.
For example, [`validateBlockWithActive`](../../DogeLib/Proposals/Framework/Block.lean) runs the header test after `checksBeforeConnect` and before the block transaction tests.
Connection follows those tests.
The [header index](../../DogeLib/Proposals/Framework/Header.lean) has its own entry conditions and can return an existing entry without a test.

The proposed target `first_failure` fixes the first failure in that order, its rule, reason, position and returned state.
An unsupported result stops the walk as such.
The target must cover any retry that determines the reported error.
Two orders can agree on acceptance and disagree on the first failure.
A comparison of reject reasons therefore needs inputs that fail multiple checks.

The target `joint_activation` gives each selected rule the same Boolean on every path for the same candidate and predecessor.
A rule can still have its own scope.
For example, a test of an input need not run on a coinbase.
The proof distinguishes a test outside its scope from a rule that activates late.

## 5. Activation

### 5.1 Where the decision belongs

[Record 0007](0007-proposed-revisions.md), decision 4, keeps `active : Bool` at the rule level.
Decision 11 deferred the version-bit condition.
The [baseline walk](../../DogeLib/Block/VersionBits.lean) models `GetStateFor` and `VersionBitsConditionChecker::Condition` at the pin (SOURCES.md, D102).
Its [theorem](../../DogeLib/Block/Proofs/VersionBits.lean) `versionBitsCondition_false_of_checkBlockHeader` applies to every deployment and every header that passes `checkBlockHeader .mainnet`.
Such a header cannot signal under that condition.
A proposal must justify its own signal predicate.

The proposed extension takes a deployment per network, without a default.
A fixed deployment uses [`Activation.isActive`](../../DogeLib/Proposals/Framework/Activation.lean) unchanged.
With no height it never activates.
With height `H` it applies exactly when the candidate height is at least `H`.
The [existing proofs](../../DogeLib/Proposals/Framework/Proofs/Activation.lean) include `Activation.isActive_iff` and `Activation.isActive_mono`.

A signalled deployment derives the Boolean from the candidate's predecessor chain.
The block wrapper must supply the history that a height alone cannot give.
The index wrapper must select that predecessor's branch before it calls the test.
Both pass the result to the existing rule level.
Missing history gives an explicit unsupported result unless a justified boundary state supplies the missing prefix.

### 5.2 Parameters of a signalled deployment

This first model uses height boundaries.
It makes no choice of a signal bit, threshold or schedule for a network.

| Parameter | Domain and meaning |
| --- | --- |
| `W` | Positive number of blocks per window |
| `K` | Integer from 1 to `W`, the minimum count in one window |
| `S`, `T` | Nonnegative multiples of `W` with `S < T`, the first eligible height and the timeout boundary |
| `D` | Positive number of whole windows from lock-in to activation |
| Timeout policy | Fail on a miss in the last eligible window unless the deployment explicitly forces lock-in |
| `signals` | A total predicate on the 80-byte `PureBlockHeader` of one ancestor for the deployment |

The [header index](../../DogeLib/Block/HeaderSequence.lean) stores that pure header in `IndexEntry.header`.
The block hash commits to those 80 bytes.
Both paths can therefore evaluate the same predicate.

A fractional threshold `p/q` with `0 < p ≤ q` gives `K = ⌈pW/q⌉` by exact arithmetic.
A signal counts at most once per block.
The predicate owns the version layout, including any mask, required pattern and signal bit.
It need not use the top bits of Bitcoin's BIP 9 layout.

A concrete instance must show how to set and clear the signal within the permitted version fields.
It must preserve other required fields and exhibit admissible examples of each choice.
The generic fold gives no evidence that a particular signal is possible on a chain.

### 5.3 The transition

Window `j` covers heights `[jW, (j+1)W)` from genesis at height zero.
Its state applies to every candidate in that window.
The first state is `Started` if `S = 0` and `Defined` otherwise.
Let `b = (j+1)W` and let `c` count signals in window `j`.
At height `b` the fold applies the first matching row for the old state, once.

| Old state | Condition | State from height `b` |
| --- | --- | --- |
| `Defined` | `b < S` | `Defined` |
| `Defined` | `b = S` | `Started` |
| `Started` | `c ≥ K` | `LockedIn(D)` |
| `Started` | `c < K` and `b < T` | `Started` |
| `Started` | `c < K` and `b = T` | `Failed` or `LockedIn(D)`, as the timeout policy specifies |
| `LockedIn(d)` | `d > 1` | `LockedIn(d-1)` |
| `LockedIn(1)` | Always | `Active` |
| `Active` or `Failed` | Always | The same state |

Only `Active` gives true.
In Lean, the fold requires well-formed parameters.
An executable refuses a malformed deployment before the fold and reports a configuration error.
That error gives no consensus verdict on a block.

The state invariant excludes a `Defined` window past the start and a `Started` window at or past timeout.
A threshold at `T` wins over timeout in this proposal.
The pin tests timeout first in `Started` (D102).
The proposed fold makes no equivalence claim about that walk.

Forced lock-in imposes no requirement to signal on an individual block.

For example, let `W = 4`, `K = 3`, `S = 4`, `T = 12` and `D = 1`.
Signals at heights 0 to 3 do not count.
Two signals at heights 4 to 7 leave the state at height 8 in `Started`.
Three signals at heights 8 to 11 give lock-in at 12 and activation at 16.
If a replacement branch has only two signals in that last window, the failure policy gives `Failed` at 12.
The forced policy still gives lock-in at 12.

### 5.4 Theorem targets

The targets below quantify over all well-formed parameters and contiguous predecessor chains from genesis.
A finite view needs a proof that its seed equals the fold of the omitted prefix, or that equality as an explicit hypothesis.
The seed includes the delay left at lock-in.
A view that starts inside a window also needs the position and signal count so far.

| Proposed target | Statement |
| --- | --- |
| `fixed_eq` | The fixed case returns exactly `Activation.isActive` for the network and candidate height |
| `state_prefix` | Equal parameters and equal completed windows give equal states, regardless of the candidate, local clock or other branches |
| `state_boundary` | The signalled state changes only at a multiple of `W` |
| `transition_unique` | For each reachable state just before boundary `b` and each window count `0 ≤ c ≤ W`, exactly one row of section 5.3 applies |
| `lock_in_delay` | Lock-in at `b` persists until `b + DW`, when activation begins on every extension that reaches that height |
| `terminal` | Every extension of a prefix in `Active` or `Failed` keeps that state |
| `replay_suffix` | Replay from the common prefix along a replacement suffix equals a fresh fold on the replacement branch |
| `activation_agrees` | For the same deployment and predecessor, the index and block paths supply the same decision at the successor height |

A cache must distinguish deployments and branches.
A proof for a cached implementation relates each reused entry to the fold at that ancestor.
A reorganization can replace the window that gave lock-in.
Monotonicity applies only along extensions of one branch.
A caller cannot reuse a state merely because two tips have the same height.

## 6. Stages and exit conditions

Each stage needs a separate scope decision before implementation.
The first application supplies a concrete rule or deployment for each addition to the framework.
A partial result keeps its domain and the open claims in [COVERAGE.md](../../COVERAGE.md).
A failed target calls for a counterexample or a report of the gap.

### Stage 1. One rule

The proposal identifies the baseline, the source of the rule and the protocol context for every path.
The exit conditions concern the Lean definitions.

1. A reviewer checks the definition and error order against the source independently of the proofs.
2. The kernel checks the exact result, inactive equality, restriction with state effects, strictness and use at the stated level.
3. The record gives the benefit theorem and its hypotheses, or identifies the unproved consequence.
4. Each claim about a path has the step and induction proofs of section 3.2.

### Stage 2. Implementations and history

The comparison and count tools must let a reader reproduce the reports without private inputs.

1. The unpatched build accepts the premise case and the active rule rejects it with the expected reason.
2. The patched comparison covers the cases of section 3.3 and states who interpreted the rule.
3. The public count and replay account for each height of the declared range and reconcile every candidate.
4. The self-tests detect a changed verdict, a wrong activation boundary, a missing block and a wrong initial state.

### Stage 3. Activation

The extension belongs in the proposal libraries.
The [import boundaries](../../ARCHITECTURE.md#proposed-revisions) and baseline oracle stay unchanged.

1. The kernel checks the targets of section 5.4 and the signal properties for the selected instance.
2. Independent vectors cover a network without a height, the fixed boundary and the first eligible window.
   They test both timeout policies and counts just below and at threshold.
3. The vectors include the example of section 5.3, a longer delay and a reorganization across activation.
4. A comparison checks both paths against the second implementation and detects a stale state from another branch.

### Stage 4. The bundle

The proposal fixes membership, dependencies, order and a single deployment.

1. The kernel checks the composition, removal, strictness and use claims for the declared selections, with the limits of section 4.
2. The kernel checks `first_failure` and `joint_activation` on each applicable path.
3. The comparison checks each rule's use witness under the full active bundle.
   It also checks isolated and simultaneous failures on both sides of activation.
4. The report repeats the historical comparison for the whole bundle and accounts for differences from the individual counts.

### Stage 5. Cost, spendability and production

These obligations apply to single rules and to the final selection.
They can proceed as soon as the corresponding validator exists.

1. Each resource claim has a unit, a domain, a proof of the bound and a separate report of measurements.
2. Each claim of preservation names its class of outputs or signed transactions and proves the corresponding target of section 3.6.
3. A production claim gives its construction, its invariant and the assumptions that the construction needs.
4. Where only an argument or examples exist, the report leaves the universal claim open.

### Stage 6. A proposed revision in a downstream package

[Record 0007](0007-proposed-revisions.md), section 4, weighed where proposals should live.
It chose separate libraries in the root package.
This stage keeps those libraries and lets another Lake package define and test its own revision.
The model for the test is [`tests/downstream`](../../tests/downstream/lakefile.toml), which consumes the specification from the working tree.

The [proposal executable](../../DogeLib/Proposals/Exports/Validate.lean) already has an entry point `runWith` that takes a list of `NamedRevision` values.
The [impact tool](../../scripts/impact_run.py) limits revision names to its own list.
The comparison and impact tools must accept the package's executable, revision and fixtures without edits to DogeLib.

1. A separate test package builds with warnings as errors against the working tree.
   It defines a rule, proves inactive equality and restriction, and supplies its own `NamedRevision`.
2. The package builds a proposal executable with `runWith`.
   On the same requests, it reproduces the baseline without activation and gives the expected active acceptance and rejection.
   The stock proposal executable refuses the package's revision name.
3. The Core comparison checks the premise against the unpatched pin with all relevant checks on.
   A separate comparison checks the active and inactive results against a patched build as in section 3.3.
4. The impact tools replay a short range and reconcile changed verdicts with the package's independent candidate list.
   The check detects a planted omission from a nonempty list.
5. CI runs the downstream test without any import from the package into DogeLib.
   The instructions show how to repeat the checks against a pinned release.

### Checks for all stages

At each stage the pull request records sources, coverage, trust assumptions and the affected checks under [CONTRIBUTING.md](../../CONTRIBUTING.md).
Changes to a public contract need the maintainer's decision.
The stages add no release gate by themselves.

## 7. Excluded

The validator judges a supplied candidate.
It has no model of message delivery, peer behaviour, propagation time, fork choice or the distribution of mining power.
A signal records a field in a header.
It cannot establish that a pool enforces the rule or will produce compatible blocks.
A production theorem cannot establish network liveness, convergence or the absence of a chain split.

Claims about propagation, mixed node versions, reorganizations around lock-in and convergence after activation need a model of concurrent nodes.
Model checking can test those claims on a bounded model, for example one written in TLA+.
The model assumes the Lean state machine of section 5 as the activation component of each node that implements the deployment.
Specific constructions, their network models and their drafts belong outside DogeLib in a separate package that pins a DogeLib release.

Relay and mining policy can affect which transactions reach a miner.
Wallet software, key custody and access to presigned transactions can affect which spends a user can make.
Consensus acceptance alone cannot establish any of those facts.
A deployment argument can cite separate operational evidence with its date and scope.

## 8. Decisions

**Date:** 2026-12-16. **Decision maker:** Maintainer.
The maintainer adopted each proposal as written.

| Number | Topic | Proposal | Alternative | Status |
| --- | --- | --- | --- | --- |
| 1 | Compatibility | Keep the four obligations of record 0007 and report each further claim separately | Define a stronger class for a block with all checks on | Adopted |
| 2 | Independence | Require separate authorship of the interpretation for a claim of independent agreement | Report only agreement between named builds | Adopted |
| 3 | History | Reconcile an independent reproducible count with a full replay of the stated range for a claim about changed verdicts | Limit the claim to a count of a property of the bytes | Adopted |
| 4 | Composition | Start with independent tests and the identity projection, with explicit groups for benefits that require several rules | Start with a particular group of dependent rules and prove its joint transition | Adopted |
| 5 | Activation | Add a height-based window fold beside fixed heights | Also model boundaries selected by median time past | Adopted |
| 6 | Timeout | Count the final window first and fail on a miss unless the deployment explicitly forces lock-in | Give timeout priority as in D102 | Adopted |
| 7 | Delay | Require at least one whole window after lock-in | Permit immediate activation at the boundary | Adopted |
| 8 | Spendability and production | State conditional targets by class and report uncovered cases | Require a construction for every reachable state before a proposal can advance | Adopted |

## 9. Remaining risks

Two implementations can share a mistaken interpretation or a harness that omits the same check.
A reviewer needs the source of the rule, the actual entry points and independently derived expected results.
A correct proof about supplied contexts can still concern states that no chain reaches.

A snapshot can omit a coin or the history that an activation needs.
A reproducible run can reproduce the same omission.
The report must identify which inputs a reader can reconstruct and which require trust.

A signal predicate can conflict with another use of the version field.
A joint rule can also remove the only spend or block that served as a witness for another rule.
These risks require evidence for the particular deployment and selection.
The generic theorems alone cannot settle them.

This record changes no pin, fixture format, baseline definition or agreed theorem statement.
It asks for no exception to the trust policy.
Adoption establishes no target theorem and does not authorize the merge of a later implementation.
