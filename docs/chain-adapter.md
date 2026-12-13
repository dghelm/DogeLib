# `validateChain` and the adapter of `block.validate`

Two Lean definitions derive the context of a block in a chain.
`validateChain` (in `DogeLib.Block.ValidateChain`) derives it from a block index.
The adapter of `block.validate` (in `DogeLib.Block.Exports.Validate`) derives it from the chain view of a run.
`adapterRun_eq_validateChain` (in `DogeLib.Block.Exports.Proofs.ChainAdapter`) relates the two for a run from the genesis block with `check_pow` true.
`validateChain` then accepts the blocks that the adapter accepted, with the same tip and coin set ([SOUNDNESS](soundness/blocks.md#the-adapter-of-blockvalidate-and-validatechain)).
`adapterRun_states_eq_bounded` (in `DogeLib.Block.Exports.Proofs.ChainAdapterStates`) relates the version-bits states of the two on such a run.
The made views below also compare chains that no such run reaches: views with signals, and views above an anchor.

The test program `chain-adapter-compare` runs both on the same input and compares what they derive.
Its source is `tests/ChainAdapter.lean`.
The program gives finite evidence about the inputs that it reads.
It came before the theorem, and it still tests what the theorem does not state: the states of the made views and the fields of the contexts.
It does not run Dogecoin Core.

## Commands

```bash
lake build --wfail chain-adapter-compare
python3 -I scripts/fetch_release_blocks.py --range genesis-10000
.lake/build/bin/chain-adapter-compare all build/mainnet-blocks/genesis-10000/blocks.bin 100
```

The last argument is the last height of the block comparison.
The program ends with status 1 when a check fails.

| Arguments | What runs |
| --- | --- |
| `blocks BLOCKS_BIN LAST` | The block comparison from height 0 to `LAST` |
| `views` | The made views |
| `all BLOCKS_BIN LAST` | Both |
| `time chain BLOCKS_BIN LAST` | `validateChainStep` alone on the blocks, with its time in milliseconds |
| `time adapter BLOCKS_BIN LAST` | `validateStep` alone on the blocks, with its time in milliseconds |

## The block comparison

The program reads mainnet blocks from height 0.
For each block it runs `validateChainStep` on a `ChainState` and `validateStep` on a `ValidateRun`.
Both paths get the same bytes, the read mode `allowWitness`, `fCheckPOW` and `fCheckMerkleRoot` true, and `coreVerifier`.
The adjusted time is 2,000,000,000 for every block, and checkpoints are disabled.
The adapter side gets a hook that writes the context of its `validateBlock` call.

After each block, these values must be equal on the two sides:

- The verdict, the height and the tip.
- The states of CSV and SegWit: `versionBitsStateBounded` and the states of `runStates`.
- The context fields `adjustedTime`, `lastCheckpointHeight`, `csvActive`, `segwitActive` and `bip34Ancestor`.
- The coin changes of the block, in order, as their tagged records. The digest of the block record must be the digest of the same list.
- The coin set after the block, entry by entry.

Some of these comparisons cannot fail on blocks of low height.
Both sides get one constant adjusted time, and checkpoints are disabled, so the checkpoint height is `none` on both.
Below height 1,034,383 the BIP34 ancestor is `none`, and below the first boundary both flags are false and both states are `DEFINED`.
On such blocks seven comparisons can fail.
They are the verdict, the height, the tip, the view relation, the coin changes, the digest and the coin set.

Two context fields differ by design.
The program counts the blocks on which they are equal, and does not fail on them:

- **The view.** `chainContext` gives `ancestorView`, which has at most 241 entries. The adapter gives every entry of the run. The program requires that the adapter's view is `ancestorChain` of the index, and that `ancestorView` is a prefix of it. `ancestorView_congr_chain` shows that `contextualCheckBlockHeader` gives one result on both.
- **The median time past.** `chainContext` gives that of the predecessor. The adapter gives that of the aligned boundary, or 0 below the first period. `contextualCheckBlockBody` reads the field only with an active CSV state.

A block that either path does not accept ends the comparison with a failure.

## The made views

No block of the fixture is in the CSV window, so the block comparison reaches one branch of the version-bits code.
The made views reach the others.
A made chain has periods of 10,080 blocks.
All blocks of a period have one time, which is then the median time past at its boundary.
Each period also has a count of blocks that signal CSV.
No made chain passes a header check: the cases test the derivation of the states alone.

The adapter side is `runStates` on a run with the made view.
The index side is `versionBitsStateBounded` on a made index, with the context of `chainContext`.
Where the full walk `versionBitsStateInIndex` has a value and no state is supplied, the two walks must give the same two states.
Two views above an anchor supply a state for CSV at a boundary.

Each case states the result of both sides.
A person derived each result from `thresholdStep`, from the walk of `csvWindowState` and from the errors of `viewStates`.
The comment of each case in the source gives the derivation.

`S` is the start time of CSV and `T` is its timeout.
A boundary is *in the gap* when its median time is from `S` to below `T`.

| Case | Adapter | Index |
| --- | --- | --- |
| Both boundaries below `S` | `defined` | `defined` |
| Two boundaries in the gap, no signal | `started` | `started` |
| The gap, 9,575 signals in the last period | `started` | `started` |
| The gap, 9,576 signals in the last period | `locked_in` | `locked_in` |
| The gap, one period after the lock-in | `active` | `active` |
| A boundary below `S` after a lock-in, then one in the gap | `started` | `started` |
| A boundary at `T`, no signal | `failed` | `failed` |
| A boundary at `T` after a lock-in | `failed` | `active` |
| The first boundary at `S` | Error `first_period` | `started` |
| A view from an anchor, without the median input of its boundary | Error `short_boundary_window` | Error `versionBitsBelowAnchor` |
| A view from an anchor above the base of the walk | Request error | Error `versionBitsBelowAnchor` |
| A view from an anchor, with its boundary at `T` | `failed` | Error `versionBitsBelowAnchor` |
| The same view, with `STARTED` supplied at the boundary before | `failed` | `failed` |
| The same view, with `LOCKED_IN` supplied at the boundary before | `failed` | `active` |
| The cache entry after the first walk in the gap | Height 30,239, `started` | `started` |
| One more block after that walk: a cache hit | `started` | `started` |
| A made cache entry with `locked_in` at the aligned boundary | `locked_in` | `started` |
| A cache entry of the boundary before, then 9,576 signals | `locked_in` | `locked_in` |

The cases show five differences between the two definitions:

- **A timeout after a lock-in.** The shortcut of the adapter reads the last boundary alone, and gives `FAILED`. The full walk gives `ACTIVE`. `versionBits_shortcut` needs a chain in which no period has a signal. A mainnet header that passes `checkBlockHeader` does not signal (`versionBitsCondition_false_of_checkBlockHeader`). `acceptBlockHeader` checks every header for both values of `fCheckPOW`, so no chain that `validateChain` accepts from the genesis block reaches this case. The adapter can reach it without `validateChain`: by a made `chain` argument with versions, or with `check_pow` false, where `validateBlock` does not call `checkBlockHeader`. The guide of the oracle states the shortcut without a condition ([docs/oracle.md](oracle.md)). So the case is a possible difference between the oracle and Dogecoin Core, whose walk can give `ACTIVE` there. Issue #288 tracks it. No one ran the Core harness on such a request.
- **The first period.** With the first boundary in the gap, from `S` to below `T`, the adapter gives the error `first_period`. The full walk has a state. At or after `T` the shortcut gives `FAILED`.
- **A view above an anchor.** The adapter gives the state of the shortcut from the boundary alone. `chainContext` walks back as Core does, and gives `versionBitsBelowAnchor` when the walk reads an entry that the index lacks. With a supplied state at a boundary of the index, it has a state. It does not check the supplied state: the last case supplies `LOCKED_IN` where the chain has `STARTED`, and the context is then active.
- **The cache.** A hit returns the cached state without a walk. A run writes an entry only after its own walk of that boundary. The case with a made entry shows that the hit does not check the entry.
- **An active state.** `runStates` gives `ACTIVE`, and `validateStep` then returns the error `outside_model` before its checks. `chainContext` gives a context with `csvActive` true.

## A recorded run

The run was at commit `76510b4` plus this program, with Lean `v4.36.0`, on a shared development machine at low priority.

`all` with the last height 100 passed.
Both paths accepted the 101 blocks, and every check of every block passed.
The 16 made views of that revision gave the derived results. The program has 18 views since `chainContext` takes the bounded walk.
The block comparison took about 1 second on one core.
The made views took about 42 seconds on four cores, most of it in the index side: each lookup in a `HeaderIndex` reads a list.

The reviewer ran the same command on four cores at low priority, while the machine had other work.
That run took 1 minute 56 seconds, and its greatest resident memory was 358 MB.
Expect about 2 minutes and 360 MB.

`blocks` with the last height 2,000 also passed, in about 95 seconds.
The final coin set has 4,162 coins.
The view lengths differ from height 242, and the two median times differ from height 1.

Each path alone, on one core:

| Last height | `validateChainStep` | `validateStep` | Greatest resident memory |
| --- | --- | --- | --- |
| 100 | 0.4 s | 0.3 s | 92 MB and 93 MB |
| 1,000 | 5.3 s | 2.6 s | 99 MB and 97 MB |
| 2,000 | 23.3 s | 7.9 s | 121 MB and 120 MB |

In that run, `chainContext` took the full walk `versionBitsStateInIndex`, which walks the index to height 0 for each block and each deployment.
Each step of a walk is a list lookup, so the time grew faster than the number of blocks.

`chainContext` takes the bounded walk `versionBitsStateBounded`.
With it, on the same machine under load, `time chain` to height 2,000 took 10.5 and 10.7 seconds on one core, with 123 MB.
The program with the full walk took 23.7 seconds in the same session.
These heights are below the first boundary at 10,079, where the bounded walk reads no entry.
So the figures say nothing about a chain past the CSV start time, where each block walks back to the base and no result is kept.

## What the program does not show

- The fixture ends at height 10,000, below the first boundary at 10,079. So no real block has an aligned boundary, and no real block is in the CSV window.
- The program compares accepted blocks. It does not compare the two paths on a block that one of them rejects.
- After a rejected block the two paths go on in different ways. `validateStep` records the rejection and reads the next block, and `validateChain` stops. The program does not test a list with a rejected block.
- On heights 0 to 2,000 five kinds of value are constant or `none` on both sides. They are the adjusted time, the checkpoint height, the two flags, the two states and the BIP34 ancestor. Their agreement there tests little.
- The made views test the version-bits states. They do not run `validateBlock`.
- Both paths call the same `validateBlock`, `checkBlockHeader` and `contextualCheckBlockHeader`. An error in one of these does not show.
