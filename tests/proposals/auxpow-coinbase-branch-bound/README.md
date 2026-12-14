# Branch counts and candidate lists of `AuxPowCoinbaseBranchBound`

Each file `<NAME>.json` counts the lengths of the two Merkle branches of the AuxPoW headers of one set of mainnet headers.
It also lists the candidates of the proposed revision `AuxPowCoinbaseBranchBound` in that set.
[Design record 0018](../../../docs/design/0018-auxpow-coinbase-branch-bound.md), sections 10.3 and 10.4, defines the counts and the lists.

The *coinbase branch* of an AuxPoW connects its transaction to the Merkle root of its parent header.
The *chain branch* connects the hash of the block to the root in the script of that transaction.
The length of a branch is its number of hashes.
A *candidate* is a header whose coinbase branch has more than 30 hashes.

`scripts/auxpow_branch_counts.py` writes each file from the bytes of the headers.
It runs no DogeLib code, so a count is an expectation that no implementation under test produced.
The script states the fields of a file.

## The files

| File | Headers | With an AuxPoW | Longest coinbase branch | Longest chain branch | Candidates |
| --- | --- | ---: | --- | --- | ---: |
| `mainnet-auxpow-activation-full-headers.json` | The 21 headers of the fixture, heights 371,320 to 371,340 | 3 | 3 hashes, first at 371,337 | 3 hashes, first at 371,337 | 0 |
| `mainnet-bip66-full-headers.json` | The 1,908 headers of the fixture, heights 1,032,483 to 1,034,390 | 1,908 | 7 hashes, first at 1,032,781 | 6 hashes, first at 1,032,483 | 0 |
| `mainnet-bip65-full-headers.json` | The 22 headers of the fixture, heights 3,464,739 to 3,464,760 | 22 | 9 hashes, first at 3,464,740 | 6 hashes, first at 3,464,756 | 0 |
| `B.json` | The 2,000 headers of range B, heights 370,337 to 372,336 | 959 | 7 hashes, first at 371,688 | 6 hashes, first at 371,368 | 0 |
| `C.json` | The 2,000 headers of range C, heights 599,000 to 600,999 | 1,993 | 8 hashes, first at 600,031 | 6 hashes, first at 599,000 | 0 |
| `D.json` | The 2,000 headers of range D, heights 1,033,383 to 1,035,382 | 2,000 | 8 hashes, first at 1,034,520 | 6 hashes, first at 1,033,383 | 0 |
| `E1.json` | The 2,000 headers of range E1, heights 1,198,520 to 1,200,519 | 2,000 | 8 hashes, first at 1,198,890 | 6 hashes, first at 1,198,520 | 0 |
| `E2.json` | The 2,000 headers of range E2, heights 1,702,520 to 1,704,519 | 2,000 | 7 hashes, first at 1,702,735 | 6 hashes, first at 1,702,521 | 0 |
| `F.json` | The 2,000 headers of range F, heights 3,463,751 to 3,465,750 | 2,000 | 10 hashes, first at 3,463,760 | 9 hashes, first at 3,463,911 | 0 |
| `H.json` | The 1,000 headers of range H, heights 5,049,001 to 5,050,000 | 1,000 | 12 hashes, first at 5,049,032 | 8 hashes, first at 5,049,060 | 0 |
| `mainnet-371337-6400000.json` | The 6,028,664 headers of heights 371,337 to 6,400,000, from a node | 6,024,697 | 14 hashes, first at 2,962,087 | 14 hashes, first at 2,016,734 | 0 |

The three files of a full-header fixture also hold the two lengths of each header, by height.
`lake test` compares them with the lengths that DogeLib reads from the same fixture, and runs the test of the revision on each header (`tests/KnownAnswers/Proposals/AuxPowCoinbaseBranchBoundFixtures.lean`).

`B.json` is the list of a range request of `scripts/impact_run.py`, for the blocks of range B of the conformance corpus.
It is an expectation of the impact run of that range, and it is committed before that run.
The lists of C, D, F and H are lists of the range requests of the corpus too.
The lists of E1 and E2 are lists of the range requests with a whole-set snapshot, whose blocks are the blocks of the range fixtures.
Each of the six was committed before the recorded run of its range ([recorded runs](../../../docs/comparison-evidence.md#recorded-runs-of-auxpowcoinbasebranchbound)).
`scripts/impact_run.py` reads the list of this directory for the revision `AuxPowCoinbaseBranchBound`, and refuses a list that git does not track.

`mainnet-371337-6400000.json` is the count of a node run: `scripts/auxpow_branch_counts.py --node 371337 6400000` read each full header from the maintainer's node on 2026-12-14.
The repository does not hold those headers. The file has a digest of all of them, the two end hashes, each height where a pinned hash was compared, and the provenance of the run.
3,699 of its headers have a coinbase branch of 13 or 14 hashes.
A pinned hash covers the 80 bytes of a header and not its AuxPoW, so the lengths are evidence about the full headers that the node returned.
The provenance holds the SHA-256 of the two scripts at the time of the run. A later edit of a script changes its SHA-256 and not the count.
`python3 -I scripts/test_auxpow_branch_counts.py` checks the form of the file and its pinned heights without a node.
[The comparison evidence](../../../docs/comparison-evidence.md#the-count-of-mainnet-from-height-371337) states what the run checked and its limits.

## The made blocks and their request

`scripts/auxpow_made_blocks.py` builds blocks whose header has an AuxPoW with a coinbase branch of a chosen length.
With 30 and 31 hashes they are the two witness blocks of the theorems `auxPowCoinbaseBranchBound_use` and `auxPowCoinbaseBranchBound_strict`, at height 371,337.
The bytes of each block are those of the witness.
The gates *Proposal oracle* and *Impact tools self-test* run them with `check_pow` false.

The supplied context of a request is longer than the context of the witness.
The witness context has a view of eleven entries, at heights 371,336 down to 371,326.
A `block.validate` request also needs the view down to the last period boundary of the version bits, height 362,879, and its ten predecessors, for the median time past of that boundary.
So the request keeps the eleven entries of the witness and appends entries down to height 362,869, each with the time and the target value of the ten ancestors.
The heights, the times and the target calculation of the witness do not change.
The witness context gives the two version-bits states as inactive, and the request lets the program compute them from the appended entries.

The directory `mined-blocks` holds two of those blocks with a mined parent header and another predecessor ([its README](mined-blocks/README.md)).

## What a count shows

A count is a statement about the headers that the script read.
The first fixture lies inside range B, the second overlaps range D, and the third lies inside range F.
The seven ranges B to H hold 13,000 headers, and 11,952 of them have an AuxPoW.
The longest coinbase branch among them has 12 hashes, in range H, and no coinbase branch has more than 30 hashes.
They are a sample of the chain: the files say nothing about another header.
A past header does not show what the software of a miner does next.

## Checks

```bash
python3 -I scripts/test_auxpow_branch_counts.py
python3 -I scripts/auxpow_branch_counts.py --headers tests/block/mainnet-auxpow-activation-full-headers --check
python3 -I scripts/auxpow_branch_counts.py --headers tests/block/mainnet-bip66-full-headers --check
python3 -I scripts/auxpow_branch_counts.py --headers tests/block/mainnet-bip65-full-headers --check
```

The count of range B needs the blocks of the range, which `python3 -I scripts/conformance.py fetch B` restores:

```bash
python3 -I scripts/impact_run.py request --range B --corpus build/conformance/B --output build/impact/requests/corpus-B
python3 -I scripts/auxpow_branch_counts.py --range B --request build/impact/requests/corpus-B/request.json --check
```
