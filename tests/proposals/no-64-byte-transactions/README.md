# Candidate lists of `No64ByteTransactions`

Each file `<NAME>.json` lists the candidate blocks of one set of mainnet blocks for the proposed revision `No64ByteTransactions`.
[Design record 0017](../../../docs/design/0017-no-64-byte-transactions.md), section 10.3, defines the lists.
A *candidate block* has a transaction whose base serialization has exactly 64 bytes.

`scripts/size64_candidates.py` writes each list from the bytes of the blocks.
It runs no DogeLib code, so a list is an expectation that no implementation under test produced.
The script states the fields of a list.

## The lists

| File | Blocks | Transactions | Of 64 bytes | Of 60 to 70 bytes |
| --- | --- | --- | --- | --- |
| `genesis-10000.json` | Heights 0 to 10,000 | 155,931 | 0 | 0 |
| `short.json` | Heights 9,001 to 10,000 | 35,548 | 0 | 0 |
| `rule-changes.json` | The 17 blocks of `tests/block/mainnet-blocks/rule-changes` | 674 | 0 | 0 |
| `S.json` | Heights 100,001 to 101,000 | 67,318 | 0 | 0 |
| `A.json` | Heights 145,001 to 155,000 | 149,903 | 0 | 0 |
| `B.json` | Heights 370,337 to 372,336 | 37,646 | 0 | 0 |
| `C.json` | Heights 599,000 to 600,999 | 72,751 | 0 | 0 |
| `D.json` | Heights 1,033,383 to 1,035,382 | 21,630 | 0 | 0 |
| `E1.json` | Heights 1,198,520 to 1,200,519 | 21,465 | 0 | 0 |
| `E2.json` | Heights 1,702,520 to 1,704,519 | 21,558 | 0 | 0 |
| `F.json` | Heights 3,463,751 to 3,465,750 | 57,886 | 0 | 0 |
| `H.json` | Heights 5,049,001 to 5,050,000 | 102,617 | 0 | 0 |
| `range-10001-145000.json` | Heights 10,001 to 145,000 | 8,473,494 | 0 | 0 |

The lists of `genesis-10000`, `short` and the nine ranges S to H are lists of a range request of `scripts/impact_run.py`.
Each one is an expectation of the impact run of its range, and it is committed before that run.
`scripts/impact_run.py` reads the list of this directory for the revision `No64ByteTransactions`, and refuses a list that git does not track.
`rule-changes.json` is a count of a committed block fixture, which no run reads.
`range-10001-145000.json` is a count of a block fixture that the repository does not hold, and no run reads it.
`python3 -I scripts/fetch_blocks.py --range 10001 145000 --output DIR` writes that fixture from a node.

## Sums

The lists give the two counts of design record 0017, section 10.3.

| Blocks | Lists | Transactions |
| --- | --- | ---: |
| Heights 0 to 155,000 | `genesis-10000`, `range-10001-145000` and `A` | 8,779,328 |
| The eight ranges A, B, C, D, E1, E2, F and H | The eight lists | 485,456 |
| The eight ranges and the 17 rule-change blocks, each block once | The eight lists, and three rule-change blocks outside the ranges with 117 transactions | 485,573 |
| The same blocks without range A, and with the rule-change block at height 145,001 | 485,573 less 149,903, plus 24 | 335,694 |

The record gives 335,694 as the count of the eight ranges and the rule-change blocks.
The last row is the reading that gives that number.
The rule-change blocks outside the ranges are at heights 144,998, 144,999 and 145,000.
No transaction of any list has a size from 60 to 70 bytes.

Each candidate has the expected result of the active revision on its block. It is a rejection by the rule at the position of the first 64-byte transaction.
The run check requires that result, so every candidate of a run is a changed block.
No list has a candidate.

## Limits

A list is a statement about the blocks that the script read.
It says nothing about a block at another height, and nothing about an unconfirmed transaction.
An empty list is not a compatibility proof.
The theorems of the revision are in [docs/coverage/proposals.md](../../../docs/coverage/proposals.md#proposed-revision-no64bytetransactions).

The lists of the earlier revisions are in [`../impact/`](../impact/README.md), and this directory changes none of them.

## Check

```bash
python3 -I scripts/test_size64_candidates.py
python3 -I scripts/size64_candidates.py --blocks tests/block/mainnet-blocks/rule-changes --check
```

The lists of `genesis-10000` and `short` need the range request of `scripts/impact_run.py request`, which needs the blocks of heights 0 to 10,000 (`python3 -I scripts/fetch_release_blocks.py`).
The lists of A, B, C, D, F and H need the blocks of the conformance corpus:

```bash
python3 -I scripts/conformance.py fetch A
python3 -I scripts/impact_run.py request --range A --corpus build/conformance/A --output build/impact/requests/corpus-A
python3 -I scripts/size64_candidates.py --range A --request build/impact/requests/corpus-A/request.json --check
```

The lists of S, E1 and E2 need a range request from a snapshot of the Core pass.
