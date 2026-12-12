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

The first two are lists of a range request of `scripts/impact_run.py`.
Each one is an expectation of the impact run of its range, and it is committed before that run.
`scripts/impact_run.py` reads the list of this directory for the revision `No64ByteTransactions`, and refuses a list that git does not track.
The third is a count of a committed block fixture, which no run reads.

Each candidate has the expected result of the active revision on its block. It is a rejection by the rule at the position of the first 64-byte transaction.
The run check requires that result, so every candidate of a run is a changed block.
The three lists have no candidate.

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

The lists of the two ranges need the range request of `scripts/impact_run.py request`, which needs the blocks of heights 0 to 10,000 (`python3 -I scripts/fetch_release_blocks.py`).
