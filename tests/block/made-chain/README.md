# The made mainnet chain

`blocks.json` holds 30 blocks, heights 1 to 30, on the Dogecoin mainnet genesis block.
The check B2 of [design record 0013, section 6.5](../../../docs/design/0013-rejection-paths.md#65-triage) gives them to a node at the pin with `submitblock`.
It then asks for the verdict of a made candidate at height 31 with `getblocktemplate` in the mode `proposal` ([triage](../../../docs/campaign.md#b2-a-node)).
A mainnet node accepts a block only with a real proof of work, so the blocks were mined once, outside CI.
CI never mines them again.

## Source

`scripts/made_chain.py` fixes every byte of each block except its nonce. All citations refer to Dogecoin Core at `e0a1c157791544e818c901bd9341896965afbf9d`:

- The header has version 1, the hash of the block below, and the Merkle root of its one transaction. Its time is the genesis time 1386325540 plus 60 seconds for each height. Its `nBits` is `0x1e0ffff0`, which mainnet keeps below height 240 (`src/pow.cpp`, lines 50 to 72, and `src/chainparams.cpp`, lines 89, 90 and 155).
- The one transaction is a coinbase. Its input script pushes the height and the tag `DogeLib made chain`. Its one output pays 100,000,000 koinu (1 DOGE) to `OP_TRUE`, at most the random subsidy below height 100,000 (`src/dogecoin.cpp`, lines 138 to 141).
- The nonce is the first that one of four workers found. The workers search interleaved nonces from 0. The scrypt digest of the header, with N 1024, r 1 and p 1, must be at most the target of `nBits`.

The run is `python3 -I scripts/made_chain.py --mine --workers 4` at nice 19, on 2026-12-02, at DogeLib commit `8a4b46a393f98431bc7d8dedb84ff7b2ca3cee36`, and took 1,038 seconds.
`provenance` in `blocks.json` records the command, the SHA-256 of the script at that run, the Python version and the machine.

## Checks

`python3 -I scripts/made_chain.py --check` builds each block again from its height, the hash of the block below and its committed nonce.
Each must equal its committed bytes and hash, and its scrypt digest must meet the target.
The check needs no node and no mining, and CI runs it through `scripts/test_campaign_node_blocks.py`.
`SHA256SUMS` pins `blocks.json`, `cases.json` and this README, and the gate *Pinned vectors* checks them.

## The mined cases

`cases.json` holds the 12 mined cases of the negative corpus ([design record 0013](../../../docs/design/0013-rejection-paths.md), stage 5, and decision 16).
Each case is a candidate at height 31 on the 30 blocks of `blocks.json`.
`campaign_node_blocks.candidates` of `scripts/campaign_node_blocks.py` builds the candidate, and fixes every byte except its nonce.
There is one candidate for each class of section 5.3 that a chain below height 240 can hold, and one control that Core accepts:

| Class | Case | Reject reason |
| --- | --- | --- |
| Transaction form | `inputs-duplicate` | `bad-txns-inputs-duplicate` |
| Header fields | `time-too-old` | `time-too-old` |
| Block structure and order | `cb-multiple` | `bad-cb-multiple` |
| Sizes | `size-1000001` | `bad-blk-length` |
| Signature operations | `sigops-p2sh` | `bad-blk-sigops`, the site of `ConnectBlock` |
| Time and finality | `nonfinal-height-coinbase` | `bad-txns-nonfinal` |
| Witness data | `witness` | `unexpected-witness` |
| BIP30 and BIP34 | `bip30` | `bad-txns-BIP30` |
| Coins and inputs | `premature-spend` | `bad-txns-premature-spend-of-coinbase` |
| Subsidy and coinbase amount | `cb-amount` | `bad-cb-amount` |
| Scripts | `script-op-return` | `mandatory-script-verify-flag-failed (OP_RETURN was encountered)` |
| Control | `mature-spend` | None. Core accepts it |

So each case has a real proof of work, and a program can run it with `check_pow` true.
The file holds the nonce, the hash, the size and the SHA-256 of each block, and not its bytes.

The run is `nice -n 19 python3 -I scripts/made_chain.py --mine-cases --workers 4`, on 2026-12-04, and took 756 seconds. The run was at a commit that a rebase replaced with DogeLib commit `70e273e34006e7ef65e13e32b4d6c1ead3b84ca3`, whose two scripts have the SHA-256 values of the run.
A later rebase replaced that commit too, and the history of pull request #224 keeps it.

Since that commit, `made_chain.py` has changed only in its check: `check_cases` and the record that it requires. The builder and the miner are unchanged.
In `campaign_node_blocks.py` only the signal handling has changed: an import, the signal handler and `main`. `--mine-cases` uses none of them.
`provenance` in `cases.json` records the commit, the command and the SHA-256 of both scripts at that run.
It also records the number of workers, the priority, the Python version, the machine, the date and the time of the run.

`python3 -I scripts/made_chain.py --check-cases` builds each block again from the chain, the builder and the committed nonce.
Each block must have its committed hash, size and SHA-256, and its scrypt digest must meet the target.
The file must name `tests/block/made-chain/blocks.json` as its chain, and its `provenance` must be exactly `CASES_RECORD` of `made_chain.py`, the record of the run above.
CI runs the check through `scripts/test_campaign_node_blocks.py`, and never mines.
