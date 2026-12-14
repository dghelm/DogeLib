# The mined AuxPoW blocks of `AuxPowCoinbaseBranchBound`

`blocks.json` holds two made blocks at height 371,337, each with a mined parent header.
[Design record 0018](../../../../docs/design/0018-auxpow-coinbase-branch-bound.md), section 10.2, defines them.
Neither is a block of mainnet.

A mainnet node accepts a header with an AuxPoW only when the scrypt digest of the parent header of the AuxPoW meets the target of the block.
The witness blocks of the theorems have no such digest, because the kernel computes no scrypt digest.
These two blocks have it, so a program can judge them with the proof-of-work check on.

| Block | Coinbase branch | Nonce of the parent header | Scrypt digest of the parent header, display order |
| --- | ---: | ---: | --- |
| First | 31 hashes | 969,800 | `00000ff8e49d19e6f897d592e5b38566a6cb6bd6092e1d621fc31e11c1abcc12` |
| Second | 30 hashes | 1,641,555 | `0000022d4e79e548cf40f3b9574b1579971dab837a3d172cbdd108d93ee8dc36` |

The target of the `nBits` `0x1e0ffff0` is `00000ffff0` followed by 54 zero digits, in display order.

## What the blocks are

`scripts/auxpow_made_blocks.py` fixes every byte of a block except the nonce of its parent header.
`scripts/mined_auxpow_block.py` states the form, and it runs no DogeLib code.

- The two blocks have the same 80 bytes, with the hash `f4f1793571e23006d4257c97cc0bb1295e51a3fc68cba480ab8252bb026b363c` in display order. Only their AuxPoW differs.
- The header has the AuxPoW flag, the chain ID `0x62`, the time 1,410,464,061 and the `nBits` `0x1e0ffff0`.
- Its `hashPrevBlock` is the hash of the last of the eleven `anchor_headers` of the file, at heights 371,326 to 371,336. Those headers have no proof of work, and no check judges them. They are the supplied context of a header index.
- The parent coinbase holds the merged-mining marker, the hash of the block, the size 1 and the nonce 0. The chain branch is empty.
- The Merkle root of each parent header is the fold of the transaction ID of the parent coinbase along the coinbase branch.

The blocks are not the witness blocks of `auxPowCoinbaseBranchBound_strict` and `auxPowCoinbaseBranchBound_use`.
Those have a zero `hashPrevBlock` and the nonce 0 in the parent header.
The made view and the recipe are the same.

## Provenance

The blocks were mined once, outside CI, on 2026-12-14:

```bash
nice -n 19 python3 -I scripts/mined_auxpow_block.py --mine
```

The run took 454 seconds on one core, with `hashlib.scrypt` of Python 3.14.8.
It searched each nonce from 0 upwards and kept the first one that meets the target.
`blocks.json` records the command, the date, the DogeLib commit and the SHA-256 of the two scripts at the time of the run.
A later edit of a script changes its SHA-256 and not the blocks: the check below builds each block again.

## Checks

```bash
python3 -I scripts/mined_auxpow_block.py --check
(cd tests/proposals/auxpow-coinbase-branch-bound/mined-blocks && sha256sum -c SHA256SUMS)
```

The first command builds each block from its nonce with the scripts of the checkout, compares every field of the file, and tests each scrypt digest against the target.
It runs no search. CI runs it and never mines.

## What the blocks show

Four programs judge the two blocks with the proof-of-work check on ([docs/comparison-evidence.md](../../../../docs/comparison-evidence.md#the-mined-auxpow-blocks)):

| Program | 31 hashes | 30 hashes |
| --- | --- | --- |
| The Core harness, with Core's code at the pin | Accepted | Accepted |
| `dogelib-oracle` | Accepted, with the same block record | Accepted, with the same block record |
| `dogelib-proposal-oracle`, with the revision active | Rejected: `coinbase_branch_too_long`, length 31 | Accepted |
| The patched harness, with the same activation height | Rejected by the added test | Accepted |

The first two rows are a comparison with Core's own code.
They show the premise of the rule for one header: the pin accepts a coinbase branch of 31 hashes.
The last row is a comparison with another implementation, not with Core.
