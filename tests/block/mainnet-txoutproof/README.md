# Mainnet transaction proof: block 1034383

This fixture holds the evidence for one mainnet transaction of the light-client example ([design record 0015](../../../docs/design/0015-light-client-proofs.md), stage 5).
The example is the library `LightClient` of [`tests/downstream`](../../downstream).

| File | Content |
| --- | --- |
| `proof.json` | The result of `gettxoutproof` from a Dogecoin Core node, with the command and the version that the node reported |
| `branch.json` | The single Merkle branch that `scripts/txoutproof_branch.py` derives from the proof |
| `path.json` | The anchor, the tip and the header path of the example, with the hash and the work of each header |

Every hash in the three files is in display order, as Core's RPC prints it.

## The transaction

The block is at height 1034383, with the hash `251f53c3e66f122347b7667c45aaadfffb52c2a05b8c80edcce68450b639f7f6`.
It has 5 transactions and a header with an AuxPoW payload.
The transaction is at position 2, with the ID `7e484c7941232fd4c15b2fa39a681e72762c0f7f5679b44513f3d07ad62f596c` and 226 bytes.
The committed fixture [`mainnet-blocks/rule-changes`](../mainnet-blocks/README.md) holds the whole block.

## Provenance of `proof.json`

The source is the maintainer's mainnet node, which reported the version `/Shibetoshi:1.14.9/ (1140900)`.
`v1.14.9` is the tag of the pinned Core revision `e0a1c157791544e818c901bd9341896965afbf9d`.
The fetch date is 2026-12-10 (UTC).
The command was:

```text
gettxoutproof ["7e484c7941232fd4c15b2fa39a681e72762c0f7f5679b44513f3d07ad62f596c"] "251f53c3e66f122347b7667c45aaadfffb52c2a05b8c80edcce68450b639f7f6"
```

`python3 -I scripts/txoutproof_branch.py fetch` made the call and wrote the file.
The file holds the 690 bytes of the result as `proof_hex`.
It holds no host, user or password.

The node is an untrusted source of public chain data.
The check below compares its result with the committed block, whose hash other fixtures pin.

## The derivation of `branch.json`

`scripts/txoutproof_branch.py` reads the proof without DogeLib code.
The result of `gettxoutproof` is a serialized `CMerkleBlock`: the full header, then a `CPartialMerkleTree` (`src/merkleblock.h`).
The script walks the tree in the order of `TraverseAndExtract` (`src/merkleblock.cpp:96-132`), with the failures of `ExtractMatches` (`src/merkleblock.cpp:150-181`).
It requires exactly one matched leaf.
Where the walk returns from the subtree that holds the match, the script records the hash of the other subtree.
The recorded hashes from the leaf up are the branch, and the position of the leaf is the index.

The script then computes the branch a second time, from the committed block by the full tree.
It requires these facts:

- The header of the proof is the header of the block, and its 80 bytes have the block hash.
- The matched ID is the double SHA-256 of the transaction at that position of the block.
- The two branches are equal.
- The fold of the ID along the branch is the Merkle root field of the header (`ComputeMerkleRootFromBranch`, `src/consensus/merkle.cpp:145-156`).
- The transaction does not have 64 bytes.

## The path of `path.json`

The headers come from the full fixture [`mainnet-bip66-full-headers`](../mainnet-bip66-full-headers/README.md) (D81).
The anchor is the header at height 1034352, with the hash `a6358b84bb1631bf16a3cc392b6767fc419e3894cb64aa8a6fca70cf2bbdbba2`.
The supplied entries are the headers at heights 1034352 to 1034362, and the entry at 1034362 is the tip.
The path is the 27 headers at heights 1034363 to 1034389.
The header of the block is at position 20 of the path.

The anchor is the trusted fact of the example.
No checkpoint of Core has its height.
Its source is the line of height 1034352 in [`mainnet-blocks/ranges/D/hashes.txt`](../mainnet-blocks/README.md), and the script requires that hash.
The Core pass of design record 0011 read every block from the genesis block in Dogecoin Core's code, checked each link and required each checkpoint of Core ([range hash lists](../mainnet-blocks/README.md#range-hash-lists)).
That record is evidence about the fixture. No theorem and no check of the example establishes the fact.

For each header of the path, the script computes the block hash and the block proof, as `scripts/path_chain_work.py` does.
The work of a header is the sum of the block proofs from height 1034363 to that header, with no reduction modulo 2^256.
It does not include the chain work of the tip, which the example supplies as a made number.

## Checks

Run these commands from the repository root:

```bash
python3 -I scripts/txoutproof_branch.py --check
python3 -I scripts/test_txoutproof_branch.py
(cd tests/block/mainnet-txoutproof && sha256sum -c SHA256SUMS)
```

The first command repeats the derivation and the comparison with the block.
It fails unless `branch.json`, `path.json` and `tests/downstream/LightClient/Data.lean` are the output of the script.
The second command runs the script on made trees and on planted faults of the proof.
Neither command needs a node, and neither runs DogeLib code or Core.

Licence: public chain data.
Core references use the [Dogecoin Core MIT licence](../../../LICENSES/dogecoin-core-MIT.txt).
