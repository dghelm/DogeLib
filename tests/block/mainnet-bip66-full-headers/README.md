# Mainnet full headers: bip66

`headers.txt` contains heights 1032483–1034390, including each AuxPoW payload when the version has bit 8 set.
Each line contains a decimal height, one space and the hexadecimal bytes of one full header.
The existing [pure fixture](../mainnet-bip66-headers/README.md) retains the same heights and bytes.

## Provenance (D81)

The primary source is `dogecoin.stackwallet.com`, TCP port `50022`, with TLS.
The fetch date is 2026-11-07 (UTC).
A second fetch from `electrum2.cipig.net`, TCP port `20060`, with TLS, returned identical complete response bytes on that date.
Both connections used this newline-terminated handshake, followed by the header request:

```json
{"id":0,"method":"server.version","params":["DogeLib-fixtures","1.4"]}
{"id":1,"method":"blockchain.block.headers","params":[1032483,1908]}
```

Both responses reported `result.count = 1908`.
The fetch split `result.hex` with the independent base-transaction and AuxPoW reader in `scripts/check_full_headers.py`.
The split consumed every response byte.
No fixture byte comes from DogeLib or the Core harness.
The servers are untrusted sources of public chain data.

The anchor is height 1032483, display hash `80d1364201e5df97e696c03bdd24dc885e8617b9de51e453c10a4f629b1e797a`.
The [pure fixture README](../mainnet-bip66-headers/README.md) records its pinned Core source and the limits of its authentication.
The anchor authenticates its backward links, but does not authenticate headers after it.
Two-server agreement and `SHA256SUMS` pin the fetched bytes, without establishing every consensus rule.

## Path work

`path-work.txt` holds the expected values of one path for the check `checkMainnetPathWork` of `lake test` (design record 0015, stage 3).
The anchor is height 1032483, with the display hash above.
The supplied entries are the anchor and the ten headers above it, and the entry at 1032493 is the tip.
The path is the headers at heights 1032494 to 1032593.
Each line contains a decimal height, the display hash and the decimal work of one header of the path.

`scripts/path_chain_work.py` writes the file from `headers.txt` alone, with `hashlib` and Python integers.
For each header of the path it reads the first 80 bytes and computes three values:

1. The block hash, the double SHA-256 of the 80 bytes.
2. The target of `nBits` by the rule of Core's `SetCompact` (`src/arith_uint256.cpp:204-222`).
   It requires a target that is not negative, does not overflow and is not zero.
3. The block proof by the closed form of Core's `GetBlockProof` (`src/chain.cpp:150-163`), the floor of 2^256 / (target + 1).

The work of a header is the sum of the block proofs from height 1032494 to that header, with no reduction modulo 2^256.
It does not include the chain work of the tip, which the test supplies as a made number.
No value of the file comes from DogeLib or the Core harness.

```bash
python3 -I scripts/path_chain_work.py --check
```

The check fails unless the committed file equals the output of the script.

## Checks

Run these commands from the repository root:

```bash
python3 -I scripts/check_full_headers.py
(cd tests/block/mainnet-bip66-full-headers && sha256sum -c SHA256SUMS)
```

The Python check compares every 80-byte prefix with the existing pure fixture and checks all predecessor links and the anchor hash.
It parses each base coinbase transaction, both Merkle branches, both indices and the parent header through the exact record boundary.
The check also compares the work-bearing header's `hashlib.scrypt` digest with the child target.
It does not check AuxPoW commitments or execute header-sequence validation.
`lake test` runs single steps of `acceptBlockHeader` and sequences of `processNewBlockHeaders` on these headers (`tests/KnownAnswers/HeaderSequence.lean`, `checkMainnetSteps` and `checkMainnetSequences`).
`scripts/test_oracle.py` and `scripts/compare_core.py` consume this range through `block.header_sequence`.

Core revision `e0a1c157791544e818c901bd9341896965afbf9d` fixes the layouts in `src/primitives/pureheader.h:29-54` and `src/auxpow.h:79-85,153-160`.
The work check follows `src/dogecoin.cpp:101-119` and `src/pow.cpp:115-129` at that revision.
Licence: public chain data.
Core references use the [Dogecoin Core MIT licence](../../../LICENSES/dogecoin-core-MIT.txt).
