"""The made mainnet chain of design record 0013, stage 4: 30 mined blocks on the mainnet genesis block.

Usage:
  python3 -I scripts/made_chain.py --mine [--workers 4] [--output tests/block/made-chain/blocks.json]
  python3 -I scripts/made_chain.py --check [tests/block/made-chain/blocks.json]

The check B2 of section 6.5 replays a candidate on a node through `getblocktemplate` in the mode
`proposal`, which judges a block on the node's tip. On mainnet the node needs a chain whose blocks have a
real proof of work. Decision 16, as amended: such blocks are mined once, outside CI, at low priority, and
committed with their provenance. CI never mines. `--check` checks the committed blocks without mining.

Each block is fixed except its nonce:

- The header has version 1, the hash of the block below, the Merkle root of its one transaction, the time
  of the genesis block plus 60 seconds for each height, the `nBits` of the genesis block `0x1e0ffff0` and
  the nonce. Mainnet keeps that `nBits` below height 240 (src/pow.cpp, lines 50 to 72, and
  src/chainparams.cpp, lines 89, 90 and 155).
- The one transaction is a coinbase. Its input script pushes the height and the tag `DogeLib made chain`.
  Its one output pays 1 DOGE to `OP_TRUE`. The subsidy below height 100,000 is from 1 to 1,000,000 DOGE
  (src/dogecoin.cpp, lines 138 to 141), so the claim is never above it.
- The proof of work is the scrypt digest of the header with N 1024, r 1 and p 1, as a little-endian number
  at most the target of `nBits` (src/pow.cpp, CheckProofOfWork, and src/primitives/pureheader.cpp).

The coinbase of height 1 can be spent from height 31 (nCoinbaseMaturity 30, src/chainparams.cpp line 92,
and src/validation.cpp lines 1433 and 1434), so a candidate at height 31 can spend a mature and an
immature coinbase.

All citations refer to Dogecoin Core at e0a1c157791544e818c901bd9341896965afbf9d.
"""

import argparse
import hashlib
import json
import multiprocessing
import os
import pathlib
import platform
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORMAT = 'dogelib-made-chain/1'
DEFAULT = ROOT / 'tests/block/made-chain/blocks.json'
# src/chainparams.cpp, lines 152 to 156: the mainnet genesis block.
GENESIS_HASH = '1a91e3dace36e2be3bf030a65679fe821aa1d6ef92e7c9902eb318182c355691'
GENESIS_TIME = 1386325540
BITS = 0x1e0ffff0
HEIGHTS = 30
SPACING = 60
TAG = b'DogeLib made chain'
REWARD = 100_000_000          # 1 DOGE, in koinu
OP_TRUE = b'\x51'


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def scrypt_value(header: bytes) -> int:
    return int.from_bytes(hashlib.scrypt(header, salt=header, n=1024, r=1, p=1, dklen=32), 'little')


def target(bits: int) -> int:
    return (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))


def push(data: bytes) -> bytes:
    assert len(data) < 76
    return bytes([len(data)]) + data


def script_num(n: int) -> bytes:
    """The minimal encoding of a positive number in a script (src/script/script.h, CScriptNum)."""
    out = n.to_bytes((n.bit_length() + 7) // 8, 'little')
    return out + b'\x00' if out[-1] & 0x80 else out


def coinbase(height: int) -> bytes:
    script = push(script_num(height)) + push(TAG)
    return (b'\x01\x00\x00\x00' + b'\x01' + bytes(32) + b'\xff' * 4 + bytes([len(script)]) + script
            + b'\xff' * 4 + b'\x01' + REWARD.to_bytes(8, 'little') + push(OP_TRUE) + bytes(4))


def header(height: int, prev: bytes, nonce: int) -> bytes:
    """`prev` in internal byte order."""
    return ((1).to_bytes(4, 'little') + prev + sha256d(coinbase(height))
            + (GENESIS_TIME + SPACING * height).to_bytes(4, 'little') + BITS.to_bytes(4, 'little')
            + nonce.to_bytes(4, 'little'))


def block(height: int, prev: bytes, nonce: int) -> bytes:
    return header(height, prev, nonce) + b'\x01' + coinbase(height)


def worker(prefix: bytes, start: int, stride: int, found):
    os.nice(19)
    limit = target(BITS)
    nonce = start
    while not found.value and nonce < 1 << 32:
        if scrypt_value(prefix + nonce.to_bytes(4, 'little')) <= limit:
            with found.get_lock():
                if not found.value or nonce + 1 < found.value:
                    found.value = nonce + 1
            return
        nonce += stride


def mine(args) -> int:
    output = pathlib.Path(args.output)
    started = time.monotonic()
    prev = bytes.fromhex(GENESIS_HASH)[::-1]
    rows = []
    for height in range(1, HEIGHTS + 1):
        found = multiprocessing.Value('q', 0)
        prefix = header(height, prev, 0)[:76]
        workers = [multiprocessing.Process(target=worker, args=(prefix, w, args.workers, found))
                   for w in range(args.workers)]
        t0 = time.monotonic()
        for w in workers:
            w.start()
        for w in workers:
            w.join()
        if not found.value:
            print(f'height {height}: no nonce below 2^32', file=sys.stderr)
            return 1
        nonce = found.value - 1
        raw = block(height, prev, nonce)
        prev = sha256d(raw[:80])
        rows.append(dict(height=height, nonce=nonce, hash_display=prev[::-1].hex(), block_hex=raw.hex()))
        print(json.dumps(dict(height=height, nonce=nonce, seconds=round(time.monotonic() - t0, 1))), flush=True)
    script = pathlib.Path(__file__).resolve()
    commit = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    data = dict(format=FORMAT, network='mainnet', genesis_hash_display=GENESIS_HASH, bits=f'0x{BITS:08x}',
                time_rule=f'genesis time {GENESIS_TIME} plus {SPACING} seconds for each height',
                coinbase_rule=f'push of the height, push of "{TAG.decode()}", one output of {REWARD} koinu to OP_TRUE',
                provenance=dict(script='scripts/made_chain.py', script_sha256=hashlib.sha256(script.read_bytes()).hexdigest(),
                                dogelib_commit=commit, command=f'python3 -I scripts/made_chain.py --mine --workers {args.workers}',
                                workers=args.workers, nice=19, python=platform.python_version(),
                                machine=platform.machine(), date=time.strftime('%Y-%m-%d', time.gmtime()),
                                seconds=round(time.monotonic() - started)),
                blocks=rows)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(data, indent=1) + '\n')
    return check(output)


def check(path: pathlib.Path) -> int:
    """Check the committed blocks against the rules of the module docstring, without mining."""
    data = json.loads(pathlib.Path(path).read_text())
    failures = []

    def fail(message):
        failures.append(message)
    if data.get('format') != FORMAT or data.get('network') != 'mainnet' or data.get('bits') != f'0x{BITS:08x}':
        fail('the file is not a made chain of this format on mainnet at the genesis bits')
    if data.get('genesis_hash_display') != GENESIS_HASH:
        fail('the chain does not start on the mainnet genesis block')
    rows = data.get('blocks') or []
    if [r.get('height') for r in rows] != list(range(1, HEIGHTS + 1)):
        fail(f'the heights are not 1 to {HEIGHTS}')
    prev = bytes.fromhex(GENESIS_HASH)[::-1]
    for r in rows:
        nonce = r.get('nonce')
        if type(nonce) is not int or not 0 <= nonce < 1 << 32:
            fail(f"height {r.get('height')}: no nonce")
            break
        expected = block(r['height'], prev, nonce)
        if r.get('block_hex') != expected.hex():
            fail(f"height {r['height']}: the block is not the fixed block of its height, link and nonce")
            break
        if scrypt_value(expected[:80]) > target(BITS):
            fail(f"height {r['height']}: the scrypt digest is above the target")
        prev = sha256d(expected[:80])
        if r.get('hash_display') != prev[::-1].hex():
            fail(f"height {r['height']}: the hash is not the hash of the header")
    for message in failures:
        print('FAIL', message)
    if failures:
        return 1
    print(f'ok made chain: {len(rows)} blocks link from the mainnet genesis block, each is the fixed block of its '
          'height, and each scrypt digest meets the target of 0x1e0ffff0')
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--mine', action='store_true', help='mine the chain once, outside CI')
    mode.add_argument('--check', nargs='?', const=str(DEFAULT), help='check a committed chain')
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--output', default=str(DEFAULT))
    args = parser.parse_args()
    if args.mine:
        if os.environ.get('CI'):
            parser.error('CI never mines (design record 0013, decision 16)')
        if not 1 <= args.workers <= 4:
            parser.error('at most four workers on the shared machine')
        return mine(args)
    return check(pathlib.Path(args.check))


if __name__ == '__main__':
    sys.exit(main())
