"""The made mainnet chain of design record 0013, stage 4: 30 mined blocks on the mainnet genesis block.

Usage:
  python3 -I scripts/made_chain.py --mine [--workers 4] [--output tests/block/made-chain/blocks.json]
  python3 -I scripts/made_chain.py --check [tests/block/made-chain/blocks.json]
  python3 -I scripts/made_chain.py --mine-cases [--workers 4] [--output tests/block/made-chain/cases.json]
  python3 -I scripts/made_chain.py --check-cases [tests/block/made-chain/cases.json]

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

The mined cases of the negative corpus (design record 0013, stage 5, and decision 16) stand on the
same chain. Each is a candidate at height 31 of `campaign_node_blocks.candidates('mainnet', ...)`: one
for each class of section 5.3 that a chain below height 240 can hold, and the accepted control
`mature-spend`. The builder fixes every byte of a candidate except its nonce, and `--mine-cases` mines
the nonce alone. `cases.json` holds the nonce, the hash, the size and the SHA-256 of each block, and
`--check-cases` builds each block again from the committed chain and its nonce.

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
CASES_FORMAT = 'dogelib-made-cases/1'
CASES_DEFAULT = ROOT / 'tests/block/made-chain/cases.json'
CASES_HEIGHT = HEIGHTS + 1
CASES_CHAIN = 'tests/block/made-chain/blocks.json'
# The approved record of the one mining run of the cases (tests/block/made-chain/README.md). The commit is the
# commit of the run, which a rebase replaced and the history of pull request 224 keeps. The two hashes are those
# of the scripts at that commit. --check-cases requires the provenance of the file to be exactly this record.
CASES_RECORD = {
    'scripts': {'made_chain.py': '06c14c29b4541202414e2474993728d686108d2810acbc0974a2840786c73d4b',
                'campaign_node_blocks.py': 'c37b282ba8771b942d4e904ef1b20e186d829f664a7e60731da5d1b1530e64de'},
    'dogelib_commit': '70e273e34006e7ef65e13e32b4d6c1ead3b84ca3',
    'command': 'nice -n 19 python3 -I scripts/made_chain.py --mine-cases --workers 4',
    'workers': 4,
    'nice': 19,
    'python': '3.14.8',
    'machine': 'x86_64',
    'date': '2026-12-04',
    'seconds': 756,
}
# One candidate for each class that the made chain can hold (docs/campaign.md, B2, the table of sites),
# and the accepted control. The names are those of campaign_node_blocks.candidates.
MINED = {
    'Transaction form': 'inputs-duplicate',
    'Header fields': 'time-too-old',
    'Block structure and order': 'cb-multiple',
    'Sizes': 'size-1000001',
    'Signature operations': 'sigops-p2sh',
    'Time and finality': 'nonfinal-height-coinbase',
    'Witness data': 'witness',
    'BIP30 and BIP34': 'bip30',
    'Coins and inputs': 'premature-spend',
    'Subsidy and coinbase amount': 'cb-amount',
    'Scripts': 'script-op-return',
    'Control': 'mature-spend',
}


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


def mine_nonce(prefix: bytes, workers: int) -> int | None:
    """The first nonce that one of `workers` interleaved workers finds for the 76 bytes `prefix`."""
    found = multiprocessing.Value('q', 0)
    procs = [multiprocessing.Process(target=worker, args=(prefix, w, workers, found)) for w in range(workers)]
    for w in procs:
        w.start()
    for w in procs:
        w.join()
    return found.value - 1 if found.value else None


def case_candidates() -> list[dict]:
    """The candidates of MINED at height 31 on the committed chain, with nonce 0, in the order of MINED."""
    if str(ROOT / 'scripts') not in sys.path:
        sys.path.insert(0, str(ROOT / 'scripts'))
    import campaign_node_blocks as nb
    chain = nb.mainnet_chain()
    by_name = {c['name']: c for c in nb.candidates('mainnet', chain, now=0)}
    out = []
    for cls, name in MINED.items():
        c = by_name[name]
        if (c['cls'] or 'Control') != cls or c['raw'] is None:
            raise ValueError(f'the candidate {name} is not of the class {cls}')
        out.append(dict(name=name, cls=cls, site=c['site'], expected=c['expected'], raw=c['raw']))
    return out


def with_nonce(raw: bytes, nonce: int) -> bytes:
    return raw[:76] + nonce.to_bytes(4, 'little') + raw[80:]


def mine_cases(args) -> int:
    output = pathlib.Path(args.output)
    started = time.monotonic()
    rows = []
    for c in case_candidates():
        t0 = time.monotonic()
        nonce = mine_nonce(c['raw'][:76], args.workers)
        if nonce is None:
            print(f"{c['name']}: no nonce below 2^32", file=sys.stderr)
            return 1
        raw = with_nonce(c['raw'], nonce)
        rows.append(dict(name=c['name'], cls=c['cls'], height=CASES_HEIGHT, expected=c['expected'], site=c['site'],
                         nonce=nonce, hash_display=sha256d(raw[:80])[::-1].hex(), bytes=len(raw),
                         sha256=hashlib.sha256(raw).hexdigest()))
        print(json.dumps(dict(name=c['name'], nonce=nonce, seconds=round(time.monotonic() - t0, 1))), flush=True)
    commit = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    sources = {name: hashlib.sha256((ROOT / 'scripts' / name).read_bytes()).hexdigest()
               for name in ('made_chain.py', 'campaign_node_blocks.py')}
    data = dict(format=CASES_FORMAT, network='mainnet', chain=CASES_CHAIN,
                chain_sha256=hashlib.sha256(DEFAULT.read_bytes()).hexdigest(), bits=f'0x{BITS:08x}',
                provenance=dict(scripts=sources, dogelib_commit=commit,
                                command=f'nice -n 19 python3 -I scripts/made_chain.py --mine-cases --workers {args.workers}',
                                workers=args.workers, nice=19, python=platform.python_version(),
                                machine=platform.machine(), date=time.strftime('%Y-%m-%d', time.gmtime()),
                                seconds=round(time.monotonic() - started)),
                cases=rows)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(data, indent=1) + '\n')
    # A new run has a record of its own, which becomes CASES_RECORD when its cases are committed.
    return check_cases(output, record=data['provenance'])


def mined_blocks(path: pathlib.Path = CASES_DEFAULT) -> list[dict]:
    """The mined cases of `path`, each with its bytes in `raw`. It raises ValueError when the check fails."""
    if check_cases(path, quiet=True) != 0:
        raise ValueError(f'{path} fails its check')
    rows = json.loads(pathlib.Path(path).read_text())['cases']
    built = {c['name']: c['raw'] for c in case_candidates()}
    return [dict(row, raw=with_nonce(built[row['name']], row['nonce'])) for row in rows]


def same_json(a, b) -> bool:
    """Whether two JSON values are equal with their types: 4.0 is not 4, and true is not 1."""
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def check_cases(path: pathlib.Path, quiet: bool = False, record: dict = CASES_RECORD) -> int:
    """Check the mined cases: the provenance is exactly `record`, the chain is the committed made chain at its
    path, and there is one case for each class of MINED, in order, each the candidate of its name with its nonce,
    with its hash, size and SHA-256, and a scrypt digest at most the target. No mining."""
    failures = []
    try:
        data = json.loads(pathlib.Path(path).read_text())
    except (OSError, ValueError) as error:
        data = {}
        failures.append(f'cannot read {path}: {type(error).__name__}')
    if data and (data.get('format') != CASES_FORMAT or data.get('network') != 'mainnet'
                 or data.get('bits') != f'0x{BITS:08x}'):
        failures.append('the file is not a list of mined cases of this format on mainnet at the genesis bits')
    if data and (data.get('chain') != CASES_CHAIN
                 or data.get('chain_sha256') != hashlib.sha256((ROOT / CASES_CHAIN).read_bytes()).hexdigest()):
        failures.append(f'the cases do not stand on the committed made chain {CASES_CHAIN}')
    if data and not same_json(data.get('provenance'), record):
        failures.append('the provenance is not the approved record of the mining run')
    rows = data.get('cases') or []
    if [(r.get('cls'), r.get('name')) for r in rows] != list(MINED.items()):
        failures.append(f'the cases are not the {len(MINED)} cases of MINED, in order')
    if not failures:
        for row, c in zip(rows, case_candidates()):
            nonce = row.get('nonce')
            if type(nonce) is not int or not 0 <= nonce < 1 << 32:
                failures.append(f"{row['name']}: no nonce")
                continue
            raw = with_nonce(c['raw'], nonce)
            if (row.get('expected'), row.get('site'), row.get('height')) != (c['expected'], c['site'], CASES_HEIGHT):
                failures.append(f"{row['name']}: the expected reason, the site or the height differs from the builder")
            if (row.get('bytes'), row.get('sha256')) != (len(raw), hashlib.sha256(raw).hexdigest()):
                failures.append(f"{row['name']}: the block is not the candidate of its name with its nonce")
            if row.get('hash_display') != sha256d(raw[:80])[::-1].hex():
                failures.append(f"{row['name']}: the hash is not the hash of the header")
            if scrypt_value(raw[:80]) > target(BITS):
                failures.append(f"{row['name']}: the scrypt digest is above the target")
    for message in failures:
        print('FAIL', message)
    if failures:
        return 1
    if not quiet:
        print(f'ok mined cases: {len(rows)} candidates at height {CASES_HEIGHT} on the made chain, each the block of '
              'its name and nonce, and each scrypt digest meets the target of 0x1e0ffff0')
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--mine', action='store_true', help='mine the chain once, outside CI')
    mode.add_argument('--check', nargs='?', const=str(DEFAULT), help='check a committed chain')
    mode.add_argument('--mine-cases', action='store_true', help='mine the cases once, outside CI')
    mode.add_argument('--check-cases', nargs='?', const=str(CASES_DEFAULT), help='check the committed cases')
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--output')
    args = parser.parse_args()
    if args.mine or args.mine_cases:
        if os.environ.get('CI'):
            parser.error('CI never mines (design record 0013, decision 16)')
        if not 1 <= args.workers <= 4:
            parser.error('at most four workers on the shared machine')
        if args.mine:
            args.output = args.output or str(DEFAULT)
            return mine(args)
        args.output = args.output or str(CASES_DEFAULT)
        return mine_cases(args)
    if args.check_cases:
        return check_cases(pathlib.Path(args.check_cases))
    return check(pathlib.Path(args.check))


if __name__ == '__main__':
    sys.exit(main())
