"""The check B2 of design record 0013, section 6.5: a candidate on Core's own node.

Usage:
  python3 -I scripts/campaign_node_blocks.py [--keep DIR] NODE ORACLE HARNESS

NODE is dogecoind of scripts/build_core_node.sh at the pin. The script runs exit conditions 2 and 3 of
stage 4. It starts a node on mainnet and one on regtest, each in a new data directory under build/, with
no peers and RPC on 127.0.0.1 only. It gives each node a made chain with `submitblock`, and then asks for
the verdict of each candidate with `getblocktemplate` in the mode `proposal`. That mode calls Core's
`TestBlockValidity` on the node's tip with `fCheckPOW` false (src/rpc/mining.cpp, lines 454 to 481, and
src/validation.cpp, lines 3412 to 3433). It returns the reject reason alone (src/rpc/mining.cpp, lines 326
to 339).

The made mainnet chain is the committed chain of scripts/made_chain.py: heights 1 to 30 on the mainnet
genesis block. The regtest chain holds legacy blocks to height 20. The script builds it, because the
regtest target accepts about half of all nonces (src/chainparams.cpp, line 446).

Each candidate has the reason of its site in Core's text, and the node must give that reason. On the
mainnet chain, the oracle and the Core harness also get the whole chain and the candidate in one
`block.validate` request from the empty coin set, and must give the same reason. The harness and the
oracle are mainnet programs, so the regtest candidates have the node and Core's text only.

`REQUIRED_CLASSES` lists the classes of exit condition 2 for each chain, and `CLASS_TABLE` lists, for
each class of section 5.3, what each chain can hold (exit condition 3). The script reads the classes of
section 5.3 from the design record, and fails when the table misses one or names another.

All citations refer to Dogecoin Core at e0a1c157791544e818c901bd9341896965afbf9d.
"""

import argparse
import hashlib
import json
import pathlib
import re
import signal
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import campaign  # noqa: E402
import campaign_production as cp  # noqa: E402
import made_chain as mc  # noqa: E402
import oracle_block_validate as obv  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
RECORD = ROOT / 'docs/design/0013-rejection-paths.md'
COIN = 100_000_000
# src/chainparams.cpp, lines 23 to 27: the genesis coinbase of every network.
GENESIS_SCRIPT_SIG = bytes.fromhex('04ffff001d0104') + mc.push(b'Nintondo')
GENESIS_OUTPUT = mc.push(bytes.fromhex(
    '040184710fa689ad5023690c80f3a49c8f13f8d45b8c857fbcbc8bc4a8e4d3eb4b'
    '10f4d4604fa08dce601aaf0f470216fe1b51850b4acf21b179c45070ac7b03a9')) + b'\xac'
# src/chainparams.cpp, lines 155 and 160 (mainnet), and 446 and 450 (regtest).
GENESIS = {'mainnet': dict(time=1386325540, nonce=99943, bits=0x1e0ffff0, hash=mc.GENESIS_HASH),
           'regtest': dict(time=1296688602, nonce=2, bits=0x207fffff,
                           hash='3d2160a3b5dc4a9d62e7e66a295f70313ac808440ef7400d6c0772171ce973a5')}
REGTEST_LAST = 19          # the chain; the candidates are at heights 19 and 20


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def merkle_root(txids: list[bytes]) -> bytes:
    level = list(txids)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def genesis(network: str) -> bytes:
    g = GENESIS[network]
    coinbase = (b'\x01\x00\x00\x00\x01' + bytes(32) + b'\xff' * 4 + mc.push(GENESIS_SCRIPT_SIG) + b'\xff' * 4
                + b'\x01' + (88 * COIN).to_bytes(8, 'little') + mc.push(GENESIS_OUTPUT) + bytes(4))
    raw = ((1).to_bytes(4, 'little') + bytes(32) + sha256d(coinbase) + g['time'].to_bytes(4, 'little')
           + g['bits'].to_bytes(4, 'little') + g['nonce'].to_bytes(4, 'little') + b'\x01' + coinbase)
    if sha256d(raw[:80])[::-1].hex() != g['hash']:
        raise ValueError(f'the {network} genesis block does not have its pinned hash')
    return raw


def block(prev: bytes, time_: int, bits: int, txs: list[bytes], nonce: int = 0) -> bytes:
    header = ((1).to_bytes(4, 'little') + prev + merkle_root([sha256d(tx) for tx in txs])
              + time_.to_bytes(4, 'little') + bits.to_bytes(4, 'little') + nonce.to_bytes(4, 'little'))
    assert len(txs) < 253
    return header + bytes([len(txs)]) + b''.join(txs)


def regtest_chain() -> list[bytes]:
    """Heights 0 to REGTEST_LAST. Each block has the made coinbase of its height and the lowest nonce whose
    scrypt digest meets 0x207fffff. Its time is 60 seconds after the block below, so the regtest rule of
    the minimum difficulty applies (src/pow.cpp, lines 52 to 60, and src/chainparams.cpp, line 396)."""
    g = GENESIS['regtest']
    chain = [genesis('regtest')]
    for height in range(1, REGTEST_LAST + 1):
        prev = sha256d(chain[-1][:80])
        nonce = 0
        while True:
            raw = block(prev, g['time'] + 60 * height, g['bits'], [mc.coinbase(height)], nonce)
            if mc.scrypt_value(raw[:80]) <= mc.target(g['bits']):
                break
            nonce += 1
        chain.append(raw)
    return chain


def mainnet_chain() -> list[bytes]:
    if mc.check(mc.DEFAULT) != 0:
        raise ValueError('the committed made chain fails its check')
    rows = json.loads(mc.DEFAULT.read_text())['blocks']
    return [genesis('mainnet')] + [bytes.fromhex(r['block_hex']) for r in rows]


def spend(outpoints: list[tuple[bytes, int]], value: int, lock_time: int = 0, sequence: int = 0xffffffff) -> bytes:
    """A transaction that spends OP_TRUE outputs with an empty scriptSig, and pays `value` to OP_TRUE."""
    inputs = b''.join(txid + n.to_bytes(4, 'little') + b'\x00' + sequence.to_bytes(4, 'little')
                      for txid, n in outpoints)
    return (b'\x01\x00\x00\x00' + bytes([len(outpoints)]) + inputs + b'\x01' + value.to_bytes(8, 'little')
            + mc.push(mc.OP_TRUE) + lock_time.to_bytes(4, 'little'))


def coinbase_of(chain: list[bytes], height: int) -> bytes:
    """The coinbase of a made block: its bytes after the header and the count of one."""
    raw = chain[height]
    assert raw[80] == 1
    return raw[81:]


def candidates(network: str, chain: list[bytes]) -> list[dict]:
    """The candidates of exit condition 2 on one chain, each with its expected reason and the site."""
    tip = chain[-1]
    height = len(chain)
    prev, time_ = sha256d(tip[:80]), int.from_bytes(tip[68:72], 'little') + 60
    bits = GENESIS[network]['bits']

    def made(txs, at_prev=prev, at_time=time_):
        return block(at_prev, at_time, bits, txs)

    def coin(h):
        return sha256d(coinbase_of(chain, h)), 0
    base = mc.coinbase(height)
    out = []
    if network == 'mainnet':
        # height 31; nCoinbaseMaturity is 30 below 145,000 (src/chainparams.cpp, line 92).
        out += [
            dict(name='mature-spend', cls=None, expected=None, site='accepted: a coinbase coin at depth 30',
                 raw=made([base, spend([coin(1)], COIN // 2)])),
            dict(name='premature-spend', cls='Coins and inputs', expected='bad-txns-premature-spend-of-coinbase',
                 site='src/validation.cpp:1433-1436, a coinbase coin at depth 29',
                 raw=made([base, spend([coin(2)], COIN // 2)])),
            dict(name='bip30', cls='BIP30 and BIP34', expected='bad-txns-BIP30',
                 site='src/validation.cpp:1882-1886, the unspent coinbase of height 5 again',
                 raw=made([coinbase_of(chain, 5)])),
            dict(name='cb-amount', cls='Subsidy and coinbase amount', expected='bad-cb-amount',
                 site='src/validation.cpp:1996-2001, a claim above the largest random subsidy of 1,000,000 DOGE '
                      '(src/dogecoin.cpp:138-141), with no fee',
                 raw=made([base[:-14] + (1_000_001 * COIN).to_bytes(8, 'little') + mc.push(mc.OP_TRUE) + bytes(4)])),
            dict(name='nonfinal', cls='Time and finality', expected='bad-txns-nonfinal',
                 site='src/validation.cpp:3139-3141, lock time 1,000 by height with sequence 0',
                 raw=made([base, spend([coin(1)], COIN // 2, lock_time=1000, sequence=0)])),
        ]
    else:
        # height 19, and 20 for late-legacy-block.
        out += [
            dict(name='next-block', cls=None, expected=None, site='accepted: the made block of height 19',
                 raw=None),
            dict(name='inputs-duplicate', cls='Transaction form', expected='bad-txns-inputs-duplicate',
                 site='src/validation.cpp:554-557 through CheckBlock, line 2984',
                 raw=made([base, spend([coin(1), coin(1)], COIN // 2)])),
            dict(name='cb-multiple', cls='Block structure and order', expected='bad-cb-multiple',
                 site='src/validation.cpp:2978-2980', raw=made([base, mc.coinbase(height + 1)])),
            dict(name='bip30', cls='BIP30 and BIP34', expected='bad-txns-BIP30',
                 site='src/validation.cpp:1882-1886, the unspent coinbase of height 5 again',
                 raw=made([coinbase_of(chain, 5)])),
            dict(name='late-legacy', cls='Header fields', expected='late-legacy-block', at=20,
                 site='src/validation.cpp:3073-3077 at height 20 (src/chainparams.cpp, line 432)', raw=None),
        ]
    return out


# Exit condition 2: one candidate of each of four classes on each chain.
REQUIRED_CLASSES = {
    'mainnet': ['Coins and inputs', 'BIP30 and BIP34', 'Subsidy and coinbase amount', 'Time and finality'],
    'regtest': ['Header fields', 'Transaction form', 'Block structure and order', 'BIP30 and BIP34'],
}

# Exit condition 3: what each chain can hold, for each class of section 5.3.
CLASS_TABLE = {
    'Header fields': dict(
        mainnet='bad-diffbits, time-too-old, time-too-new and bad-txnmrklroot. high-hash through submitblock only, '
                'because the proposal skips the proof of work',
        regtest='late-legacy-block at height 20, bad-diffbits, time-too-old, time-too-new and bad-txnmrklroot',
        not_comparable='mainnet: late-legacy-block, early-auxpow-block and bad-version. '
                       'regtest: early-auxpow-block and bad-version'),
    'Transaction form': dict(mainnet='all nine sites of CheckTransaction', regtest='all nine sites',
                             not_comparable=''),
    'Block structure and order': dict(mainnet='all its sites', regtest='all its sites', not_comparable=''),
    'Sizes': dict(mainnet='all its sites', regtest='all its sites', not_comparable=''),
    'Signature operations': dict(mainnet='both sites of bad-blk-sigops', regtest='both sites', not_comparable=''),
    'Coins and inputs': dict(
        mainnet='missing and spent coins, the sums of CheckTxInputs, coinbase coins at depth 29 and 30',
        regtest='missing and spent coins, the sums of CheckTxInputs',
        not_comparable='mainnet: depth 239 and 240. regtest: the coinbase maturity'),
    'Subsidy and coinbase amount': dict(
        mainnet='bad-cb-amount with the random subsidy', regtest='',
        not_comparable='mainnet: the heights on each side of 145,000 and of 600,000. regtest: the class'),
    'Scripts': dict(mainnet='both script sites on made coins, without BIP66 and BIP65',
                    regtest='both script sites on made coins, without BIP66 and BIP65',
                    not_comparable='both chains: a real signature, strict DER and OP_CHECKLOCKTIMEVERIFY from its height'),
    'BIP30 and BIP34': dict(mainnet='bad-txns-BIP30', regtest='bad-txns-BIP30',
                            not_comparable='both chains: bad-cb-height and the ancestor BIP34Hash'),
    'Time and finality': dict(mainnet='all its sites', regtest='all its sites', not_comparable=''),
    'Witness data': dict(mainnet='unexpected-witness', regtest='unexpected-witness', not_comparable=''),
    'Supplied state': dict(mainnet='', regtest='',
                           not_comparable='both chains: the class'),
    'Header index': dict(mainnet='', regtest='',
                         not_comparable='both chains: the class'),
}


def record_classes(text: str | None = None) -> list[str]:
    """The classes of the table of section 5.3 of the design record."""
    text = RECORD.read_text() if text is None else text
    section = text.split('### 5.3 Mutation classes', 1)[1].split('\n### ', 1)[0]
    return [m.group(1) for m in re.finditer(r'^\| ([A-Z][^|]*?) \| ', section, re.M) if m.group(1) != 'Class']


def check_table(classes: list[str], table: dict) -> list[str]:
    failures = [f'the class table misses {c!r}' for c in classes if c not in table]
    failures += [f'the class table names {c!r}, which section 5.3 does not have' for c in table if c not in classes]
    for c, row in table.items():
        if set(row) != {'mainnet', 'regtest', 'not_comparable'}:
            failures.append(f'the row {c!r} does not have the three columns')
        elif not row['mainnet'] and not row['regtest'] and not row['not_comparable']:
            failures.append(f'the row {c!r} is empty')
    return failures


def check_report(report: dict) -> list[str]:
    """The conditions of exit condition 2 on a report. None of the outcomes but agreement passes."""
    failures = []
    for network, required in REQUIRED_CLASSES.items():
        rows = report.get(network) or []
        for c in required:
            if not any(r.get('cls') == c for r in rows):
                failures.append(f'{network}: no candidate of the class {c!r}')
        if not any(r.get('cls') is None for r in rows):
            failures.append(f'{network}: no accepted control')
        for r in rows:
            name = f"{network} {r.get('name')}"
            if r.get('node') != r.get('expected') or 'node' not in r:
                failures.append(f"{name}: the node gives {r.get('node')!r}, and Core's text {r.get('expected')!r}")
            if network == 'mainnet':
                for program in ('harness', 'oracle'):
                    if r.get(program) != r.get('expected') or program not in r:
                        failures.append(f"{name}: the {program} gives {r.get(program)!r}, and Core's text "
                                        f"{r.get('expected')!r}")
        if not report.get(f'{network}_chain_accepted'):
            failures.append(f'{network}: the node did not accept every block of the made chain')
    return failures


def remaining(deadline: float, limit: float = 60) -> float:
    left = deadline - time.monotonic()
    if left <= 0:
        raise TimeoutError('the deadline of the replay passed')
    return min(limit, left)


def propose(node, raw: bytes):
    """The node's verdict on a candidate on its tip: None for acceptance, else the reason."""
    return node.rpc('getblocktemplate', {'mode': 'proposal', 'data': raw.hex()})


def submit_chain(node, chain: list[bytes], deadline: float) -> bool:
    for raw in chain[1:]:
        remaining(deadline)
        if node.rpc('submitblock', raw.hex()) is not None:
            return False
    return node.rpc('getblockcount') == len(chain) - 1 and node.rpc('getbestblockhash') == sha256d(chain[-1][:80])[::-1].hex()


def program_reason(program: str, chain: list[bytes], candidate: bytes, deadline: float):
    """The reason of the last record of one block.validate request from the empty set, or an error.

    The program runs through `campaign.execute`, in its own process group, which ends at the deadline
    and on a signal to the script, with every process that the program starts."""
    run = campaign.execute(program, [dict(obv.request(chain + [candidate]), id='b2')], remaining(deadline, 300))
    if 'error' in run:
        return f"error: {run['error']['code']} {run['error']['message']}"
    try:
        records = run['responses'][0]['ok']['blocks']
    except (KeyError, TypeError):
        return 'error: the response has no block records'
    if len(records) != len(chain) + 1 or not all(r['valid'] for r in records[:-1]):
        return 'error: the made chain is not accepted'
    return None if records[-1]['valid'] else records[-1]['reject_reason']


def replay(network: str, node_binary: str, workdir: pathlib.Path, programs: dict | None, deadline: float) -> dict:
    chain = mainnet_chain() if network == 'mainnet' else regtest_chain()
    report = {}
    with tempfile.TemporaryDirectory(prefix=f'{network}-', dir=workdir) as directory:
        with cp.Node(node_binary, directory, None if network == 'mainnet' else 0, remaining(deadline), network) as node:
            base = chain if network == 'mainnet' else chain[:-1]
            ok = submit_chain(node, base, deadline)
            report[f'{network}_chain_accepted'] = ok
            rows = []
            for c in candidates(network, base):
                if c['name'] == 'late-legacy':
                    continue
                raw = chain[-1] if c['name'] == 'next-block' else c['raw']
                rows.append(dict(c, raw=None, node=propose(node, raw), raw_hex=raw.hex()))
                if programs:
                    for program, path in programs.items():
                        rows[-1][program] = program_reason(path, base, raw, deadline)
            if network == 'regtest':
                ok = ok and node.rpc('submitblock', chain[-1].hex()) is None
                report[f'{network}_chain_accepted'] = ok
                tip = chain[-1]
                late = block(sha256d(tip[:80]), int.from_bytes(tip[68:72], 'little') + 60, GENESIS['regtest']['bits'],
                             [mc.coinbase(REGTEST_LAST + 1)])
                c = next(c for c in candidates(network, base) if c['name'] == 'late-legacy')
                rows.append(dict(c, raw=None, node=propose(node, late), raw_hex=late.hex()))
    report[network] = rows
    return report


def stop_on_signal(signum, frame):
    """On SIGTERM or SIGHUP: kill the process group of each active program, and raise, so that each
    `with` block stops its node. The node also has PR_SET_PDEATHSIG, so it ends with the script."""
    campaign.kill_active()
    raise cp.Terminated(f'signal {signum}')


def main() -> int:
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, stop_on_signal)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('node')
    parser.add_argument('oracle')
    parser.add_argument('harness')
    parser.add_argument('--seconds', type=float, default=600)
    parser.add_argument('--output', default=str(ROOT / 'build/campaign/node-replay/report.json'))
    args = parser.parse_args()
    deadline = time.monotonic() + args.seconds
    started = time.monotonic()
    workdir = ROOT / 'build/campaign/node-replay'
    workdir.mkdir(parents=True, exist_ok=True)
    failures = check_table(record_classes(), CLASS_TABLE)
    report = {}
    try:
        report.update(replay('mainnet', args.node, workdir, dict(harness=args.harness, oracle=args.oracle), deadline))
        report.update(replay('regtest', args.node, workdir, None, deadline))
    except (OSError, cp.RPCError, TimeoutError, ValueError, cp.Terminated) as error:
        failures.append(f'the replay did not run to its end: {error}')
    failures += check_report(report)
    pathlib.Path(args.output).write_text(json.dumps(dict(report, class_table=CLASS_TABLE, failures=failures),
                                                    indent=1) + '\n')
    for network in ('mainnet', 'regtest'):
        for r in report.get(network, []):
            print(network, r['name'], r.get('cls'), 'expected', r['expected'], 'node', r.get('node'),
                  *(f"{p} {r[p]}" for p in ('harness', 'oracle') if p in r))
    for f in failures:
        print('FAIL', f)
    print(f"{sum(len(report.get(n, [])) for n in ('mainnet', 'regtest'))} candidates, {len(failures)} failures "
          f"({time.monotonic() - started:.1f} s)")
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
