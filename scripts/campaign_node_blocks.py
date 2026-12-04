"""The check B2 of design record 0013, section 6.5: a candidate on Core's own node.

Usage:
  python3 -I scripts/campaign_node_blocks.py [--seconds S] [--output FILE] NODE ORACLE HARNESS
  python3 -I scripts/campaign_node_blocks.py --table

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
`block.validate` request from the empty coin set, and must give the same reason. The script checks each
of their responses in full before it reads the reason. The harness and the oracle are mainnet programs,
so the regtest candidates have the node and Core's text only.

`REQUIRED` lists the candidates of exit condition 2. For exit condition 3, `inventory()` lists each reject
site of the tables of sections 3.2 and 3.3 of the design record, and the contexts of section 5.3 that no
site names. `check_sites` requires the 47 sites that the record declares, and the same sites in
scripts/campaign_blocks.py. `SITE_TABLE` must have exactly one entry for each unit of the inventory and
each chain: the candidate that reaches it, or the lines of Core that make it unavailable. `--table` prints
it as the table of docs/campaign.md, and the run checks that table against the inventory.

The run has one deadline. Each node call gets at most the time left, no call or program starts after it,
and a run that ends after it fails. SIGINT, SIGTERM and SIGHUP kill each active program group and stop
each node.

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
import campaign_blocks as cb  # noqa: E402
import campaign_production as cp  # noqa: E402
import made_chain as mc  # noqa: E402
import oracle_block_validate as obv  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
RECORD = ROOT / 'docs/design/0013-rejection-paths.md'
COIN = 100_000_000
MAX_MONEY = 10_000_000_000 * COIN          # src/amount.h, line 32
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
OP_RETURN, OP_CHECKSIG = b'\x6a', b'\xac'


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def merkle_root(txids: list[bytes]) -> bytes:
    if not txids:
        return bytes(32)
    level = list(txids)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [sha256d(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def compact(n: int) -> bytes:
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def script_bytes(script: bytes) -> bytes:
    return compact(len(script)) + script


def genesis(network: str) -> bytes:
    g = GENESIS[network]
    coinbase = (b'\x01\x00\x00\x00\x01' + bytes(32) + b'\xff' * 4 + mc.push(GENESIS_SCRIPT_SIG) + b'\xff' * 4
                + b'\x01' + (88 * COIN).to_bytes(8, 'little') + mc.push(GENESIS_OUTPUT) + bytes(4))
    raw = ((1).to_bytes(4, 'little') + bytes(32) + sha256d(coinbase) + g['time'].to_bytes(4, 'little')
           + g['bits'].to_bytes(4, 'little') + g['nonce'].to_bytes(4, 'little') + b'\x01' + coinbase)
    if sha256d(raw[:80])[::-1].hex() != g['hash']:
        raise ValueError(f'the {network} genesis block does not have its pinned hash')
    return raw


def block(prev: bytes, time_: int, bits: int, txs: list[bytes], nonce: int = 0, root: bytes | None = None) -> bytes:
    """A legacy block of version 1. The Merkle root is of the transaction IDs, the hashes of the base
    serialization, unless `root` replaces it."""
    root = merkle_root([sha256d(base_form(tx)) for tx in txs]) if root is None else root
    header = ((1).to_bytes(4, 'little') + prev + root + time_.to_bytes(4, 'little')
              + bits.to_bytes(4, 'little') + nonce.to_bytes(4, 'little'))
    return header + compact(len(txs)) + b''.join(txs)


def tx(inputs: list[tuple], outputs: list[tuple], lock_time: int = 0, witness: list[bytes] | None = None) -> bytes:
    """A transaction of version 1. An input is (txid, n, scriptSig, sequence), and an output is
    (value, scriptPubKey). With `witness`, the first input has that witness stack in the extended form."""
    body = compact(len(inputs)) + b''.join(
        txid + n.to_bytes(4, 'little') + script_bytes(sig) + seq.to_bytes(4, 'little') for txid, n, sig, seq in inputs)
    body += compact(len(outputs)) + b''.join(
        value.to_bytes(8, 'little', signed=True) + script_bytes(spk) for value, spk in outputs)
    if witness is None:
        return b'\x01\x00\x00\x00' + body + lock_time.to_bytes(4, 'little')
    stacks = compact(len(witness)) + b''.join(script_bytes(item) for item in witness)
    stacks += b'\x00' * (len(inputs) - 1)
    return b'\x01\x00\x00\x00\x00\x01' + body + stacks + lock_time.to_bytes(4, 'little')


def base_form(raw: bytes) -> bytes:
    """The base serialization of a transaction that `tx` wrote, for its ID."""
    if raw[4:6] != b'\x00\x01':
        return raw
    # Only `tx` writes the extended form here: one witness item on the first input, none on the others.
    rest = raw[6:]
    reader = _Reader(rest)
    for _ in range(reader.compact()):
        reader.take(36)
        reader.take(reader.compact())
        reader.take(4)
    for _ in range(reader.compact()):
        reader.take(8)
        reader.take(reader.compact())
    body_end = reader.pos
    return raw[:4] + rest[:body_end] + raw[-4:]


class _Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def take(self, n):
        out = self.data[self.pos:self.pos + n]
        self.pos += n
        return out

    def compact(self):
        first = self.take(1)[0]
        if first < 0xfd:
            return first
        return int.from_bytes(self.take({0xfd: 2, 0xfe: 4, 0xff: 8}[first]), 'little')


def coinbase(height: int, value: int = COIN, spk: bytes = mc.OP_TRUE, script_sig: bytes | None = None,
             sequence: int = 0xffffffff, lock_time: int = 0) -> bytes:
    """A coinbase. By default it is the made coinbase of its height (scripts/made_chain.py)."""
    sig = (mc.push(mc.script_num(height)) + mc.push(mc.TAG)) if script_sig is None else script_sig
    return tx([(bytes(32), 0xffffffff, sig, sequence)], [(value, spk)], lock_time)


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


def coinbase_of(chain: list[bytes], height: int) -> bytes:
    """The coinbase of a made block: its bytes after the header and the count of one."""
    raw = chain[height]
    assert raw[80] == 1
    return raw[81:]


def p2sh(redeem: bytes) -> bytes:
    return b'\xa9\x14' + hashlib.new('ripemd160', hashlib.sha256(redeem).digest()).digest() + b'\x87'


def push_data2(data: bytes) -> bytes:
    return b'\x4d' + len(data).to_bytes(2, 'little') + data


def sized_coinbase(height: int, size: int) -> bytes:
    """A block body of one coinbase whose block has exactly `size` base bytes: its one output script is
    OP_0 bytes, which hold no signature operation."""
    empty = 80 + 1 + len(coinbase(height, spk=b''))
    pad = size - empty
    for width in (5, 3, 1):
        if len(compact(pad - width + 1)) == width:
            return coinbase(height, spk=bytes(pad - width + 1))
    raise ValueError(size)


def candidates(network: str, chain: list[bytes], now: int | None = None) -> list[dict]:
    """The candidates on one chain, each with its class, its site, the reason of Core's text and its bytes.
    `required` marks the candidates of exit condition 2. A control has the class None and the reason None.
    `now` is the time of the clock for `time-too-new`; the programs get an adjusted time below it."""
    now = int(time.time()) if now is None else now
    tip = chain[-1]
    height = len(chain)
    prev, time_ = sha256d(tip[:80]), int.from_bytes(tip[68:72], 'little') + 60
    times = sorted(int.from_bytes(b[68:72], 'little') for b in chain[-11:])
    median = times[len(times) // 2]           # src/chain.h, GetMedianTimePast
    bits = GENESIS[network]['bits']
    base = coinbase(height)
    missing = (sha256d(b'no such transaction'), 0)

    def made(txs, **kw):
        return block(prev, kw.pop('at_time', time_), kw.pop('bits', bits), txs, **kw)

    def coin(h):
        return sha256d(coinbase_of(chain, h)), 0

    def spend(outpoint, value, sig=b'', seq=0xffffffff, lock_time=0):
        return tx([(*outpoint, sig, seq)], [(value, mc.OP_TRUE)], lock_time)

    def case(name, cls, site, expected, raw, required=False, **extra):
        return dict(name=name, cls=cls, site=site, expected=expected, raw=raw, required=required, **extra)

    funder = spend(coin(1), COIN // 2)
    # 39 P2SH outputs of the candidate's coinbase, each with a redeem script of 520 operations, and one
    # transaction that spends them: 39 * 520 * 4 = 81,120 > 80,000, with no legacy operation.
    redeem = OP_CHECKSIG * 520
    p2sh_base = tx([(bytes(32), 0xffffffff, mc.push(mc.script_num(height)) + mc.push(mc.TAG), 0xffffffff)],
                   [(1, p2sh(redeem))] * 39)
    p2sh_spend = tx([(sha256d(p2sh_base), i, push_data2(redeem), 0xffffffff) for i in range(39)], [(1, mc.OP_TRUE)])
    out = [
        # Header fields
        case('diffbits', 'Header fields', 'src/validation.cpp:3089-3090', 'bad-diffbits', made([base], bits=bits + 1)),
        case('time-too-old', 'Header fields', 'src/validation.cpp:3103-3104, the time of the median', 'time-too-old',
             made([base], at_time=median)),
        case('time-too-new', 'Header fields', 'src/validation.cpp:3107-3108, 600 seconds after the limit',
             'time-too-new', made([base], at_time=now + 7200 + 600), adjusted_time=now),
        case('merkle-root', 'Header fields', 'src/validation.cpp:2955-2956', 'bad-txnmrklroot',
             made([base], root=bytes(32))),
        # Transaction form: CheckBlock calls CheckTransaction on each transaction (lines 2983 to 2986)
        case('vin-empty', 'Transaction form', 'src/validation.cpp:530-531', 'bad-txns-vin-empty',
             made([base, b'\x01\x00\x00\x00\x00\x00' + bytes(4)])),
        case('vout-empty', 'Transaction form', 'src/validation.cpp:532-533', 'bad-txns-vout-empty',
             made([base, tx([(*missing, b'', 0xffffffff)], [])])),
        case('vout-negative', 'Transaction form', 'src/validation.cpp:542-543', 'bad-txns-vout-negative',
             made([base, spend(missing, -1)])),
        case('vout-toolarge', 'Transaction form', 'src/validation.cpp:544-545', 'bad-txns-vout-toolarge',
             made([base, spend(missing, MAX_MONEY + 1)])),
        case('txouttotal-toolarge', 'Transaction form', 'src/validation.cpp:547-548', 'bad-txns-txouttotal-toolarge',
             made([base, tx([(*missing, b'', 0xffffffff)], [(MAX_MONEY, mc.OP_TRUE), (MAX_MONEY, mc.OP_TRUE)])])),
        case('inputs-duplicate', 'Transaction form', 'src/validation.cpp:552-557 through CheckBlock, line 2984',
             'bad-txns-inputs-duplicate', made([base, tx([(*coin(1), b'', 0xffffffff)] * 2, [(COIN // 2, mc.OP_TRUE)])]),
             required=network == 'regtest'),
        case('cb-length-1', 'Transaction form', 'src/validation.cpp:563-564, a script of 1 byte', 'bad-cb-length',
             made([coinbase(height, script_sig=b'\x51')])),
        case('cb-length-101', 'Transaction form', 'src/validation.cpp:563-564, a script of 101 bytes',
             'bad-cb-length', made([coinbase(height, script_sig=mc.push(mc.script_num(height)) + bytes(101 - 2))])),
        case('prevout-null', 'Transaction form', 'src/validation.cpp:568-570', 'bad-txns-prevout-null',
             made([base, tx([(*missing, b'', 0xffffffff), (bytes(32), 0xffffffff, b'', 0xffffffff)],
                            [(1, mc.OP_TRUE)])])),
        # Block structure and order
        case('no-transaction', 'Block structure and order', 'src/validation.cpp:2972-2973, no transaction',
             'bad-blk-length', made([])),
        case('cb-missing', 'Block structure and order', 'src/validation.cpp:2976-2977', 'bad-cb-missing',
             made([spend(missing, 1)])),
        case('cb-multiple', 'Block structure and order', 'src/validation.cpp:2978-2980', 'bad-cb-multiple',
             made([base, coinbase(height + 1)]), required=network == 'regtest'),
        case('duplicate-tail', 'Block structure and order', 'src/validation.cpp:2961-2962, CVE-2012-2459',
             'bad-txns-duplicate', made([base, spend(missing, 1), spend(missing, 2), spend(missing, 2)])),
        case('spend-before-funder', 'Block structure and order', 'src/validation.cpp:1944-1946, the spender first',
             'bad-txns-inputs-missingorspent', made([base, spend((sha256d(funder), 0), COIN // 4), funder])),
        # Sizes
        case('size-1000001', 'Sizes', 'src/validation.cpp:2972-2973, 1,000,001 base bytes', 'bad-blk-length',
             made([sized_coinbase(height, 1_000_001)])),
        case('size-1000000', None, 'accepted: a block of exactly 1,000,000 base bytes', None,
             made([sized_coinbase(height, 1_000_000)])),
        # Signature operations
        case('sigops-checkblock', 'Signature operations', 'src/validation.cpp:2989-2994, 20,001 legacy operations',
             'bad-blk-sigops', made([coinbase(height, spk=OP_CHECKSIG * 20_001)])),
        case('sigops-20000', None, 'accepted: 20,000 legacy operations', None,
             made([coinbase(height, spk=OP_CHECKSIG * 20_000)])),
        case('sigops-p2sh', 'Signature operations', 'src/validation.cpp:1966-1969, 39 P2SH inputs of 520 '
             'operations each on outputs of the coinbase. The count precedes CheckInputs (line 1978), which '
             'would reject the spend of the coinbase', 'bad-blk-sigops', made([p2sh_base, p2sh_spend])),
        # Coins and inputs
        case('missing-coin', 'Coins and inputs', 'src/validation.cpp:1944-1946', 'bad-txns-inputs-missingorspent',
             made([base, spend(missing, 1)])),
        # Time and finality: a coinbase is final only by its lock time or its sequence (IsFinalTx)
        case('nonfinal-height-coinbase', 'Time and finality', 'src/validation.cpp:3139-3141, a coinbase with lock '
             'time at its height and sequence 0', 'bad-txns-nonfinal',
             made([coinbase(height, sequence=0, lock_time=height)])),
        case('nonfinal-time-coinbase', 'Time and finality', 'src/validation.cpp:3139-3141, a coinbase with lock '
             'time at the block time and sequence 0', 'bad-txns-nonfinal',
             made([coinbase(height, sequence=0, lock_time=time_)])),
        # Witness data
        case('witness', 'Witness data', 'src/validation.cpp:3184-3187', 'unexpected-witness',
             made([base, tx([(*missing, b'', 0xffffffff)], [(1, mc.OP_TRUE)], witness=[b'\x01'])])),
        # BIP30
        case('bip30', 'BIP30 and BIP34', 'src/validation.cpp:1882-1886, the unspent coinbase of height 5 again',
             'bad-txns-BIP30', made([coinbase_of(chain, 5)]), required=True),
    ]
    if network == 'mainnet':
        # Height 31. nCoinbaseMaturity is 30 below 145,000 (src/chainparams.cpp, line 92).
        out += [
            case('mature-spend', None, 'accepted: a coinbase coin at depth 30', None,
                 made([base, spend(coin(1), COIN // 2)]), required=True),
            case('premature-spend', 'Coins and inputs', 'src/validation.cpp:1433-1436, a coinbase coin at depth 29',
                 'bad-txns-premature-spend-of-coinbase', made([base, spend(coin(2), COIN // 2)]), required=True),
            case('in-belowout', 'Coins and inputs', 'src/validation.cpp:1447-1449, 1 DOGE in and 2 DOGE out',
                 'bad-txns-in-belowout', made([base, spend(coin(1), 2 * COIN)])),
            case('cb-amount', 'Subsidy and coinbase amount', 'src/validation.cpp:1996-2001, 1,000,001 DOGE, above '
                 'the largest random subsidy of 1,000,000 DOGE (src/dogecoin.cpp:138-141), with no fee',
                 'bad-cb-amount', made([coinbase(height, value=1_000_001 * COIN)]), required=True),
            case('nonfinal', 'Time and finality', 'src/validation.cpp:3139-3141, lock time 1,000 by height with '
                 'sequence 0', 'bad-txns-nonfinal', made([base, spend(coin(1), COIN // 2, seq=0, lock_time=1000)]),
                 required=True),
            case('script-op-return', 'Scripts', 'src/validation.cpp:1512, the scriptSig OP_RETURN on a coin of '
                 'OP_TRUE', 'mandatory-script-verify-flag-failed (OP_RETURN was encountered)',
                 made([base, spend(coin(1), COIN // 2, sig=OP_RETURN)])),
        ]
    else:
        # Height 19. Every coin of the chain is a coinbase at depth below 60 (src/chainparams.cpp, line 423).
        # The subsidy is 500,000 DOGE below the halving at 150 (src/chainparams.cpp, lines 384, 422 and 425, and
        # src/dogecoin.cpp, lines 142 to 144).
        out += [
            case('next-block', None, 'accepted: the made block of height 19', None, None, required=True),
            case('premature-spend', 'Coins and inputs', 'src/validation.cpp:1433-1436, a coinbase coin at depth 18',
                 'bad-txns-premature-spend-of-coinbase', made([base, spend(coin(1), COIN // 2)])),
            case('cb-amount', 'Subsidy and coinbase amount', 'src/validation.cpp:1996-2001, 500,000 DOGE and 1 koinu',
                 'bad-cb-amount', made([coinbase(height, value=500_000 * COIN + 1)])),
            case('cb-amount-exact', None, 'accepted: a coinbase of exactly 500,000 DOGE', None,
                 made([coinbase(height, value=500_000 * COIN)])),
            case('late-legacy', 'Header fields', 'src/validation.cpp:3073-3077 at height 20 (src/chainparams.cpp, '
                 'line 432)', 'late-legacy-block', None, required=True, at=20),
        ]
    return out


# Exit condition 2: one candidate of each of four classes on each chain, and a control.
REQUIRED = {
    'mainnet': {'Coins and inputs': 'premature-spend', 'BIP30 and BIP34': 'bip30',
                'Subsidy and coinbase amount': 'cb-amount', 'Time and finality': 'nonfinal'},
    'regtest': {'Header fields': 'late-legacy', 'Transaction form': 'inputs-duplicate',
                'Block structure and order': 'cb-multiple', 'BIP30 and BIP34': 'bip30'},
}
CONTROLS = {'mainnet': 'mature-spend', 'regtest': 'next-block'}


def _both(entry):
    """One entry for both chains: a candidate name, or an ('unavailable', reason) pair."""
    entry = ('case', entry) if isinstance(entry, str) else entry
    return dict(mainnet=entry, regtest=entry)


def _unavailable(reason):
    return ('unavailable', reason)


# The inventory of exit condition 3, independent of the table below. It holds a unit for each reject site of
# sections 3.2 and 3.3 of the design record, as campaign_blocks.SITES and campaign_blocks.OUT_OF_SCOPE give
# them with their lines of src/validation.cpp. A site with conditions that a request reaches alone
# (campaign_blocks.CONDITIONS) has a unit for each condition instead. The units of CONTEXTS are the contexts
# of section 5.3 that no site names. SITE_CLASSES gives the classes of section 5.3 of each site.
SITE_CLASSES = {
    'bad-txns-vin-empty': ('Transaction form',), 'bad-txns-vout-empty': ('Transaction form',),
    'bad-txns-oversize': ('Transaction form',), 'bad-txns-vout-negative': ('Transaction form',),
    'bad-txns-vout-toolarge': ('Transaction form',), 'bad-txns-txouttotal-toolarge': ('Transaction form',),
    'bad-txns-inputs-duplicate': ('Transaction form',), 'bad-cb-length': ('Transaction form',),
    'bad-txns-prevout-null': ('Transaction form',), 'high-hash': ('Header fields',),
    'bad-txnmrklroot': ('Header fields', 'Block structure and order'),
    'bad-txns-duplicate': ('Block structure and order',), 'bad-cb-missing': ('Block structure and order',),
    'bad-cb-multiple': ('Block structure and order',), 'bad-blk-sigops': ('Signature operations',),
    'late-legacy-block': ('Header fields',), 'early-auxpow-block': ('Header fields',),
    'bad-diffbits': ('Header fields',), 'bad-fork-prior-to-checkpoint': ('Header index',),
    'time-too-old': ('Header fields', 'Time and finality'), 'time-too-new': ('Header fields', 'Time and finality'),
    'bad-version': ('Header fields',), 'bad-txns-nonfinal': ('Time and finality',),
    'bad-cb-height': ('BIP30 and BIP34',), 'unexpected-witness': ('Witness data',),
    'bad-blk-weight': ('Sizes',), 'bad-txns-BIP30': ('BIP30 and BIP34',),
    'bad-txns-inputs-missingorspent': ('Block structure and order', 'Coins and inputs'),
    'bad-cb-amount': ('Subsidy and coinbase amount',), 'bad-txns-premature-spend-of-coinbase': ('Coins and inputs',),
    'bad-txns-inputvalues-outofrange': ('Coins and inputs',), 'bad-txns-in-belowout': ('Coins and inputs',),
    'non-mandatory-script-verify-flag': ('Scripts',), 'mandatory-script-verify-flag-failed': ('Scripts',),
    'duplicate': ('Header index',), 'bad-prevblk': ('Header index',),
    'bad-witness-nonce-size': ('Witness data',), 'bad-witness-merkle-match': ('Witness data',),
    'bad-txns-fee-negative': ('Coins and inputs',), 'bad-txns-fee-outofrange': ('Coins and inputs',),
}
# bad-blk-length tests two conditions, and section 5.3 puts each in its own class.
CONDITION_CLASSES = {'bad-blk-length@2973: no transaction': ('Block structure and order',),
                     'bad-blk-length@2973: base size above 1,000,000 bytes': ('Sizes',)}
CONTEXTS = {
    'bad-txns-premature-spend-of-coinbase@1436 at depth 239 and 240': ('Coins and inputs',),
    'bad-cb-amount@2001 at the heights on each side of 145,000 and 600,000': ('Subsidy and coinbase amount',),
    'bad-txns-BIP30@1886 under the ancestor BIP34Hash': ('BIP30 and BIP34',),
    'the sites of ConnectBlock and ContextualCheckBlockHeader on a supplied state': ('Supplied state',),
}


# The sites with an empty reason have their classes by site.
UNIT_CLASSES = {'(empty reason)@1420': ('Coins and inputs',), '(empty reason)@2004': ('Scripts',)}
REASON = re.compile(r'`([a-z][A-Za-z0-9]*(?:-[A-Za-z0-9]+)+)`')
CODE = re.compile(r'`([^`]+)`')
NUMBERS = {'seven': 7, 'forty': 40}


def site_key(reason: str, line: int) -> str:
    return f'{reason or "(empty reason)"}@{line}'


def record_sites(text: str | None = None) -> tuple[dict[str, tuple[str, int]], list[str]]:
    """The reject sites of the tables of sections 3.2 and 3.3 of the design record, each as key ->
    (reason, line), and the faults of the tables against the counts that the record declares."""
    text = RECORD.read_text() if text is None else text
    faults = []
    targeted = text.split('### 3.2 Reject sites', 1)[1].split('\n### ', 1)[0]
    scope = text.split('### 3.3 Sites out of scope', 1)[1].split('\n### ', 1)[0]
    sites = {}
    for line in targeted.splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) == 5 and cells[2].isdigit():
            # The reason cell is one code span. A reason with a variable part ends at its parenthesis.
            code = CODE.findall(cells[1])
            reason = code[0].split('(')[0].strip() if code else ''
            sites[site_key(reason, int(cells[2]))] = (reason, int(cells[2]))
    count = len(sites)
    for line in scope.splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) == 3 and re.fullmatch(r'\d+(, \d+)*', cells[1]):
            numbers = [int(n) for n in cells[1].split(', ')]
            reasons = REASON.findall(cells[0]) or [''] * len(numbers)
            if len(reasons) != len(numbers):
                faults.append(f'section 3.3: the row {cells[0]!r} has {len(reasons)} reasons and {len(numbers)} lines')
            for reason, number in zip(reasons, numbers):
                sites[site_key(reason, number)] = (reason, number)
    declared = re.search(r'Together they have (\d+) reject sites', targeted)
    target = re.search(r'The search targets (\d+) of them', targeted)
    skipped = re.search(r'does not target (\w+) sites', scope)
    if not (declared and target and skipped):
        return sites, faults + ['the record does not declare its counts of sites']
    total, aimed, out = int(declared.group(1)), int(target.group(1)), NUMBERS.get(skipped.group(1), -1)
    if count != aimed:
        faults.append(f'section 3.2 has {count} rows, and the record declares {aimed}')
    if len(sites) - count != out:
        faults.append(f'section 3.3 has {len(sites) - count} sites, and the record declares {out}')
    if len(sites) != total or aimed + out != total:
        faults.append(f'the tables have {len(sites)} sites, and the record declares {total}')
    return sites, faults


def check_sites(text: str | None = None, scripted: dict | None = None) -> list[str]:
    """The sites of the record's tables are the sites of campaign_blocks.SITES and OUT_OF_SCOPE_SITES, by
    reason and line, and their number is the number that the record declares."""
    sites, faults = record_sites(text)
    scripted = scripted if scripted is not None else {**{k: (s[1], s[2]) for k, s in cb.SITES.items()},
                                                      **{k: (s[1], s[2]) for k, s in cb.OUT_OF_SCOPE_SITES.items()}}
    mine = {site_key(r, n) for r, n in scripted.values()}
    faults += [f'the record has the site {k}, and campaign_blocks does not' for k in sites if k not in mine]
    faults += [f'campaign_blocks has the site {k}, and the record does not' for k in mine if k not in sites]
    return faults


def inventory(text: str | None = None) -> dict[str, dict]:
    """Each unit of exit condition 3 with its reason, its line of src/validation.cpp and its classes. The
    sites come from the tables of sections 3.2 and 3.3 of the design record, not from the table below."""
    units = {}
    sites, _ = record_sites(text)
    for key, (reason, line) in sites.items():
        for unit in [f'{key}: {c}' for c in cb.CONDITIONS.get(key, ())] or [key]:
            units[unit] = dict(reason=reason, line=line,
                               classes=CONDITION_CLASSES.get(unit) or UNIT_CLASSES.get(key) or SITE_CLASSES[reason])
    for unit, classes in CONTEXTS.items():
        reason, line = re.match(r'([a-z][\w-]*)@(\d+)', unit).groups() if '@' in unit else (None, None)
        units[unit] = dict(reason=reason, line=int(line) if line else None, classes=classes)
    return units


IMMATURE = _unavailable('each coin that a candidate can spend is a coinbase coin below depth 60 '
                        '(src/chainparams.cpp:423), or comes from a spend of one. CheckTxInputs '
                        'rejects such a spend at src/validation.cpp:1433-1436, before this test')
LATE_LEGACY = _unavailable('src/validation.cpp:3073-3077. The chain holds legacy blocks only')
EARLY_AUXPOW = _unavailable('src/validation.cpp:3082-3086. The chain holds legacy blocks only')
NODE_STATE = _unavailable('TestBlockValidity judges a candidate on the node\'s own tip and coins '
                          '(src/validation.cpp:3412-3419), so no request supplies a chain or a coin set')
NO_INDEX = _unavailable('the proposal takes a candidate on the tip (src/rpc/mining.cpp:475-478), and '
                        'TestBlockValidity calls no AcceptBlockHeader (src/validation.cpp:3412-3433)')
NO_SEGWIT = _unavailable('these checks run only when SegWit is ACTIVE (src/validation.cpp:3164). A deployment '
                         'changes state at the end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on '
                         'mainnet and 720 on regtest (src/chainparams.cpp:97 and 399), above both chains')

# Exit condition 3: for each unit of the inventory and each chain, the candidate that reaches it, or the
# reason, with Core's lines, why the chain cannot reach it through the proposal.
SITE_TABLE = {
    'bad-txns-vin-empty@531': _both('vin-empty'),
    'bad-txns-vout-empty@533': _both('vout-empty'),
    'bad-txns-oversize@536': _both(_unavailable(
        'a transaction above 1,000,000 base bytes makes its block larger, and CheckBlock rejects the block '
        'with bad-blk-length (src/validation.cpp:2972-2973) before CheckTransaction (line 2984)')),
    'bad-txns-vout-negative@543': _both('vout-negative'),
    'bad-txns-vout-toolarge@545': _both('vout-toolarge'),
    'bad-txns-txouttotal-toolarge@548': _both('txouttotal-toolarge'),
    'bad-txns-inputs-duplicate@557': _both('inputs-duplicate'),
    'bad-cb-length@564: script below 2 bytes': _both('cb-length-1'),
    'bad-cb-length@564: script above 100 bytes': _both('cb-length-101'),
    'bad-txns-prevout-null@570': _both('prevout-null'),
    'high-hash@2934': _both(_unavailable('the proposal calls TestBlockValidity with fCheckPOW false '
                                         '(src/rpc/mining.cpp:480)')),
    'bad-txnmrklroot@2956': _both('merkle-root'),
    'bad-txns-duplicate@2962': _both('duplicate-tail'),
    'bad-blk-length@2973: no transaction': _both('no-transaction'),
    'bad-blk-length@2973: base size above 1,000,000 bytes': _both('size-1000001'),
    'bad-cb-missing@2977': _both('cb-missing'),
    'bad-cb-multiple@2980': _both('cb-multiple'),
    'bad-blk-sigops@2994': _both('sigops-checkblock'),
    'late-legacy-block@3077': dict(mainnet=LATE_LEGACY, regtest=('case', 'late-legacy')),
    'early-auxpow-block@3086': _both(EARLY_AUXPOW),
    'bad-diffbits@3090': _both('diffbits'),
    'bad-fork-prior-to-checkpoint@3099': dict(
        mainnet=_unavailable('the last checkpoint in the index is the genesis block, because the next is at '
                             'height 104,679 (src/chainparams.cpp:182-183 and src/validation.cpp:3093-3099)'),
        regtest=_unavailable('the regtest checkpoint is the genesis block alone (src/chainparams.cpp:461-463 '
                             'and src/validation.cpp:3093-3099)')),
    'time-too-old@3104': _both('time-too-old'),
    'time-too-new@3108': _both('time-too-new'),
    'bad-version@3115: base version below 3 from BIP66Height': dict(
        mainnet=_unavailable('BIP66 starts at height 1,034,383 (src/chainparams.cpp:87)'),
        regtest=_unavailable('BIP66 starts at height 1,251 (src/chainparams.cpp:391)')),
    'bad-version@3115: base version below 4 from BIP65Height': dict(
        mainnet=_unavailable('BIP65 starts at height 3,464,751 (src/chainparams.cpp:86)'),
        regtest=_unavailable('BIP65 starts at height 1,351 (src/chainparams.cpp:390)')),
    'bad-txns-nonfinal@3141': _both('nonfinal-height-coinbase'),
    'bad-cb-height@3151: scriptSig shorter than the height push': dict(
        mainnet=_unavailable('BIP34 starts at height 1,034,383 (src/chainparams.cpp:84)'),
        regtest=_unavailable('BIP34 starts at height 100,000,000 (src/chainparams.cpp:388)')),
    'bad-cb-height@3151: scriptSig without the height push as its prefix': dict(
        mainnet=_unavailable('BIP34 starts at height 1,034,383 (src/chainparams.cpp:84)'),
        regtest=_unavailable('BIP34 starts at height 100,000,000 (src/chainparams.cpp:388)')),
    'unexpected-witness@3187': _both('witness'),
    'bad-blk-weight@3199': _both(_unavailable(
        'without witness data the weight is 4 times the base size, which CheckBlock bounds by 1,000,000 '
        '(src/validation.cpp:2972-2973). Witness data gives unexpected-witness first (lines 3184-3187 before '
        '3198-3199), because SegWit is not active')),
    'bad-txns-BIP30@1886': _both('bip30'),
    'bad-txns-inputs-missingorspent@1946': _both('missing-coin'),
    'bad-blk-sigops@1969': _both('sigops-p2sh'),
    'bad-cb-amount@2001': _both('cb-amount'),
    'bad-txns-premature-spend-of-coinbase@1436': _both('premature-spend'),
    'bad-txns-inputvalues-outofrange@1443: sum of the inputs outside MoneyRange': dict(
        mainnet=_unavailable('each made coin holds 1 DOGE (scripts/made_chain.py). A coin of the candidate\'s '
                             'coinbase is immature, and CheckTxInputs rejects its spend (src/validation.cpp:'
                             '1433-1436) before it adds the value (lines 1441-1443). Any other coin of the '
                             'candidate holds at most the made coins that it spends, far below MAX_MONEY '
                             '(src/amount.h:32)'),
        regtest=IMMATURE),
    'bad-txns-in-belowout@1448': dict(mainnet=('case', 'in-belowout'), regtest=IMMATURE),
    'non-mandatory-script-verify-flag@1503': _both(_unavailable(
        'the block flags are P2SH alone below the BIP66 and BIP65 heights (src/validation.cpp:1892-1904). The '
        'retry of lines 1493-1503 needs a flag of STANDARD_NOT_MANDATORY_VERIFY_FLAGS, so it never runs')),
    'mandatory-script-verify-flag-failed@1512': dict(mainnet=('case', 'script-op-return'), regtest=IMMATURE),
    'duplicate@3220': _both(NO_INDEX),
    'bad-prevblk@3231': _both(NO_INDEX),
    'bad-prevblk@3234': _both(NO_INDEX),
    'bad-prevblk@3253': _both(NO_INDEX),
    'bad-witness-nonce-size@3173': _both(NO_SEGWIT),
    'bad-witness-merkle-match@3177': _both(NO_SEGWIT),
    '(empty reason)@1420': _both(_unavailable(
        'ConnectBlock makes the same test first, and rejects with bad-txns-inputs-missingorspent '
        '(src/validation.cpp:1419-1420 and 1944-1946)')),
    'bad-txns-nonfinal@1958': _both(_unavailable(
        'without LOCKTIME_VERIFY_SEQUENCE the sequence locks constrain nothing (src/validation.cpp:322-331). '
        'ConnectBlock sets it only for an active CSV state (lines 1905-1911). A deployment changes state at the '
        'end of a period (src/versionbits.cpp:30-33), of 10,080 blocks on mainnet and 720 on regtest '
        '(src/chainparams.cpp:97 and 399), above both chains')),
    '(empty reason)@2004': _both(_unavailable(
        'it follows a queued script check (src/validation.cpp:2003-2004). The node runs with -par=1, so it has '
        'no check thread (src/init.cpp:975-979), the queue is null (src/validation.cpp:1924), and CheckInputs '
        'runs each check itself (line 1492)')),
    'bad-txns-fee-negative@1454': _both(_unavailable(
        'line 1447 returns first when the inputs are below the outputs, so the fee of line 1452 is never '
        'negative (src/validation.cpp:1447-1454)')),
    'bad-txns-fee-outofrange@1457': _both(_unavailable(
        'the fee is at most the sum of the inputs, which line 1442 bounds by MAX_MONEY, and it is not '
        'negative (src/validation.cpp:1441-1457)')),
    'bad-txns-premature-spend-of-coinbase@1436 at depth 239 and 240': dict(
        mainnet=_unavailable('the maturity of 240 applies to coins from height 145,000 '
                             '(src/chainparams.cpp:127 and 131)'),
        regtest=_unavailable('the regtest maturity is 60 (src/chainparams.cpp:423)')),
    'bad-cb-amount@2001 at the heights on each side of 145,000 and 600,000': _both(_unavailable(
        'the subsidy changes at those heights (src/chainparams.cpp:127-128, src/dogecoin.cpp:129-148), and the '
        'chains end below them')),
    'bad-txns-BIP30@1886 under the ancestor BIP34Hash': _both(_unavailable(
        'the skip needs the ancestor at the BIP34 height (src/validation.cpp:1869-1879), above the end of the '
        'chain')),
    'the sites of ConnectBlock and ContextualCheckBlockHeader on a supplied state': _both(NODE_STATE),
}
CITATION = re.compile(r'src/[\w/.]+:\d+(-\d+)?|scripts/made_chain\.py')
RECORD_SITE = re.compile(r'`((?:bad|time|late|early|high|unexpected)-[a-z0-9-]+)`')
DOCS = ROOT / 'docs/campaign.md'
TABLE_HEADER = '| Site | Classes | Made mainnet chain | Regtest chain |'


def record_classes(text: str | None = None) -> dict[str, list[str]]:
    """The classes of the table of section 5.3 of the design record, each with the sites that it names."""
    text = RECORD.read_text() if text is None else text
    section = text.split('### 5.3 Mutation classes', 1)[1].split('\n### ', 1)[0]
    out = {}
    for line in section.splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) == 3 and cells[0] not in ('Class', '---') and cells[0][:1].isupper():
            out[cells[0]] = RECORD_SITE.findall(cells[2])
    return out


def check_inventory(classes: dict[str, list[str]], units: dict[str, dict]) -> list[str]:
    """Each class of section 5.3 has a unit, each reason that it names is the reason of one of its units,
    and each unit's classes are classes of the record."""
    failures = []
    for c, named in classes.items():
        mine = [u for u in units.values() if c in u['classes']]
        if not mine:
            failures.append(f'the inventory has no unit of the class {c!r}')
        for reason in named:
            if not any(u['reason'] == reason for u in mine):
                failures.append(f'the inventory has no unit of {reason} in the class {c!r}')
    for name, u in units.items():
        for c in u['classes']:
            if c not in classes:
                failures.append(f'{name}: the class {c!r} is not in section 5.3')
    return failures


def check_table(units: dict[str, dict], table: dict, cases: dict[str, set[str]]) -> list[str]:
    """The table has exactly one entry for each unit of the inventory and each chain, and no other. Each
    entry names a candidate of its chain, or a reason with a citation."""
    failures = [f'the table has no entry for {u}' for u in units if u not in table]
    failures += [f'the table has an entry for {u}, which the inventory does not have' for u in table if u not in units]
    for unit, entry in table.items():
        if not isinstance(entry, dict) or set(entry) != {'mainnet', 'regtest'}:
            failures.append(f'{unit}: not exactly one entry for each chain')
            continue
        for network, value in entry.items():
            if not (isinstance(value, tuple) and len(value) == 2):
                failures.append(f'{unit} / {network}: {value!r} is no entry')
                continue
            kind, text = value
            if kind == 'case' and text not in cases.get(network, set()):
                failures.append(f'{unit} / {network}: no candidate {text!r}')
            elif kind == 'unavailable' and not CITATION.search(text):
                failures.append(f'{unit} / {network}: the reason cites no line')
            elif kind not in ('case', 'unavailable'):
                failures.append(f'{unit} / {network}: {kind!r} is no entry')
    return failures


def table_markdown(table: dict | None = None, units: dict | None = None) -> str:
    """The table of exit condition 3, as docs/campaign.md and the pull request show it."""
    table = SITE_TABLE if table is None else table
    units = inventory() if units is None else units
    rows = [TABLE_HEADER, '| --- | --- | --- | --- |']
    for unit, entry in table.items():
        cells = [f'Case `{v}`' if k == 'case' else f'Unavailable: {v}' for k, v in (entry['mainnet'], entry['regtest'])]
        classes = ', '.join(units[unit]['classes']) if unit in units else '?'
        rows.append(f'| `{unit}` | {classes} | {cells[0]} | {cells[1]} |')
    return '\n'.join(rows)


def check_docs(text: str, units: dict | None = None) -> list[str]:
    """The table of docs/campaign.md has one row for each unit of the inventory and no other, and it is the
    table that `--table` prints. A table that `--table` prints after a unit leaves SITE_TABLE fails the first
    condition, because the inventory does not come from the table."""
    units = inventory() if units is None else units
    lines = text.splitlines()
    if TABLE_HEADER not in lines:
        return ['docs/campaign.md has no table of exit condition 3']
    start = lines.index(TABLE_HEADER) + 2
    rows = []
    for line in lines[start:]:
        if not line.startswith('| `'):
            break
        rows.append(line.split('`')[1])
    failures = [f'docs/campaign.md has no row for {u}' for u in units if u not in rows]
    failures += [f'docs/campaign.md has a row for {u}, which the inventory does not have' for u in rows if u not in units]
    failures += [f'docs/campaign.md has two rows for {u}' for u in set(rows) if rows.count(u) > 1]
    if table_markdown() not in text:
        failures.append('docs/campaign.md does not have the table that --table prints')
    return failures


def check_report(report: dict, table: dict | None = None, units: dict | None = None) -> list[str]:
    """The conditions of exit conditions 2 and 3 on a report. None of the outcomes but agreement passes. The
    candidate of each table entry must have the reason of the entry's site."""
    table = SITE_TABLE if table is None else table
    units = inventory() if units is None else units
    failures = []
    for network, required in REQUIRED.items():
        rows = report.get(network) or []
        by_name = {r.get('name'): r for r in rows}
        for c, name in required.items():
            if not any(r.get('name') == name and r.get('cls') == c and r.get('required') for r in rows):
                failures.append(f'{network}: no candidate {name!r} of the class {c!r}')
        if CONTROLS[network] not in by_name or not any(r.get('cls') is None for r in rows):
            failures.append(f'{network}: no accepted control')
        for unit, entry in table.items():
            kind, value = entry[network]
            if kind != 'case':
                continue
            row = by_name.get(value)
            if row is None:
                failures.append(f'{network}: the report has no candidate {value!r} for {unit}')
            elif unit in units and str(row.get('expected')).split(' (')[0] != units[unit]['reason']:
                failures.append(f'{network}: the candidate {value!r} expects {row.get("expected")!r}, not the reason '
                                f'of {unit}')
        for r in rows:
            name = f"{network} {r.get('name')}"
            if 'node' not in r or r.get('node') != r.get('expected'):
                failures.append(f"{name}: the node gives {r.get('node')!r}, and Core's text {r.get('expected')!r}")
            if network == 'mainnet':
                for program in ('harness', 'oracle'):
                    if program not in r or r.get(program) != r.get('expected'):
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


def submit_chain(node, chain: list[bytes]) -> bool:
    for raw in chain[1:]:
        if node.rpc('submitblock', raw.hex()) is not None:
            return False
    return (node.rpc('getblockcount') == len(chain) - 1
            and node.rpc('getbestblockhash') == sha256d(chain[-1][:80])[::-1].hex())


def program_reason(program: str, chain: list[bytes], candidate: bytes, deadline: float, oracle: bool,
                   adjusted_time: int | None = None):
    """The reason of the candidate's record in one block.validate request from the empty set, or an error.

    The response must be one `ok` object of the documented form (`oracle_block_validate.malformed`), with
    a record of each block at its height and with its hash. Every block below the candidate must be
    accepted. Only then does the script read the candidate's verdict.

    The program runs through `campaign.execute`, in its own process group, which ends at the deadline
    and on a signal to the script, with every process that the program starts."""
    blocks = chain + [candidate]
    request = dict(obv.request(blocks, mode='allow_witness'), id='b2')
    if adjusted_time is not None:
        request['adjusted_time'] = adjusted_time
    run = campaign.execute(program, [request], remaining(deadline, 300))
    if 'error' in run:
        return f"error: {run['error']['code']} {run['error']['message']}"
    response = run['responses'][0]
    if set(response) != {'id', 'ok'}:
        return 'error: the response is not one ok object'
    fault = obv.malformed(request, response['ok'], oracle)
    if fault:
        return f'error: the response {fault}'
    records = response['ok']['blocks']
    if len(records) != len(blocks):
        return f'error: {len(records)} records for {len(blocks)} blocks'
    for height, (record, raw) in enumerate(zip(records, blocks)):
        if record['height'] != height or record['hash_display'] != sha256d(raw[:80])[::-1].hex():
            return f'error: record {height} is not the block at height {height}'
    if not all(r['valid'] is True for r in records[:-1]):
        return 'error: the made chain is not accepted'
    return None if records[-1]['valid'] else records[-1]['reject_reason']


def replay(network: str, node_binary: str, workdir: pathlib.Path, programs: dict | None, deadline: float,
           chain: list[bytes] | None = None) -> dict:
    """Give the made chain to a new node and propose each candidate. Each call gets at most the time left
    before `deadline`, and a replay that ends after it raises TimeoutError."""
    chain = chain or (mainnet_chain() if network == 'mainnet' else regtest_chain())
    report = {}
    rows = []
    with tempfile.TemporaryDirectory(prefix=f'{network}-', dir=workdir) as directory:
        with cp.Node(node_binary, directory, None if network == 'mainnet' else 0, remaining(deadline), network,
                     deadline=deadline) as node:
            base = chain if network == 'mainnet' else chain[:-1]
            report[f'{network}_chain_accepted'] = submit_chain(node, base)
            for c in candidates(network, base):
                if c.get('at') == REGTEST_LAST + 1:
                    continue
                raw = chain[-1] if c['name'] == 'next-block' else c['raw']
                row = {k: v for k, v in c.items() if k != 'raw'}
                row['node'] = propose(node, raw)
                if programs:
                    for program, path in programs.items():
                        row[program] = program_reason(path, base, raw, deadline, program == 'oracle',
                                                      c.get('adjusted_time'))
                rows.append(row)
            if network == 'regtest':
                accepted = node.rpc('submitblock', chain[-1].hex()) is None
                report[f'{network}_chain_accepted'] = report[f'{network}_chain_accepted'] and accepted
                tip = chain[-1]
                late = block(sha256d(tip[:80]), int.from_bytes(tip[68:72], 'little') + 60,
                             GENESIS['regtest']['bits'], [coinbase(REGTEST_LAST + 1)])
                c = next(c for c in candidates(network, base) if c.get('at') == REGTEST_LAST + 1)
                rows.append(dict({k: v for k, v in c.items() if k != 'raw'}, node=propose(node, late)))
    if time.monotonic() > deadline:
        raise TimeoutError(f'the {network} replay ended after its deadline')
    report[network] = rows
    return report


def stop_on_signal(signum, frame):
    """On SIGINT, SIGTERM or SIGHUP: refuse every later program, kill the process group of each active
    program, and raise, so that each `with` block stops its node. The node also has PR_SET_PDEATHSIG, so
    it ends with the script."""
    campaign.STOPPED.set()
    campaign.kill_active()
    raise cp.Terminated(f'signal {signum}')


def main() -> int:
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, campaign.deferrable(stop_on_signal))
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('node', nargs='?')
    parser.add_argument('oracle', nargs='?')
    parser.add_argument('harness', nargs='?')
    parser.add_argument('--seconds', type=float, default=600)
    parser.add_argument('--output', default=str(ROOT / 'build/campaign/node-replay/report.json'))
    parser.add_argument('--table', action='store_true', help='print the table of exit condition 3')
    args = parser.parse_args()
    if args.table:
        print(table_markdown())
        return 0
    if not (args.node and args.oracle and args.harness):
        parser.error('NODE, ORACLE and HARNESS are required')
    started = time.monotonic()
    deadline = started + args.seconds
    workdir = ROOT / 'build/campaign/node-replay'
    workdir.mkdir(parents=True, exist_ok=True)
    names = {n: {c['name'] for c in candidates(n, mainnet_chain() if n == 'mainnet' else regtest_chain()[:-1])}
             for n in ('mainnet', 'regtest')}
    units = inventory()
    failures = check_sites() + check_inventory(record_classes(), units) + check_table(units, SITE_TABLE, names)
    failures += check_docs(DOCS.read_text(), units)
    report = {}
    try:
        report.update(replay('mainnet', args.node, workdir, dict(harness=args.harness, oracle=args.oracle), deadline))
        report.update(replay('regtest', args.node, workdir, None, deadline))
    except (OSError, cp.RPCError, ValueError, cp.Terminated) as error:
        failures.append(f'the replay did not run to its end: {error}')
    if time.monotonic() > deadline:
        failures.append('the run ended after its deadline')
    failures += check_report(report)
    pathlib.Path(args.output).write_text(json.dumps(dict(report, site_table=SITE_TABLE, failures=failures),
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
