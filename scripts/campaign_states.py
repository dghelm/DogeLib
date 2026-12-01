"""Stage 2 of design record 0013: derived states, the class *Supplied state*, and the twin requests of R3 and R4.

`scripts/campaign_blocks.py` imports this module. A *derived seed* is a real block of a corpus range on
its derived state (section 5.5), which `scripts/derive_states.py` writes from a run of the Core harness.
A plan on a derived seed has state mutations, which change the supplied coins, the chain or the adjusted
time and keep the block. It can also have a few block mutations, which keep the state.

The coins of a request of a derived seed are the entries of the state's snapshot whose transaction ID a
block of the request names, after the state mutations of the plan. Its *whole-set twin* names the
snapshot itself, with the same mutations, through `coins_file` (property R4 of section 6.2).

Every expected value of a directed plan comes from Core's text at e0a1c157, which each rule cites, and from
the committed expected results of the range. Facts of the real block, such as its fees, come from its bytes
and Core's own coin entries of the snapshot. No value comes from either program under test.
"""

import bisect
import hashlib
import json
import pathlib
import random

from oracle_block_check import MAX_MONEY, split_block, sha256d
from oracle_block_validate import (BIP34_HASH, BIP34_HEIGHT, EVAL_FALSE, OP_1, OP_CHECKSIG, OP_CLTV, OP_DROP,
                                   SIG_DER, UNSATISFIED_LOCKTIME, coin_record, push, record_fields, snapshot_offsets,
                                   subsidy)
from oracle_contextual_body import script_num

ROOT = pathlib.Path(__file__).resolve().parent.parent
DERIVED_DIR = ROOT / 'build/derived'
WINDOW = 10080          # the version-bits window of mainnet (src/chainparams.cpp), the unit of a moved height
AUXPOW_START = 371337   # src/chainparams.cpp, line 135
BIP65_HEIGHT = 3464751  # src/chainparams.cpp, line 86
FIXED_SUBSIDY = 145000  # src/dogecoin.cpp, lines 138 to 148
POW_LIMIT_BITS = 0x1e0fffff
OP_NOT = 0x91
LOCKTIME_THRESHOLD = 500000000
KEEP_CHAIN = ('E1', 'E2')
FREE_DERIVED = 8        # the free cases on derived seeds in one run, each with a whole-set twin
PROJECTION = ('height', 'hash_hex', 'hash_display', 'valid', 'reject_reason', 'dos', 'reject_code',
              'changes_digest_hex', 'spent', 'created')
COMMITTED = ('hash_display', 'valid', 'reject_reason', 'changes_digest_hex', 'spent', 'created')


# ---------------------------------------------------------------------------
# Derived states

_states = {}


class State:
    """One derived state: its `state.json`, and its snapshot with an index by transaction ID."""

    def __init__(self, directory: pathlib.Path, name: str, height: int):
        path = directory / name / str(height) / 'state.json'
        self.meta = json.loads(path.read_text())
        self.name, self.height = name, height
        snap = self.meta['snapshot']
        self.path = pathlib.Path(snap['file'])
        self.data = self.path.read_bytes()
        if len(self.data) != snap['bytes'] or hashlib.sha256(self.data).hexdigest() != snap['sha256']:
            raise ValueError(f'{self.path}: not the snapshot of {path}')
        offsets = snapshot_offsets(self.data)
        self.txids, self.spans = [], []
        for start, end in zip(offsets, offsets[1:]):
            txid = self.data[start + 1:start + 33]
            if self.txids and self.txids[-1] == txid:
                self.spans[-1] = (self.spans[-1][0], end)
            else:
                self.txids.append(txid)
                self.spans.append((start, end))
        self.block = bytes.fromhex(self.meta['block_hex'])
        header, self.raw_txs = split_block(self.block)
        self.header, self.payload = header[:80], header[80:]
        from campaign_blocks import read_tx
        self.txs = [read_tx(t, 0)[0] for t in self.raw_txs]

    def entry(self, txid: bytes) -> dict | None:
        """The `coins` entry of one transaction ID, or None."""
        i = bisect.bisect_left(self.txids, txid)
        if i == len(self.txids) or self.txids[i] != txid:
            return None
        start, end = self.spans[i]
        offsets = snapshot_offsets(self.data[start:end])
        out = None
        for a, b in zip(offsets, offsets[1:]):
            point, height, coinbase, value, script = record_fields(self.data[start + a:start + b])
            out = out or {'txid_hex': txid.hex(), 'coinbase': coinbase == 1, 'height': height, 'outputs': []}
            out['outputs'].append({'n': int.from_bytes(point[32:], 'little'), 'value': str(value),
                                   'script_hex': script.hex()})
        return out

    def coin(self, point: bytes) -> dict | None:
        """A coin of the snapshot as (value, script, height, coinbase), or None."""
        e = self.entry(point[:32])
        n = int.from_bytes(point[32:], 'little')
        for o in (e or {}).get('outputs', []):
            if o['n'] == n:
                return {'value': int(o['value']), 'script': bytes.fromhex(o['script_hex']), 'height': e['height'],
                        'coinbase': e['coinbase']}
        return None

    def whole(self, edits: dict) -> bytes:
        """The snapshot with the entries of `edits` (transaction ID -> entry, or None to remove it) in place."""
        pieces, pos = [], 0
        for txid in sorted(edits):
            i = bisect.bisect_left(self.txids, txid)
            present = i < len(self.txids) and self.txids[i] == txid
            start = self.spans[i][0] if i < len(self.txids) else len(self.data)
            pieces.append(self.data[pos:start])
            entry = edits[txid]
            if entry is not None:
                pieces.append(records_of(entry))
            pos = self.spans[i][1] if present else start
        pieces.append(self.data[pos:])
        return b''.join(pieces)


def records_of(entry: dict) -> bytes:
    txid = bytes.fromhex(entry['txid_hex'])
    return b''.join(coin_record(2, txid + o['n'].to_bytes(4, 'little'), entry['height'], entry['coinbase'],
                                int(o['value']), bytes.fromhex(o['script_hex']))
                    for o in sorted(entry['outputs'], key=lambda o: o['n']))


def state(name: str, height: int, directory: pathlib.Path | None = None) -> State:
    key = (name, height)
    if key not in _states:
        _states[key] = State(directory or DERIVED_DIR, name, height)
    return _states[key]


def available(directory: pathlib.Path, names) -> list[tuple[str, int]]:
    from derive_states import HEIGHTS
    return [(n, h) for n in names for h in HEIGHTS[n] if (directory / n / str(h) / 'state.json').is_file()]


# ---------------------------------------------------------------------------
# Facts of a real block, from its bytes and Core's own coin entries


def inputs_of(st: State) -> list[list[dict]]:
    """For each transaction, the coin of each input: from the snapshot, or an earlier output of the block."""
    created, out = {}, []
    for k, tx in enumerate(st.txs):
        coins = []
        if k:
            for prev, script_sig, seq in tx['ins']:
                c = st.coin(prev) or created.get(prev)
                coins.append(dict(c or {}, point=prev, script_sig=script_sig, seq=seq, inblock=prev in created))
        out.append(coins)
        for n, (value, script) in enumerate(tx['outs']):
            created[tx['txid'] + n.to_bytes(4, 'little')] = {'value': value, 'script': script, 'height': st.height,
                                                             'coinbase': k == 0}
    return out


def fees_of(st: State) -> list[int]:
    ins = inputs_of(st)
    return [0] + [sum(c['value'] for c in ins[k]) - sum(v for v, _ in tx['outs']) for k, tx in enumerate(st.txs) if k]


def is_p2pkh(script: bytes) -> bool:
    return len(script) == 25 and script[:3] == b'\x76\xa9\x14' and script[23:] == b'\x88\xac'


def sigop_bound(st: State) -> int:
    """The largest count of signature operations that a state mutation can give the block in ConnectBlock.

    `GetTransactionSigOpCost` (lines 504 to 521) adds the legacy count of each transaction, which the
    state does not change, and the P2SH count of each input whose coin is P2SH. A state mutation can
    make any coin P2SH, so the bound takes the P2SH count of every input: the accurate count of the
    last push of its scriptSig (`GetSigOpCount(scriptSig)`, src/script/script.cpp, lines 180 to 202)."""
    from campaign_blocks import legacy_sigops, p2sh_sigops
    return sum(legacy_sigops(tx) + sum(p2sh_sigops(s) for k2, (_, s, _) in enumerate(tx['ins']) if k)
               for k, tx in enumerate(st.txs))


# ---------------------------------------------------------------------------
# Applying the state mutations of a plan


class StateDraft:
    """The state of a request of a derived seed: coin edits, the chain, the adjusted time and the height."""

    def __init__(self, st: State):
        self.st = st
        self.edits = {}
        self.shift = 0
        self.chain = [dict(e) for e in st.meta['chain']]
        self.adjusted_time = st.meta['adjusted_time']

    @property
    def height(self) -> int:
        return self.st.height + self.shift * WINDOW

    def touch(self, txid: bytes) -> dict | None:
        if txid not in self.edits:
            self.edits[txid] = self.st.entry(txid)
        return self.edits[txid]

    def output(self, point: bytes) -> dict:
        entry = self.touch(point[:32])
        if entry is None:
            raise LookupError('the coin is not in the derived state')
        n = int.from_bytes(point[32:], 'little')
        for o in entry['outputs']:
            if o['n'] == n:
                return o
        raise LookupError('the coin is not in the derived state')

    def ancestor(self) -> str | None:
        """Section 5.5: null below BIP34Height, and from it on the hash of the mainnet block at that height,
        the previous hash of the first block above it, from the committed rule-change fixture."""
        return bip34_block_hash().hex() if self.height - 1 >= BIP34_HEIGHT else None

    def coins_for(self, blocks: list[bytes]) -> list[dict]:
        """The entries whose transaction ID a block names, after the edits, in the order of the set."""
        from oracle_block_validate import parse_transaction
        ids = set()
        for raw in blocks:
            for tx in split_block(raw)[1]:
                base, inputs, _, _ = parse_transaction(tx, 0)
                ids.add(sha256d(base))
                ids.update(p[:32] for p in inputs)
        out = []
        for txid in sorted(ids):
            entry = self.edits[txid] if txid in self.edits else self.st.entry(txid)
            if entry is not None:
                out.append(entry)
        return out

    def request_chain(self) -> list[dict]:
        return [dict(e, height=e['height'] + self.shift * WINDOW) for e in self.chain]


class Skip(Exception):
    pass


def bip34_block_hash() -> bytes:
    from campaign_blocks import rule_blocks
    return sha256d(rule_blocks()[BIP34_HEIGHT][:80])


def bip30_runs(ancestor_hex: str | None) -> bool:
    """ConnectBlock skips BIP30 only when the ancestor at BIP34Height has the hash BIP34Hash (lines 1877
    to 1879). BIP34Hash is the hash of block 1,032,483, so on mainnet the test runs at every height
    (design record 0010, section 2, and docs/reviews/connect.md, finding 4)."""
    return ancestor_hex is None or bytes.fromhex(ancestor_hex) != BIP34_HASH


STATE_OPS = {}


def state_op(name):
    def register(function):
        STATE_OPS[name] = function
        return function
    return register


def point_of(sd: StateDraft, tx: int, index: int) -> bytes:
    return sd.st.txs[tx]['ins'][index][0]


@state_op('coin_remove')
def op_coin_remove(sd, v):
    """Remove the coin of an input: HaveInputs fails (lines 1944 to 1946)."""
    point = point_of(sd, v['tx'], v.get('input', 0))
    entry = sd.touch(point[:32])
    if entry is None:
        raise Skip('the coin is created inside the block')
    entry['outputs'] = [o for o in entry['outputs'] if o['n'] != int.from_bytes(point[32:], 'little')]
    if not entry['outputs']:
        sd.edits[point[:32]] = None


@state_op('coin_bip30')
def op_coin_bip30(sd, v):
    """An unspent coin under the ID of the transaction at `tx` (lines 1881 to 1887)."""
    txid = sd.st.txs[v['tx']]['txid']
    if sd.touch(txid) is not None:
        raise Skip('the ID already has a coin')
    sd.edits[txid] = {'txid_hex': txid.hex(), 'coinbase': False, 'height': sd.st.height - 1000,
                      'outputs': [{'n': 0, 'value': '1000', 'script_hex': '51'}]}


@state_op('coin_unnamed')
def op_coin_unnamed(sd, v):
    """A coin under an ID that no block of the request names, which restriction removes (exit condition 4)."""
    txid = hashlib.sha256(b'dogelib unnamed coin ' + str(v).encode()).digest()
    if sd.touch(txid) is not None:
        raise Skip('the ID already has a coin')
    sd.edits[txid] = {'txid_hex': txid.hex(), 'coinbase': False, 'height': sd.st.height - 1000,
                      'outputs': [{'n': 0, 'value': '1000', 'script_hex': '51'}]}


@state_op('coin_coinbase')
def op_coin_coinbase(sd, v):
    """Make the coin of an input a coinbase coin at depth `depth` below the block (lines 1430 to 1437)."""
    point = point_of(sd, v['tx'], v.get('input', 0))
    entry = sd.touch(point[:32])
    if entry is None:
        raise Skip('the coin is created inside the block')
    entry['coinbase'] = True
    entry['height'] = sd.height - v['depth']


@state_op('coin_value')
def op_coin_value(sd, v):
    """Set the amount of the coin of an input to `value` koinu."""
    out = sd.output(point_of(sd, v['tx'], v.get('input', 0)))
    if not 0 <= v['value'] <= MAX_MONEY:
        raise Skip('outside the bounds of the coins argument')
    out['value'] = str(v['value'])


@state_op('coin_script')
def op_coin_script(sd, v):
    """Set the script of the coin of an input."""
    out = sd.output(point_of(sd, v['tx'], v.get('input', 0)))
    out['script_hex'] = v['script']


@state_op('chain_mtp')
def op_chain_mtp(sd, v):
    """Set the times of the chain entries 2 to 10 to the block time plus `delta`. From 145,000 the
    retarget reads only entries 0 and 1 (src/pow.cpp, lines 50 to 87), so the required nBits stays."""
    for e in sd.chain[2:11]:
        e['time'] = v['time'] + v.get('delta', 0)


@state_op('chain_bits')
def op_chain_bits(sd, v):
    """Set the nBits of the predecessor."""
    sd.chain[0]['bits'] = v


@state_op('adjusted')
def op_adjusted(sd, v):
    sd.adjusted_time = v


@state_op('move')
def op_move(sd, v):
    """Move the heights of the chain and of the block by `v` times 10,080 (section 5.3)."""
    sd.shift += v


# ---------------------------------------------------------------------------
# Directed plans on derived seeds (exit conditions 1 to 4, and R5)


def seed_of(name: str, height: int) -> dict:
    return {'kind': 'derived', 'range': name, 'height': height}


NONSTRICT_SIG = bytes.fromhex('3007020200010201' '01') + b'\x01'   # R has an unneeded leading zero, then SIGHASH_ALL
SOME_PUBKEY = b'\x02' + b'\x01' * 32


def dersig_script() -> str:
    """Fails under SCRIPT_VERIFY_DERSIG (the signature is not strict DER), and passes without it: the
    check gives false and OP_NOT gives true (src/script/interpreter.cpp, CheckSignatureEncoding)."""
    return (push(NONSTRICT_SIG) + push(SOME_PUBKEY) + bytes([OP_CHECKSIG, OP_NOT])).hex()


def cltv_script(n: int) -> str:
    return (push(script_num(n)) + bytes([OP_CLTV, OP_DROP, OP_1])).hex()


def derived_plans(seeds: list[tuple[str, int]], rejected, script_rejected, accepted) -> list[dict]:
    """The directed plans of the derived seeds. `rejected` and `script_rejected` give the expectation
    of a site from the table of section 3.2, as in `campaign_blocks`."""
    out = []

    def add(seed, mutations, expected, rule, cls='Supplied state', **extra):
        out.append(dict({'mode': 'directed', 'class': cls, 'op': 'block.validate', 'seed': seed, 'txs': 'real',
                         'mutations': [dict(op=n, value=v) for n, v in mutations], 'expected': expected,
                         'rule': rule}, **extra))

    for name, height in seeds:
        st = state(name, height)
        seed = seed_of(name, height)
        # A seed of E1 or E2 keeps its chain unchanged (section 5.5): the CSV window needs its versions.
        fixed_chain = name in KEEP_CHAIN
        movable = not fixed_chain and st.height > WINDOW + 11
        ins = inputs_of(st)
        fees = fees_of(st)
        spends = [k for k in range(1, len(st.txs)) if all(c.get('script') is not None for c in ins[k])]
        # Exit condition 1: the real block gives its line of the committed expected results.
        add(seed, [], accepted, 'the real block on its derived state: its line of expected.jsonl', cls='Control',
            committed=True)
        if height % 1000 == 0:
            add(seed, [('coin_unnamed', 1)], accepted, 'a supplied coin that no block names: restriction removes it, '
                'so the two runs of R4 differ in set_digest_hex and set_value, and agree in the projection',
                cls='Control', committed=True, unnamed=True)
        if not spends:
            continue
        k = spends[0]
        k_out = next((j for j in spends if any(not c['inblock'] for c in ins[j])), None)
        if k_out is not None:
            i_out = next(i for i, c in enumerate(ins[k_out]) if not c['inblock'])
            add(seed, [('coin_remove', {'tx': k_out, 'input': i_out})], rejected('bad-txns-inputs-missingorspent@1946'),
                'a removed coin: HaveInputs fails (lines 1944 to 1946)')
            if bip30_runs(st.meta['bip34_ancestor_hex']):
                # BIP30 runs: the ancestor at BIP34Height is absent or is not BIP34Hash (lines 1877 to 1887).
                add(seed, [('coin_bip30', {'tx': 1})], rejected('bad-txns-BIP30@1886'),
                    'an unspent coin under the ID of the second transaction (lines 1881 to 1887)')
                add(seed, [('coin_bip30', {'tx': 0})], rejected('bad-txns-BIP30@1886'),
                    'an unspent coin under the ID of the coinbase (lines 1881 to 1887)')
                # R5: the BIP30 loop runs before the loop of the inputs (lines 1881 and 1938).
                add(seed, [('coin_remove', {'tx': k_out, 'input': i_out}), ('coin_bip30', {'tx': 1})],
                    rejected('bad-txns-BIP30@1886'), 'R5: BIP30 (line 1881) before HaveInputs (line 1944)',
                    cls=['Supplied state', 'R5'])
            maturity = 240 if st.height >= FIXED_SUBSIDY else 30   # src/chainparams.cpp, lines 92 and 131
            add(seed, [('coin_coinbase', {'tx': k_out, 'input': i_out, 'depth': maturity - 1})],
                rejected('bad-txns-premature-spend-of-coinbase@1436'),
                f'a coinbase coin at depth {maturity - 1}, maturity {maturity} (lines 1430 to 1437)')
            add(seed, [('coin_coinbase', {'tx': k_out, 'input': i_out, 'depth': maturity})], accepted,
                f'a coinbase coin at depth {maturity}, maturity {maturity} (lines 1430 to 1437)')
            coin = ins[k_out][i_out]
            if coin['value'] >= fees[k_out] + 1:
                add(seed, [('coin_value', {'tx': k_out, 'input': i_out, 'value': coin['value'] - fees[k_out] - 1})],
                    rejected('bad-txns-in-belowout@1448'),
                    f'the coin lowered by the fee {fees[k_out]} and one koinu: inputs below outputs (lines 1446 to 1448)')
                # R5: in CheckTxInputs the maturity of each coin (line 1434) comes before the sum (line 1446).
                add(seed, [('coin_value', {'tx': k_out, 'input': i_out, 'value': coin['value'] - fees[k_out] - 1}),
                           ('coin_coinbase', {'tx': k_out, 'input': i_out, 'depth': maturity - 1})],
                    rejected('bad-txns-premature-spend-of-coinbase@1436'),
                    'R5: the maturity (line 1434) before inputs below outputs (line 1446)', cls=['Supplied state', 'R5'])
            if is_p2pkh(coin['script']) or coin['script'][:1] in (b'\x21', b'\x41'):
                add(seed, [('coin_script', {'tx': k_out, 'input': i_out, 'script': '00'})],
                    script_rejected(True, EVAL_FALSE),
                    'a coin script OP_0: false under every flag, so mandatory (line 1512)')
                if st.height >= BIP34_HEIGHT:
                    add(seed, [('coin_script', {'tx': k_out, 'input': i_out, 'script': dersig_script()})],
                        script_rejected(False, SIG_DER),
                        'a coin script whose signature is not strict DER: it fails under DERSIG, from BIP66Height '
                        '(line 1893), and passes without the flags that are not mandatory (lines 1493 to 1503)')
                if st.height >= BIP65_HEIGHT:
                    tx = st.txs[k_out]
                    n = LOCKTIME_THRESHOLD - 1
                    if tx['ins'][i_out][2] == 0xffffffff or tx['lock'] < n:
                        add(seed, [('coin_script', {'tx': k_out, 'input': i_out, 'script': cltv_script(n)})],
                            script_rejected(False, UNSATISFIED_LOCKTIME),
                            'OP_CHECKLOCKTIMEVERIFY of 499,999,999: unsatisfied from BIP65Height (line 1903), and a NOP '
                            'without the flags that are not mandatory (lines 1493 to 1503)')
        multi = next((j for j in spends if len(ins[j]) >= 2 and sum(not c['inblock'] for c in ins[j]) >= 2), None)
        if multi is not None:
            idx = [i for i, c in enumerate(ins[multi]) if not c['inblock']][:2]
            add(seed, [('coin_value', {'tx': multi, 'input': i, 'value': MAX_MONEY}) for i in idx],
                rejected('bad-txns-inputvalues-outofrange@1443', 'sum of the inputs outside MoneyRange'),
                'two coins of MAX_MONEY in one transaction: nValueIn leaves MoneyRange (lines 1440 to 1443)')
        if st.height >= FIXED_SUBSIDY:
            claim = sum(v for v, _ in st.txs[0]['outs'])
            slack = subsidy(st.height) + sum(fees) - claim
            payer = next((j for j in spends if fees[j] >= slack + 1 and any(not c['inblock'] for c in ins[j])), None)
            if slack >= 0 and payer is not None:
                i = next(i for i, c in enumerate(ins[payer]) if not c['inblock'])
                add(seed, [('coin_value', {'tx': payer, 'input': i, 'value': ins[payer][i]['value'] - slack - 1})],
                    rejected('bad-cb-amount@2001'),
                    f'the fees lowered by {slack + 1} koinu, within the fee of one transaction: the claim passes the '
                    f'subsidy {subsidy(st.height)} and the fees (src/dogecoin.cpp, lines 142 to 148; lines 1994 to 2001)')
        # The header checks of the context: the median time, the predecessor's nBits and the adjusted time.
        btime = int.from_bytes(st.header[68:72], 'little')
        # From 145,000 the retarget reads the time and nBits of entry 0 and the time of entry 1. Below it,
        # off a multiple of 240, the required nBits is entry 0's (src/pow.cpp, lines 50 to 72). So a change
        # of the times of entries 2 to 10 keeps the required nBits, and the aligned version-bits boundary
        # stays below them.
        retarget = st.height >= FIXED_SUBSIDY or st.height % 240 != 0
        if retarget and fixed_chain is False and (st.height - 1) % WINDOW >= 12:
            add(seed, [('chain_mtp', {'time': btime})], rejected('time-too-old@3104'),
                'the median of the last 11 times equals the block time (lines 3102 to 3104)')
            add(seed, [('chain_mtp', {'time': btime, 'delta': -1})], accepted,
                'the median of the last 11 times one second below the block time')
            add(seed, [('chain_bits', POW_LIMIT_BITS)], rejected('bad-diffbits@3090'),
                'the predecessor at the proof-of-work limit: the required nBits is the limit (below 145,000, '
                'src/pow.cpp line 72), or a digishield step that keeps the target at least 3/4 of the limit '
                '(src/dogecoin.cpp, lines 41 to 87). The real target is far below it (lines 3088 to 3090)')
        add(seed, [('adjusted', btime - 7201)], rejected('time-too-new@3108'),
            'the adjusted time 7,201 seconds below the block time (lines 3106 to 3108)')
        add(seed, [('adjusted', btime - 7200)], accepted, 'the adjusted time 7,200 seconds below the block time')
        # Block mutations on the derived seed, unmined, then the real block (R3).
        reorder = next(((j, ins[j]) for j in spends if any(c['inblock'] for c in ins[j])), None)
        if reorder is not None:
            add(seed, [('real_reorder', reorder[0])], rejected('bad-txns-inputs-missingorspent@1946'),
                'a real spend before the transaction that funds it: HaveInputs fails (lines 1944 to 1946)',
                cls='Coins and inputs', then_real=True)
        add(seed, [('real_missing', None)], rejected('bad-txns-inputs-missingorspent@1946'),
            'a made spend of an outpoint without a coin, at the end of the block (lines 1944 to 1946)',
            cls='Coins and inputs', then_real=True)
        # The moved heights of section 5.3 (exit condition 3).
        aux = bool(int.from_bytes(st.header[:4], 'little') & 0x100)
        base_version = int.from_bytes(st.header[:4], 'little') & 0xff
        claim = sum(v for v, _ in st.txs[0]['outs'])
        overclaim = (lambda h: claim - subsidy(h) - sum(fees))
        # A move keeps the offsets of the chain to its aligned version-bits boundary, which a seed of the
        # first window does not have: its chain ends at the genesis block (section 5.5).
        for shift, site, rule in (moves(st.height, aux, base_version, overclaim) if movable else ()):
            # Line 3115 formats the base version into the reason.
            reason = f'bad-version(0x{base_version:08x})' if site == 'bad-version@3115' else None
            add(seed, [('move', shift)], rejected(site, reason=reason), rule, cls='Supplied state', moved=True)
    # Each kind of directed case on the first seed that holds it, so that a run pays one whole-set
    # twin for it (section 9.3). The controls of exit condition 1 stay on every seed.
    kept, seen = [], set()
    for p in out:
        expected = p['expected'] or {}
        key = (str(p['class']), tuple(m['op'] for m in p['mutations']), expected.get('site'), expected.get('condition'),
               p['rule'] if p.get('moved') else None)
        if p.get('committed') or key not in seen:
            kept.append(p)
            seen.add(key)
    return kept


def moves(height: int, aux: bool, base_version: int, overclaim):
    """The moved heights of section 5.3 that apply to a seed, each with the first check it fails."""
    if not aux and height < AUXPOW_START:
        k = -(-(AUXPOW_START - height) // WINDOW)
        yield k, 'late-legacy-block@3077', (f'a legacy block moved up by {k} times 10,080 to {height + k * WINDOW}, '
                                            'after the AuxPoW start (lines 3073 to 3077)')
    if aux and height >= AUXPOW_START and height - WINDOW < AUXPOW_START:
        yield -1, 'early-auxpow-block@3086', (f'an AuxPoW block moved down by 10,080 to {height - WINDOW}, before '
                                              'the AuxPoW start (lines 3082 to 3086)')
    if aux and base_version < 3 and height < BIP34_HEIGHT:
        k = -(-(BIP34_HEIGHT - height) // WINDOW)
        yield k, 'bad-version@3115', (f'base version {base_version} moved up by {k} times 10,080 to '
                                      f'{height + k * WINDOW}, from BIP66Height (lines 3113 to 3116)')
    if aux and FIXED_SUBSIDY <= height < 600000 <= height + WINDOW < BIP34_HEIGHT and overclaim(height + WINDOW) > 0:
        yield 1, 'bad-cb-amount@2001', (f'moved up by 10,080 to {height + WINDOW}: the claim passes the subsidy '
                                        f'{subsidy(height + WINDOW)} of that height and the fees by '
                                        f'{overclaim(height + WINDOW)} koinu (src/dogecoin.cpp, lines 142 to 148; '
                                        'lines 1994 to 2001)')
    if height >= BIP34_HEIGHT and height + WINDOW < BIP65_HEIGHT:
        yield 1, 'bad-cb-height@3151', (f'moved up by 10,080 to {height + WINDOW}: the coinbase script holds the height '
                                         f'{height} (lines 3146 to 3151)')


# ---------------------------------------------------------------------------
# Free plans on derived seeds


def free_derived(seed: int, seeds: list[tuple[str, int]], count: int = FREE_DERIVED) -> list[dict]:
    """At most `count` free plans on the seeds of the first range of the run, from their own generator, so
    that the free plans of stage 1 keep their sequence at the CI seed. Each one has a whole-set twin,
    whose cost grows with the carried set (section 9.3)."""
    seeds = [s for s in seeds if s[0] == seeds[0][0]] if seeds else []
    if not seeds:
        return []
    rng = random.Random(f'{seed}-derived')
    out = []
    for _ in range(count):
        name, height = rng.choice(seeds)
        st = state(name, height)
        spends = list(range(1, len(st.txs)))
        mutations = []
        for _ in range(rng.randint(1, 3)):
            if not spends:
                break
            tx = rng.choice(spends)
            i = rng.randrange(len(st.txs[tx]['ins']))
            kinds = ('coin_remove', 'coin_coinbase', 'coin_value', 'coin_script', 'adjusted', 'chain_mtp')
            kind = rng.choice(kinds[:-1] if name in KEEP_CHAIN else kinds)
            value = {'tx': tx, 'input': i}
            if kind == 'coin_coinbase':
                value['depth'] = rng.choice((1, 29, 30, 239, 240))
            elif kind == 'coin_value':
                value['value'] = rng.choice((0, 1, MAX_MONEY // 2, MAX_MONEY))
            elif kind == 'coin_script':
                value['script'] = rng.choice(('00', '51', dersig_script()))
            elif kind == 'adjusted':
                value = int.from_bytes(st.header[68:72], 'little') - rng.choice((7199, 7200, 7201))
            elif kind == 'chain_mtp':
                value = {'time': int.from_bytes(st.header[68:72], 'little'), 'delta': rng.choice((-1, 0, 1))}
            mutations.append({'op': kind, 'value': value})
        out.append({'mode': 'free', 'class': ['Supplied state'], 'op': 'block.validate', 'seed': seed_of(name, height),
                    'txs': 'real', 'mutations': mutations, 'expected': None, 'rule': None})
    return out


# ---------------------------------------------------------------------------
# Twin requests and the properties R3 and R4


def project(response: dict) -> dict:
    """The projection of section 6.2: the records without the fields of the whole set, or the error."""
    if 'ok' not in response or not isinstance(response['ok'], dict):
        error = response.get('error')
        return {'error': {k: error.get(k) for k in ('kind', 'reason', 'index')} if isinstance(error, dict) else error}
    ok = response['ok']
    return {'out_of_domain_at': ok.get('out_of_domain_at'),
            'blocks': [{k: r.get(k) for k in PROJECTION} for r in ok.get('blocks', [])]}


def r4_kind(a: dict, b: dict) -> str:
    """`verdict` when a verdict, reason, score, code or error differs between two projections, else `digest`."""
    if 'error' in a or 'error' in b or a.get('out_of_domain_at') != b.get('out_of_domain_at'):
        return 'verdict'
    ra, rb = a['blocks'], b['blocks']
    if len(ra) != len(rb):
        return 'verdict'
    fields = ('valid', 'reject_reason', 'dos', 'reject_code', 'height', 'hash_hex', 'hash_display')
    return 'verdict' if any(x.get(f) != y.get(f) for x, y in zip(ra, rb) for f in fields) else 'digest'


def committed_fault(record: dict | None, expected: dict) -> str | None:
    """R3 and exit condition 1: the record of the real block against its line of expected.jsonl."""
    if record is None:
        return 'verdict'
    if any(record.get(f) != expected[f] for f in ('hash_display', 'valid', 'reject_reason')):
        return 'verdict'
    if any(record.get(f) != expected[f] for f in ('changes_digest_hex', 'spent', 'created')):
        return 'digest'
    return None
