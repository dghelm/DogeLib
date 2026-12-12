"""The rejection search of design record 0013: block plans, their requests, and their outcome classes.

`scripts/campaign.py run --campaign rejection` runs it, and `campaign.py replay` replays its saved
failures. Stage 1 of the record has the block mutations: the classes of section 5.3 other than
*Supplied state* and *Header index*, in the directed and the free mode (section 5.2). Stage 3 adds the
header plans of `block.header_sequence`, which `scripts/campaign_headers.py` builds.

A case is a plan, not a byte string (section 5.1). `build` makes the requests of a plan: it starts
from a seed of section 4, applies the mutations in order, and then the fix-ups of section 5.4.
The generator keeps each seed's AuxPoW payload unchanged, so each emitted block satisfies
`Block.payloadNoWitness` as its seed does (section 4). `build` drops a block that does not keep
the payload and the AuxPoW bit of its seed, and the report counts it as "payload changed".

A directed plan names its reject site, and its rule: the reason, the score and the code that a
person derived from Core's text at the pin, with the cited lines of `src/validation.cpp`. No
expected value comes from either program (section 6.2, property R2).

The harness gets each request through `harness_request`, without a block that the oracle found
outside the `int64_t` range (section 6.3). The search runs the trap build `core-oracle-trap`.
"""

import hashlib
import json
import os
import pathlib
import random
import re
import shlex
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))

import children  # noqa: E402
from compare_core import compare as compare_core  # noqa: E402
from oracle_block_check import (COIN, MAX_MONEY, NULL_PREVOUT, compact_size, fixture_blocks, genesis_block,  # noqa: E402
                                le, merkle_duplication, one_push, padded, root_of, sha256d,
                                split_block, transaction, txin, txout, core_pow_fails)
from oracle_block_validate import (ADJUSTED_TIME, BAD_OPCODE, BIP34_HASH, BIP34_HEIGHT, EVAL_FALSE, FALSE,  # noqa: E402
                                   OP_0, OP_1, OP_16, OP_CHECKMULTISIG, OP_CHECKSIG, OP_CLTV, OP_DROP, OP_ENDIF,
                                   OP_IF, OP_NOP, P2PK, SIG_DER, SIG_PUSHONLY, TRUE, UNSATISFIED_LOCKTIME, Base,
                                   coin_id, harness_request, p2sh, push, script_reason, subsidy, unexecuted)
from oracle_contextual_body import RULE_DIR, script_num  # noqa: E402

PLAN_KIND = 'block'
CLASSES = ('verdict', 'digest', 'crash', 'timeout', 'unsupported', 'refusal', 'out-of-domain', 'known')
EXCLUSIONS = ('unsupported', 'refusal', 'out-of-domain')
CANDIDATES = ('verdict', 'digest', 'crash', 'timeout')
EXCLUSION_LIMIT = 0.02   # section 9.2, condition 5
SAMPLES = 3              # saved samples of each exclusion class
INT64_MAX = 2**63 - 1
REJECT_INVALID, REJECT_OBSOLETE, REJECT_NONSTANDARD, REJECT_CHECKPOINT = 16, 17, 64, 67
AUXPOW_START = 371337
BIP65_HEIGHT = 3464751
MADE_HEIGHTS = (144998, 144999, 145000, 145001, 371336, 371337, 371338, 599998, 599999, 600000, 600001,
                1034382, 1034383, 1034384, 3464750, 3464751, 3464752)

# ---------------------------------------------------------------------------
# The reject sites of section 3.2: key -> (function, reason, line, score, code).
# Lines of src/validation.cpp at e0a1c157791544e818c901bd9341896965afbf9d.

SITES = {
    'bad-txns-vin-empty@531': ('CheckTransaction', 'bad-txns-vin-empty', 531, 10, REJECT_INVALID),
    'bad-txns-vout-empty@533': ('CheckTransaction', 'bad-txns-vout-empty', 533, 10, REJECT_INVALID),
    'bad-txns-oversize@536': ('CheckTransaction', 'bad-txns-oversize', 536, 100, REJECT_INVALID),
    'bad-txns-vout-negative@543': ('CheckTransaction', 'bad-txns-vout-negative', 543, 100, REJECT_INVALID),
    'bad-txns-vout-toolarge@545': ('CheckTransaction', 'bad-txns-vout-toolarge', 545, 100, REJECT_INVALID),
    'bad-txns-txouttotal-toolarge@548': ('CheckTransaction', 'bad-txns-txouttotal-toolarge', 548, 100, REJECT_INVALID),
    'bad-txns-inputs-duplicate@557': ('CheckTransaction', 'bad-txns-inputs-duplicate', 557, 100, REJECT_INVALID),
    'bad-cb-length@564': ('CheckTransaction', 'bad-cb-length', 564, 100, REJECT_INVALID),
    'bad-txns-prevout-null@570': ('CheckTransaction', 'bad-txns-prevout-null', 570, 10, REJECT_INVALID),
    'high-hash@2934': ('CheckBlockHeader', 'high-hash', 2934, 50, REJECT_INVALID),
    'bad-txnmrklroot@2956': ('CheckBlock', 'bad-txnmrklroot', 2956, 100, REJECT_INVALID),
    'bad-txns-duplicate@2962': ('CheckBlock', 'bad-txns-duplicate', 2962, 100, REJECT_INVALID),
    'bad-blk-length@2973': ('CheckBlock', 'bad-blk-length', 2973, 100, REJECT_INVALID),
    'bad-cb-missing@2977': ('CheckBlock', 'bad-cb-missing', 2977, 100, REJECT_INVALID),
    'bad-cb-multiple@2980': ('CheckBlock', 'bad-cb-multiple', 2980, 100, REJECT_INVALID),
    'bad-blk-sigops@2994': ('CheckBlock', 'bad-blk-sigops', 2994, 100, REJECT_INVALID),
    'late-legacy-block@3077': ('ContextualCheckBlockHeader', 'late-legacy-block', 3077, 100, REJECT_INVALID),
    'early-auxpow-block@3086': ('ContextualCheckBlockHeader', 'early-auxpow-block', 3086, 100, REJECT_INVALID),
    'bad-diffbits@3090': ('ContextualCheckBlockHeader', 'bad-diffbits', 3090, 100, REJECT_INVALID),
    'bad-fork-prior-to-checkpoint@3099': ('ContextualCheckBlockHeader', 'bad-fork-prior-to-checkpoint', 3099, 100,
                                          REJECT_CHECKPOINT),
    'time-too-old@3104': ('ContextualCheckBlockHeader', 'time-too-old', 3104, 0, REJECT_INVALID),
    'time-too-new@3108': ('ContextualCheckBlockHeader', 'time-too-new', 3108, 0, REJECT_INVALID),
    'bad-version@3115': ('ContextualCheckBlockHeader', 'bad-version', 3115, 0, REJECT_OBSOLETE),
    'bad-txns-nonfinal@3141': ('ContextualCheckBlock', 'bad-txns-nonfinal', 3141, 10, REJECT_INVALID),
    'bad-cb-height@3151': ('ContextualCheckBlock', 'bad-cb-height', 3151, 100, REJECT_INVALID),
    'unexpected-witness@3187': ('ContextualCheckBlock', 'unexpected-witness', 3187, 100, REJECT_INVALID),
    'bad-blk-weight@3199': ('ContextualCheckBlock', 'bad-blk-weight', 3199, 100, REJECT_INVALID),
    'bad-txns-BIP30@1886': ('ConnectBlock', 'bad-txns-BIP30', 1886, 100, REJECT_INVALID),
    'bad-txns-inputs-missingorspent@1946': ('ConnectBlock', 'bad-txns-inputs-missingorspent', 1946, 100,
                                            REJECT_INVALID),
    'bad-blk-sigops@1969': ('ConnectBlock', 'bad-blk-sigops', 1969, 100, REJECT_INVALID),
    'bad-cb-amount@2001': ('ConnectBlock', 'bad-cb-amount', 2001, 100, REJECT_INVALID),
    'bad-txns-premature-spend-of-coinbase@1436': ('CheckTxInputs', 'bad-txns-premature-spend-of-coinbase', 1436, 0,
                                                  REJECT_INVALID),
    'bad-txns-inputvalues-outofrange@1443': ('CheckTxInputs', 'bad-txns-inputvalues-outofrange', 1443, 100,
                                             REJECT_INVALID),
    'bad-txns-in-belowout@1448': ('CheckTxInputs', 'bad-txns-in-belowout', 1448, 100, REJECT_INVALID),
    'non-mandatory-script-verify-flag@1503': ('CheckInputs', 'non-mandatory-script-verify-flag', 1503, 0,
                                              REJECT_NONSTANDARD),
    'mandatory-script-verify-flag-failed@1512': ('CheckInputs', 'mandatory-script-verify-flag-failed', 1512, 100,
                                                 REJECT_INVALID),
    'duplicate@3220': ('AcceptBlockHeader', 'duplicate', 3220, 0, 0),
    'bad-prevblk@3231': ('AcceptBlockHeader', 'bad-prevblk', 3231, 10, 0),
    'bad-prevblk@3234': ('AcceptBlockHeader', 'bad-prevblk', 3234, 100, REJECT_INVALID),
    'bad-prevblk@3253': ('AcceptBlockHeader', 'bad-prevblk', 3253, 100, REJECT_INVALID),
}
assert len(SITES) == 40

# The seven sites of section 3.3, which no request of the baseline reaches: key -> (function, reason, line).
# Two of them have an empty reason. A case that ends at one fails the run.
OUT_OF_SCOPE_SITES = {
    'bad-witness-nonce-size@3173': ('ContextualCheckBlock', 'bad-witness-nonce-size', 3173),
    'bad-witness-merkle-match@3177': ('ContextualCheckBlock', 'bad-witness-merkle-match', 3177),
    'bad-txns-nonfinal@1958': ('ConnectBlock', 'bad-txns-nonfinal', 1958),
    '(empty reason)@1420': ('CheckTxInputs', '', 1420),
    'bad-txns-fee-negative@1454': ('CheckTxInputs', 'bad-txns-fee-negative', 1454),
    'bad-txns-fee-outofrange@1457': ('CheckTxInputs', 'bad-txns-fee-outofrange', 1457),
    '(empty reason)@2004': ('ConnectBlock', '', 2004),
}
# Section 3.2: the nine functions have 47 reject sites, 40 in SITES and 7 out of scope.
DECLARED_SITES = 47
assert len(SITES) + len(OUT_OF_SCOPE_SITES) == DECLARED_SITES
# The out-of-scope reasons that name one site alone, for site_of. bad-txns-nonfinal names line 3141 too, and
# site_of separates line 1958 by the oracle's path. The empty reason names lines 1420 and 2004.
OUT_OF_SCOPE = {reason: line for _, reason, line in OUT_OF_SCOPE_SITES.values()
                if reason and reason not in {site[1] for site in SITES.values()}}
assert OUT_OF_SCOPE == {'bad-witness-nonce-size': 3173, 'bad-witness-merkle-match': 3177,
                        'bad-txns-fee-negative': 1454, 'bad-txns-fee-outofrange': 1457}

# The conditions of the sites that test more than one (section 3.2) and that a request reaches alone.
CONDITIONS = {
    'bad-cb-length@564': ('script below 2 bytes', 'script above 100 bytes'),
    'bad-blk-length@2973': ('no transaction', 'base size above 1,000,000 bytes'),
    'bad-version@3115': ('base version below 3 from BIP66Height', 'base version below 4 from BIP65Height'),
    'bad-cb-height@3151': ('scriptSig shorter than the height push', 'scriptSig without the height push as its prefix'),
    'bad-txns-inputvalues-outofrange@1443': ('sum of the inputs outside MoneyRange',),
}
# The conditions of section 3.2 that no request reaches alone, each with its argument.
UNREACHABLE_CONDITIONS = {
    'bad-blk-length@2973: more than 1,000,000 transactions':
        'such a block also fails the size condition of line 2972',
    'bad-cb-missing@2977: no transaction': 'a block with no transaction fails line 2972 first',
    'bad-txns-inputvalues-outofrange@1443: a coin amount outside MoneyRange':
        'both programs refuse a supplied coin above MAX_MONEY with coin_value_out_of_range '
        '(harness/core/core_block_validate.inc, line 485, and DogeLib/Block/Exports/Validate.lean, line 101), and '
        'a coin that an earlier transaction of the request creates passed CheckTransaction (lines 542 to 545)',
}

# The sites that a run must reach with a directed case that agrees (section 9.2, condition 1): those of
# stage 1 (exit conditions 1 and 2), and the four of AcceptBlockHeader of stage 3 (exit condition 1).
REQUIRED_FUNCTIONS = ('CheckTransaction', 'CheckBlockHeader', 'CheckBlock', 'ContextualCheckBlockHeader',
                      'ContextualCheckBlock', 'ConnectBlock', 'CheckTxInputs', 'CheckInputs', 'AcceptBlockHeader')
REQUIRED_SITES = tuple(key for key, site in SITES.items() if site[0] in REQUIRED_FUNCTIONS)
assert len(REQUIRED_SITES) == 40
# Stage 3, exit condition 1: the sites that a directed block.header_sequence case must reach, and the oracle agree.
HEADER_SITES = tuple(key for key, site in SITES.items() if site[0] in ('AcceptBlockHeader', 'ContextualCheckBlockHeader'))
assert len(HEADER_SITES) == 11

# ---------------------------------------------------------------------------
# The inventory of constructor paths of section 9.2, condition 3

CTE = ('vinEmpty', 'voutEmpty', 'oversize', 'voutNegative', 'voutTooLarge', 'txoutTotalTooLarge',
       'inputsDuplicate', 'coinbaseLength', 'prevoutNull')
CHECK_BLOCK = (('header', 'merkleRoot', 'duplicateTransactions', 'length', 'coinbaseMissing', 'coinbaseMultiple',
                'sigOps') + tuple('transaction.' + c for c in CTE if c != 'oversize'))
CTX_HEADER = ('lateLegacyBlock', 'earlyAuxpowBlock', 'badDiffbits', 'badForkPriorToCheckpoint', 'timeTooOld',
              'timeTooNew', 'badVersion')
CTX_BODY = ('nonFinal', 'badCbHeight', 'unexpectedWitness', 'badBlkWeight')
TX_INPUTS = ('prematureSpendOfCoinbase', 'inputValuesOutOfRange', 'inBelowOut')
INVENTORY = {
    'tx.check': CTE,
    'block.check': CHECK_BLOCK,
    'block.contextual_check': CTX_HEADER,
    'block.contextual_check_body': CTX_BODY,
    'block.validate': (('header',) + tuple('contextualHeader.' + c for c in CTX_HEADER if c != 'badForkPriorToCheckpoint')
                       + tuple('checkBlock.' + p for p in CHECK_BLOCK if p != 'header')
                       + tuple('contextualBody.' + c for c in CTX_BODY if c != 'badBlkWeight')
                       + ('connect.bip30', 'connect.inputsMissingOrSpent', 'connect.sigOps', 'connect.coinbaseAmount',
                          'connect.script.true', 'connect.script.false')
                       + tuple('connect.txInputs.' + c for c in TX_INPUTS)),
    'block.header_sequence': (('duplicate', 'highHash', 'prevBlockNotFound', 'prevBlockInvalid', 'failedAncestor')
                              + tuple('contextual.' + c for c in CTX_HEADER)),
}
assert [len(v) for v in INVENTORY.values()] == [9, 15, 7, 4, 33, 12]
# The table of paths that no request of their operation reaches (section 9.2). A case that names one fails the run.
UNREACHABLE = {
    'block.check': ('transaction.oversize',),
    'block.validate': ('checkBlock.transaction.oversize', 'checkBlock.header', 'contextualHeader.badForkPriorToCheckpoint',
                       'contextualBody.badBlkWeight', 'connect.checkBlock', 'connect.txInputs.feeNegative',
                       'connect.txInputs.feeOutOfRange'),
}
# The inventory of section 9.2 has 80 paths, and a run requires each of them (condition 3 of section 9.2).
assert sum(len(v) for v in INVENTORY.values()) == 80
STOP = {'header', 'script'}     # CheckPowError and ScriptError are not counted (section 9.2)
CONSTRUCTOR = re.compile(r'DogeLib(?:\.\w+)*?\.([A-Z]\w*)\.([a-z]\w*)')


def path_of(diagnostic: str) -> str | None:
    """The constructor path that a Lean diagnostic names, as dotted constructor names, or None.

    The path stops at `header`, whose `CheckPowError` the inventory does not count, and at `script`,
    where it keeps the Boolean `mandatory` and not the `ScriptError`."""
    if not isinstance(diagnostic, str):
        return None
    names = []
    for match in CONSTRUCTOR.finditer(diagnostic):
        if match.group(1) in ('CheckPowError', 'ScriptError'):
            break
        if match.group(1) == 'HeaderStepError':
            continue    # the step's wrapper of a HeaderRejection, where the paths of block.header_sequence start
        names.append(match.group(2))
        if match.group(2) == 'script':
            flag = re.search(r'ConnectBlockError\.script \d+ \d+ (true|false)', diagnostic)
            names.append(flag.group(1) if flag else '?')
            break
        if match.group(2) in STOP:
            break
    return '.'.join(names) or None


def unreachable(op: str, path: str) -> bool:
    return any(path == p or path.startswith(p + '.') for p in UNREACHABLE.get(op, ()))


def site_of(op: str, reason: str | None, path: str | None) -> str | None:
    """The reject site of section 3.2 at which a rejection ended, from Core's reason and the oracle's path.

    Two sites share `bad-blk-sigops`, and the path separates them. `bad-txns-nonfinal` of
    `ConnectBlock` (line 1958) has no path of the Lean definition of `ContextualCheckBlock`."""
    if reason is None:
        return None
    name = reason.split(' (')[0]
    name = 'bad-version' if name.startswith('bad-version(') else name
    if name in OUT_OF_SCOPE or name == '':
        return f'{name}@{OUT_OF_SCOPE.get(name, "?")}'
    if name == 'bad-blk-sigops':
        return 'bad-blk-sigops@1969' if (path or '').startswith('connect.') else 'bad-blk-sigops@2994'
    if name == 'bad-prevblk' and op == 'block.header_sequence':
        import campaign_headers
        site = campaign_headers.LEAN_PREVBLK.get(path or '')
        return site or 'bad-prevblk@?'
    if name == 'bad-txns-nonfinal' and op == 'block.validate' and path != 'contextualBody.nonFinal':
        return 'bad-txns-nonfinal@1958'
    matches = [key for key, site in SITES.items() if site[1] == name]
    return matches[0] if len(matches) == 1 else f'{name}@?'


# ---------------------------------------------------------------------------
# Seeds

_rule = None


def rule_blocks() -> dict[int, bytes]:
    """The 17 committed rule-change blocks of `tests/block/mainnet-blocks/rule-changes`."""
    global _rule
    if _rule is None:
        _rule = {record['height']: raw for record, raw in fixture_blocks(RULE_DIR)}
    return _rule


_bases = {}


def base(height: int) -> Base:
    if height not in _bases:
        _bases[height] = Base(height)
    return _bases[height]


GENESIS_TIME, GENESIS_BITS = 1386325540, 0x1e0ffff0
# The mainnet genesis hash in internal byte order (src/chainparams.cpp, line 160).
GENESIS_HASH = bytes.fromhex('1a91e3dace36e2be3bf030a65679fe821aa1d6ef92e7c9902eb318182c355691')[::-1]


def median_time(chain: list[dict]) -> int:
    """`GetMedianTimePast` of the predecessor: the median of the times of its last 11 entries (src/chain.h)."""
    times = sorted(entry['time'] for entry in chain[:11])
    return times[len(times) // 2]


class Context:
    """The seed of a plan: the header, the payload, the chain and the state of a made or a real block."""

    def __init__(self, seed: dict):
        self.seed = seed
        kind, height = seed['kind'], seed['height']
        self.height = height
        self.prefix = []
        self.coins = []
        self.ancestor = None
        self.adjusted_time = ADJUSTED_TIME
        if kind in ('made', 'real'):
            ctx = base(height)
            raw = rule_blocks()[height]
            header, txs = split_block(raw)
            self.header, self.payload = header[:80], header[80:]
            self.chain = ctx.chain
            self.ancestor = ctx.ancestor
            self.real_txs = txs if kind == 'real' else None
        elif kind == 'genesis':
            # The made chain from the genesis block (section 4): heights 1 to 239 keep the genesis bits.
            assert 1 <= height < 240
            genesis = genesis_block()
            self.prefix = [genesis]
            prev = sha256d(genesis[:80])
            for h in range(1, height):
                cb = transaction([txin(NULL_PREVOUT, b'\x51\x51' + le(h, 2))], [txout(0)])
                data = (le(1, 4) + prev + root_of([cb]) + le(GENESIS_TIME + 60 * h, 4) + le(GENESIS_BITS, 4) + le(0, 4)
                        + compact_size(1) + cb)
                self.prefix.append(data)
                prev = sha256d(data[:80])
            self.header = le(1, 4) + prev + bytes(32) + le(GENESIS_TIME + 60 * height, 4) + le(GENESIS_BITS, 4) + le(0, 4)
            self.payload = b''
            self.chain = [{'height': h, 'time': GENESIS_TIME + 60 * h if h else GENESIS_TIME, 'bits': GENESIS_BITS}
                          for h in range(height - 1, -1, -1)]
            self.real_txs = None
        elif kind == 'derived':
            # A real block of a corpus range on its derived state (section 5.5, campaign_states).
            import campaign_states
            st = campaign_states.state(seed['range'], height)
            self.state = st
            self.header, self.payload = st.header, st.payload
            self.chain = st.meta['chain']
            self.ancestor = None if st.meta['bip34_ancestor_hex'] is None else bytes.fromhex(st.meta['bip34_ancestor_hex'])
            self.adjusted_time = st.meta['adjusted_time']
            self.real_txs = list(st.raw_txs)
        else:
            raise ValueError(f'unknown seed {kind}')

    @property
    def aux_bit(self) -> int:
        return int.from_bytes(self.header[:4], 'little') & 0x100

    def mtp(self) -> int:
        return median_time(self.chain)


# ---------------------------------------------------------------------------
# Drafts: a block under construction, which the mutations change


def cb_spec(height: int, value: int = 0) -> dict:
    return {'ins': [{'prev': 'null', 'script': None, 'seq': 0xffffffff}], 'outs': [{'value': value, 'script': '51'}],
            'version': 1, 'lock': 0, 'witness': None}


def spend_spec(prev: bytes, script: bytes = b'', value: int = 900) -> dict:
    return {'ins': [{'prev': prev.hex(), 'script': script.hex(), 'seq': 0xffffffff}],
            'outs': [{'value': value, 'script': '51'}], 'version': 1, 'lock': 0, 'witness': None}


COIN_PLAIN = coin_id(1)                   # a made coin with the script OP_1
COIN_P2SH = coin_id(2)                    # a made coin of P2SH, whose redeem script is OP_1
MISSING = coin_id(3)                      # a transaction ID with no coin


def made_coins(height: int) -> list[dict]:
    return [{'txid_hex': COIN_PLAIN.hex(), 'coinbase': False, 'height': height - 1000,
             'outputs': [{'n': 0, 'value': '1000', 'script_hex': '51'}]},
            {'txid_hex': COIN_P2SH.hex(), 'coinbase': False, 'height': height - 1000,
             'outputs': [{'n': 0, 'value': '1000', 'script_hex': p2sh(TRUE).hex()}]}]


class Draft:
    def __init__(self, plan: dict):
        self.plan = plan
        self.ctx = Context(plan['seed'])
        self.op = plan.get('op', 'block.validate')
        self.version = int.from_bytes(self.ctx.header[:4], 'little')
        self.time = int.from_bytes(self.ctx.header[68:72], 'little')
        self.bits = int.from_bytes(self.ctx.header[72:76], 'little')
        self.nonce = int.from_bytes(self.ctx.header[76:80], 'little')
        self.root = None            # None: the fix-up of section 5.4, rule 1
        self.check_pow = plan['seed']['kind'] in ('real', 'derived')
        self.check_merkle_root = True
        self.mode = 'base'
        self.sd = None              # the state of a derived seed (campaign_states.StateDraft)
        self.recompute_root = False
        self.then_real = bool(plan.get('then_real'))
        if plan['seed']['kind'] == 'derived':
            import campaign_states
            self.sd = campaign_states.StateDraft(self.ctx.state)
            self.mode = self.ctx.state.meta['mode']
        self.known_checkpoints = []
        self.header_chain = None    # block.contextual_check: the chain of another candidate height
        self.coins = []
        self.real = self.ctx.real_txs is not None
        self.fixed = set()          # fields that a mutation aims at, which the fix-ups leave
        self.bip30 = []             # positions of transactions whose ID gets an unspent supplied coin
        self.claim = None           # the coinbase amount of the class *Subsidy and coinbase amount*
        self.coin_tags = 100        # the next tag of a made coin of a mutation
        if self.real:
            self.txs = list(self.ctx.real_txs)
        else:
            height = self.ctx.height
            self.txs = [cb_spec(height)]
            if plan.get('txs', 'coinbase') == 'spends':
                self.txs.append(spend_spec(COIN_PLAIN + le(0, 4)))
                self.txs.append(spend_spec(COIN_P2SH + le(0, 4), push(TRUE)))
            if plan['seed']['kind'] != 'genesis':
                self.coins = made_coins(height)


def tx_bytes(spec: dict, height: int, wire: bool = True) -> bytes:
    """The serialization of a transaction spec, in the extended form when it has witness data and `wire`."""
    ins = []
    for item in spec['ins']:
        prev = NULL_PREVOUT if item['prev'] == 'null' else bytes.fromhex(item['prev'])
        script = item['script']
        if script is None:
            # Section 5.4, rule 2: from BIP34Height the coinbase starts with the height (lines 3146 to 3151).
            script = ((push(script_num(height)) if height >= BIP34_HEIGHT else b'') + b'\x51\x51').hex()
        ins.append(txin(prev, bytes.fromhex(script), item['seq']))
    outs = [le(o['value'] % 2**64, 8) + compact_size(len(bytes.fromhex(o['script']))) + bytes.fromhex(o['script'])
            for o in spec['outs']]
    base_bytes = transaction(ins, outs, version=spec['version'], lock=spec['lock'])
    if not wire or not spec.get('witness'):
        return base_bytes
    witness = b''.join(compact_size(len(stack)) + b''.join(compact_size(len(bytes.fromhex(x))) + bytes.fromhex(x)
                                                           for x in stack) for stack in spec['witness'])
    head = base_bytes[:4]
    return head + b'\x00\x01' + base_bytes[4:-4] + witness + base_bytes[-4:]


def with_witness(base_bytes: bytes, inputs: int) -> bytes:
    """A real base transaction in the extended form, with one item in the witness of each input."""
    witness = (compact_size(1) + compact_size(1) + b'\x01') * inputs
    return base_bytes[:4] + b'\x00\x01' + base_bytes[4:-4] + witness + base_bytes[-4:]


def input_count(base_bytes: bytes) -> int:
    n = base_bytes[4]
    assert n < 0xfd
    return n


# ---------------------------------------------------------------------------
# Mutation operators. Each one changes a draft, and names the field that it aims at.

OPS = {}


def operator(name, cls):
    def register(function):
        OPS[name] = (cls, function)
        return function
    return register


@operator('version', 'Header fields')
def op_version(d: Draft, value):
    d.version = value % 2**32
    d.fixed.add('version')


@operator('base_version', 'Header fields')
def op_base_version(d: Draft, value):
    # GetBaseVersion is nVersion % VERSION_AUXPOW (src/primitives/pureheader.h, lines 88 to 95).
    d.version = (d.version & ~0xff) | value
    d.fixed.add('version')


@operator('time', 'Header fields')
def op_time(d: Draft, value):
    anchor = {'mtp': d.ctx.mtp(), 'adjusted': d.ctx.adjusted_time, 'seed': d.time}[value['at']]
    d.time = (anchor + value['delta']) % 2**32
    d.fixed.add('time')


@operator('bits_delta', 'Header fields')
def op_bits(d: Draft, value):
    d.bits = (d.bits + value) % 2**32


@operator('nonce_delta', 'Header fields')
def op_nonce(d: Draft, value):
    d.nonce = (d.nonce + value) % 2**32


@operator('root', 'Block structure and order')
def op_root(d: Draft, value):
    d.root = bytes.fromhex(value)
    d.fixed.add('root')


@operator('no_txs', 'Block structure and order')
def op_no_txs(d: Draft, value):
    d.txs = []


@operator('drop_coinbase', 'Block structure and order')
def op_drop_coinbase(d: Draft, value):
    d.txs = d.txs[1:]


@operator('second_coinbase', 'Block structure and order')
def op_second_coinbase(d: Draft, value):
    extra = cb_spec(d.ctx.height)
    extra['ins'][0]['script'] = '5152'
    d.txs.append(extra)


@operator('dup_tail', 'Block structure and order')
def op_dup_tail(d: Draft, value):
    # CVE-2012-2459: a longer list with the same root, in which Core joins two equal hashes (lines 2958 to 2962).
    current = [t if isinstance(t, bytes) else tx_bytes(t, d.ctx.height, wire=False) for t in d.txs]
    longer = merkle_duplication(current)
    if longer is None:
        raise Skip('no tail repeat keeps the root')
    d.txs = d.txs + d.txs[len(d.txs) - (len(longer) - len(current)):]


@operator('bad_tx', 'Transaction form')
def op_bad_tx(d: Draft, value):
    """Append a transaction of one faulty form. Its input names no coin, because CheckBlock rejects it first."""
    prev = (MISSING + le(0, 4)).hex()
    tx = {'ins': [{'prev': prev, 'script': '', 'seq': 0xffffffff}], 'outs': [{'value': 1, 'script': '51'}],
          'version': 1, 'lock': 0, 'witness': None}
    if value == 'no_inputs':
        tx['ins'] = []
    elif value == 'no_outputs':
        tx['outs'] = []
    elif value == 'negative':
        tx['outs'][0]['value'] = -1
    elif value == 'toolarge':
        tx['outs'][0]['value'] = MAX_MONEY + 1
    elif value == 'total_toolarge':
        tx['outs'] = [{'value': MAX_MONEY, 'script': '51'}, {'value': 1, 'script': '51'}]
    elif value == 'total_max':
        tx['outs'] = [{'value': MAX_MONEY - 1, 'script': '51'}, {'value': 1, 'script': '51'}]
    elif value == 'dup_input':
        tx['ins'] = tx['ins'] * 2
    elif value == 'null_prevout':
        tx['ins'] = [tx['ins'][0], {'prev': 'null', 'script': '', 'seq': 0xffffffff}]
    else:
        raise ValueError(value)
    d.txs.append(tx)


@operator('cb_script_len', 'Transaction form')
def op_cb_script_len(d: Draft, value):
    d.txs[0]['ins'][0]['script'] = ('51' * value)
    d.fixed.add('cb_script')


@operator('out_value', 'Transaction form')
def op_out_value(d: Draft, value):
    d.txs[value['tx'] % len(d.txs)]['outs'][0]['value'] = value['value']


@operator('size', 'Sizes')
def op_size(d: Draft, value):
    """Pad the coinbase output with one push, so that the base size of the block is `value` bytes."""
    payload = len(d.ctx.payload)

    def build(n):
        d.txs[0]['outs'] = [{'value': 0, 'script': one_push(n).hex()}]
        return 80 + payload + len(compact_size(len(d.txs))) + sum(len(tx_bytes(t, d.ctx.height, wire=False))
                                                                    for t in d.txs)
    padded(lambda n: build(n), value, measure=lambda size: size)


@operator('sigops', 'Signature operations')
def op_sigops(d: Draft, value):
    """Legacy signature operations: `count` OP_CHECKSIG in coinbase outputs, then the extra ones at `where`.

    GetLegacySigOpCount counts each OP_CHECKSIG of each scriptSig and scriptPubKey as one (CheckBlock,
    lines 2989 to 2994). CheckBlock rejects a count above 20,000 (MAX_BLOCK_SIGOPS_COST over
    WITNESS_SCALE_FACTOR)."""
    base_count, where = value['count'], value['where']
    outs = []
    while base_count:
        n = min(base_count, 5000)
        outs.append({'value': 0, 'script': (bytes([OP_CHECKSIG]) * n).hex()})
        base_count -= n
    d.txs[0]['outs'] = outs or [{'value': 0, 'script': '51'}]
    extra = bytes([OP_0, OP_IF, OP_CHECKSIG, OP_ENDIF]).hex()
    if where == 'output':
        d.txs[0]['outs'].append({'value': 0, 'script': (bytes([OP_CHECKSIG])).hex()})
    elif where == 'script_sig':
        # A spend of the plain coin whose scriptSig holds one OP_CHECKSIG that does not run.
        d.txs.append({'ins': [{'prev': (COIN_PLAIN + le(0, 4)).hex(), 'script': extra + '51', 'seq': 0xffffffff}],
                      'outs': [{'value': 1, 'script': '51'}], 'version': 1, 'lock': 0, 'witness': None})
    elif where == 'coinbase_sig':
        script = ((push(script_num(d.ctx.height)) if d.ctx.height >= BIP34_HEIGHT else b'').hex() + extra)
        d.txs[0]['ins'][0]['script'] = script
        d.fixed.add('cb_script')
    elif where != 'none':
        raise ValueError(where)


@operator('lock', 'Time and finality')
def op_lock(d: Draft, value):
    """Set the lock time and the sequences of one transaction. The lock time is an offset from the
    block's height (`by` height) or from the block's time (`by` time)."""
    tx = d.txs[value['tx'] % len(d.txs)]
    anchor = d.ctx.height if value['by'] == 'height' else d.time
    tx['lock'] = max(0, anchor + value['delta']) % 2**32
    for item in tx['ins']:
        item['seq'] = value['seq']


@operator('cb_height', 'BIP30 and BIP34')
def op_cb_height(d: Draft, value):
    """The coinbase scriptSig against `CScript() << nHeight` (lines 3146 to 3151)."""
    h = d.ctx.height
    expect = push(script_num(h))
    script = {'none': b'\x51\x51',
              'truncated': expect[:-1],
              'other': push(script_num(h + 1)) + b'\x51',
              'padded': bytes([len(script_num(h)) + 1]) + script_num(h) + b'\x00' + b'\x51',
              'kept': expect + b'\x51\x51'}[value]
    d.txs[0]['ins'][0]['script'] = script.hex()
    d.fixed.add('cb_script')


@operator('witness', 'Witness data')
def op_witness(d: Draft, value):
    """Witness data in a transaction of the block's list. The transaction ID, and so the root, stays."""
    index = value % len(d.txs)
    d.mode = 'allow_witness'
    if d.real:
        d.txs[index] = with_witness(d.txs[index], input_count(d.txs[index]))
    else:
        d.txs[index]['witness'] = [['01'] for _ in d.txs[index]['ins']]


@operator('real_lock', 'Block structure and order')
def op_real_lock(d: Draft, value):
    """Change the lock time of the last real transaction, and keep the root: `bad-txnmrklroot`."""
    tx = d.txs[-1]
    d.txs[-1] = tx[:-4] + le((int.from_bytes(tx[-4:], 'little') + 1) % 2**32, 4)
    d.fixed.add('root')
    d.root = bytes.fromhex(d.ctx.header[36:68].hex())


@operator('checkpoint', 'Header fields')
def op_checkpoint(d: Draft, value):
    d.known_checkpoints = value


@operator('header_chain', 'Header fields')
def op_header_chain(d: Draft, value):
    """block.contextual_check: judge the 80-byte header on the chain of another candidate height."""
    d.header_chain = value



# The operators of ConnectBlock, CheckTxInputs and CheckInputs, on the made coins of a made block.


def add_coin(d: Draft, value: int, script: bytes, height: int | None = None, coinbase: bool = False) -> bytes:
    """A supplied coin of a new transaction ID, inside the bounds of the `coins` argument (section 5.5)."""
    if d.ctx.seed['kind'] != 'made':
        raise Skip('only a made block gets made coins')
    d.coin_tags += 1
    txid = coin_id(d.coin_tags)
    height = d.ctx.height - 1000 if height is None else height
    d.coins.append({'txid_hex': txid.hex(), 'coinbase': coinbase, 'height': height,
                    'outputs': [{'n': 0, 'value': str(value), 'script_hex': script.hex()}]})
    return txid + le(0, 4)


def spend_of(points: list[bytes], scripts: list[bytes] | None = None, values=(1,), seq: int = 0xffffffff,
             lock: int = 0) -> dict:
    scripts = scripts or [b''] * len(points)
    return {'ins': [{'prev': p.hex(), 'script': s.hex(), 'seq': seq} for p, s in zip(points, scripts)],
            'outs': [{'value': v, 'script': '51'} for v in values], 'version': 1, 'lock': lock, 'witness': None}


def spec_txid(spec: dict, height: int) -> bytes:
    return sha256d(tx_bytes(spec, height, wire=False))


@operator('missing', 'Coins and inputs')
def op_missing(d: Draft, value):
    """An outpoint without a coin: `HaveInputs` fails (lines 1944 to 1946)."""
    d.txs.append(spend_of([MISSING + le(0, 4)]))


@operator('double_spend', 'Coins and inputs')
def op_double_spend(d: Draft, value):
    """A coin that an earlier transaction of the block spent (lines 1944 to 1946). The two spends pay
    other amounts, so their IDs differ."""
    point = add_coin(d, 1000, TRUE)
    d.txs.append(spend_of([point], values=(1,)))
    d.txs.append(spend_of([point], values=(2,)))


@operator('fund_order', 'Block structure and order')
def op_fund_order(d: Draft, value):
    """A transaction and the one that funds it, in the order `value`: `reversed` puts the spend first."""
    parent = spend_of([add_coin(d, 1000, TRUE)], values=(900,))
    child = spend_of([spec_txid(parent, d.ctx.height) + le(0, 4)], values=(800,))
    d.txs += [child, parent] if value == 'reversed' else [parent, child]


@operator('coinbase_coin', 'Coins and inputs')
def op_coinbase_coin(d: Draft, value):
    """A spend of a coinbase coin at depth `value` below the block (lines 1430 to 1437)."""
    d.txs.append(spend_of([add_coin(d, 1000, TRUE, height=d.ctx.height - value, coinbase=True)]))


@operator('value_sum', 'Coins and inputs')
def op_value_sum(d: Draft, value):
    """`over`: two coins of 0.6 MAX_MONEY in one transaction, whose sum leaves MoneyRange (lines 1440 to 1443).
    `max`: one coin of MAX_MONEY spent whole."""
    if value == 'over':
        points = [add_coin(d, 6 * MAX_MONEY // 10, TRUE) for _ in range(2)]
        d.txs.append(spend_of(points))
    else:
        d.txs.append(spend_of([add_coin(d, MAX_MONEY, TRUE)], values=(MAX_MONEY,)))


@operator('below_out', 'Coins and inputs')
def op_below_out(d: Draft, value):
    """A coin of 1,000 koinu and an output of 1,000 plus `value` (lines 1446 to 1448)."""
    d.txs.append(spend_of([add_coin(d, 1000, TRUE)], values=(1000 + value,)))


@operator('bip30', 'BIP30 and BIP34')
def op_bip30(d: Draft, value):
    """An unspent supplied coin under the ID of the transaction at position `value` (lines 1881 to 1887)."""
    d.bip30.append(value % len(d.txs))


@operator('cb_amount', 'Subsidy and coinbase amount')
def op_cb_amount(d: Draft, value):
    """The coinbase claims the subsidy and the fees plus `delta` koinu (lines 1994 to 2001).

    With `fee`, a spend pays a fee of 12,345 koinu. Below height 145,000 the subsidy is random, and
    `bound` replaces `delta`. The subsidy is `(1 + rand) * COIN` with `rand` from 1 to
    `(1000000 >> halvings) - 1` (src/dogecoin.cpp, lines 16 to 21 and 136 to 141). So `high` claims one
    koinu above the largest subsidy of the height, and `low` claims one coin, below the smallest."""
    if value.get('fee'):
        d.txs.append(spend_of([add_coin(d, 50000, TRUE)], values=(37655,)))
    d.claim = value
    d.fixed.add('cb_amount')


# The P2SH redeem scripts of the sigop cases of scripts/oracle_block_validate.py (lines 1959 to 1969).
HEAVY = unexecuted(bytes([OP_CHECKMULTISIG]) * 100)                     # 100 times 20
SIXTEEN = unexecuted(bytes([OP_16, OP_CHECKMULTISIG]))                  # 16 in the accurate count
ONE = unexecuted(bytes([OP_1, OP_CHECKMULTISIG]))                       # 1 in the accurate count
ACCURATE = unexecuted(bytes([OP_16, OP_CHECKMULTISIG]) * 100)           # 1,600, and 2,000 in the inaccurate count
QUARTER = unexecuted(bytes([OP_CHECKMULTISIG]) * 20)                    # 400
SIGOP_CASES = ('exact', 'over_p2sh', 'over_next_tx', 'over_output', 'over_coinbase', 'accurate', 'accurate_over',
               'empty_last', 'malformed', 'not_push_only', 'plain')


@operator('sigops_p2sh', 'Signature operations')
def op_sigops_p2sh(d: Draft, value):
    """Signature operations of P2SH inputs, which `ConnectBlock` adds to the legacy ones (lines 1961 to 1969).

    `GetP2SHSigOpCount` counts the last push of a push-only scriptSig of a P2SH coin with the
    accurate count, which reads OP_1 to OP_16 before OP_CHECKMULTISIG (src/script/script.cpp)."""
    heavies = [add_coin(d, 1000, p2sh(HEAVY)) for _ in range(11)]
    full = [push(HEAVY)] * 10

    def extra(script):
        return add_coin(d, 1000, p2sh(script))

    if value == 'exact':
        d.txs.append(spend_of(heavies[:10], full))
    elif value == 'over_p2sh':
        d.txs.append(spend_of(heavies[:10] + [extra(ONE)], full + [push(ONE)]))
    elif value == 'over_next_tx':
        d.txs += [spend_of(heavies[:10], full), spend_of([extra(ONE)], [push(ONE)])]
    elif value == 'over_output':
        tx = spend_of(heavies[:10], full)
        tx['outs'].append({'value': 1, 'script': bytes([OP_CHECKSIG]).hex()})
        d.txs.append(tx)
    elif value == 'over_coinbase':
        d.txs[0]['outs'] = [{'value': o['value'], 'script': bytes([OP_CHECKSIG]).hex()} for o in d.txs[0]['outs']][:1]
        d.txs.append(spend_of(heavies[:10], full))
    elif value == 'accurate':
        d.txs.append(spend_of(heavies[:9] + [extra(ACCURATE), extra(QUARTER)], full[:9] + [push(ACCURATE), push(QUARTER)]))
    elif value == 'accurate_over':
        d.txs.append(spend_of(heavies[:9] + [extra(ACCURATE), extra(QUARTER), extra(SIXTEEN)],
                              full[:9] + [push(ACCURATE), push(QUARTER), push(SIXTEEN)]))
    elif value == 'empty_last':
        d.txs.append(spend_of(heavies, full + [push(HEAVY) + bytes([OP_1])]))
    elif value == 'malformed':
        d.txs.append(spend_of(heavies, full + [push(HEAVY)[:-1]]))
    elif value == 'not_push_only':
        d.txs.append(spend_of(heavies, full + [bytes([OP_NOP]) + push(HEAVY)]))
    elif value == 'plain':
        d.txs.append(spend_of(heavies[:10] + [add_coin(d, 1000, TRUE)], full + [push(HEAVY)]))
    else:
        raise ValueError(value)


SIGNED_VARIANTS = ('good', 'nonstrict', 'sig_byte', 'nonstrict_wrong', 'hash_type', 'pubkey')


@operator('signed', 'Scripts')
def op_signed(d: Draft, value):
    """A spend of a made P2PK coin of key 1, signed by `core-signer` after the other mutations (section 5.4,
    rule 3), then changed by the variant:

    - `nonstrict`: R gets one more leading zero byte, which Core's lax parser reads and strict DER refuses;
    - `sig_byte`: the last byte of S changes, so the signature is for no digest;
    - `nonstrict_wrong`: both;
    - `hash_type`: the hash type byte is SIGHASH_NONE, so the digest is another one;
    - `pubkey`: the coin's public key has another last byte."""
    script = P2PK
    if value == 'pubkey':
        script = P2PK[:33] + bytes([P2PK[33] ^ 1]) + P2PK[34:]
    tx = spend_of([add_coin(d, 1000, script)], values=(900,))
    tx['ins'][0]['sign'] = {'code': script.hex(), 'variant': value}
    d.txs.append(tx)


LOCKED = push(script_num(100)) + bytes([OP_CLTV, OP_DROP, OP_1])


@operator('cltv', 'Scripts')
def op_cltv(d: Draft, value):
    """A spend of a coin `100 OP_CHECKLOCKTIMEVERIFY OP_DROP OP_1` with lock time `value` and sequence 0."""
    d.txs.append(spend_of([add_coin(d, 1000, LOCKED)], seq=0, lock=value))


@operator('p2sh_fail', 'Scripts')
def op_p2sh_fail(d: Draft, value):
    """A P2SH coin whose redeem script OP_0 leaves false on the stack."""
    d.txs.append(spend_of([add_coin(d, 1000, p2sh(FALSE))], [push(FALSE)]))


class Skip(Exception):
    """A plan that its seed cannot hold, such as a tail repeat on a list without one."""


# ---------------------------------------------------------------------------
# Building the requests of a plan


def apply(plan: dict) -> Draft:
    d = Draft(plan)
    if 'txs_hex' in plan:
        d.txs = [bytes.fromhex(t) for t in plan['txs_hex']]
    import campaign_states
    for m in plan['mutations']:
        try:
            if m['op'] in campaign_states.STATE_OPS:
                if d.sd is None:
                    raise Skip('a state mutation needs a derived seed')
                campaign_states.STATE_OPS[m['op']](d.sd, m.get('value'))
            else:
                OPS[m['op']][1](d, m.get('value'))
        except (IndexError, ZeroDivisionError, LookupError):
            # An earlier mutation removed the transaction that this one aims at.
            raise Skip(f"{m['op']} has no target") from None
        except campaign_states.Skip as error:
            raise Skip(str(error)) from None
    # The reducer's changes of a plan (section 7, steps 2 and 6), after the mutations: the real
    # transactions that it drops, by ID, and the inputs and outputs of made transactions that it trims.
    drop = set(plan.get('drop_txs', ()))
    if drop:
        kept = [t for t in d.txs if not (isinstance(t, bytes) and read_tx(t, 0)[0]['txid'].hex() in drop)]
        if len(kept) == len(d.txs) or not kept or kept[0] is not d.txs[0]:
            raise Skip('nothing to drop, or the coinbase')
        d.txs = kept
        d.recompute_root = True
    for trim in plan.get('trim', ()):
        tx = d.txs[trim['tx']] if trim['tx'] < len(d.txs) else None
        if not isinstance(tx, dict) or len(tx[trim['side']]) <= 1 or trim['index'] >= len(tx[trim['side']]):
            raise Skip('nothing to trim')
        d.txs[trim['tx']] = dict(tx, **{trim['side']: [x for i, x in enumerate(tx[trim['side']]) if i != trim['index']]})
    if drop and d.real:
        d.check_pow = False     # the dropped transactions change the root, so the header has no proof of work
    for flag, value in plan.get('flags', {}).items():
        setattr(d, flag, value)
    return d


def block_of(d: Draft) -> bytes:
    height = d.ctx.height
    wires = [t if isinstance(t, bytes) else tx_bytes(t, height) for t in d.txs]
    bases = [t if isinstance(t, bytes) else tx_bytes(t, height, wire=False) for t in d.txs]
    if d.real and d.root is None and not d.recompute_root:
        root = d.ctx.header[36:68]
    else:
        root = d.root if d.root is not None else root_of(bases)
    header = (le(d.version, 4) + d.ctx.header[4:36] + root + le(d.time, 4) + le(d.bits, 4) + le(d.nonce, 4))
    return header + d.ctx.payload + compact_size(len(wires)) + b''.join(wires)


def keeps_payload(d: Draft, data: bytes) -> bool:
    """The emitted block keeps its seed's AuxPoW payload and AuxPoW bit (section 4)."""
    payload = d.ctx.payload
    return (int.from_bytes(data[:4], 'little') & 0x100) == d.ctx.aux_bit and data[80:80 + len(payload)] == payload


class PayloadChanged(Exception):
    pass


class NeedSignatures(Exception):
    """A plan whose made spends need signatures of `core-signer --sign` that the caller has not given."""

    def __init__(self, requests: list[dict]):
        super().__init__(f'{len(requests)} signatures needed')
        self.requests = requests


def signing_request(tx: bytes, index: int, code: str) -> dict:
    """A request of `core-signer --sign`: key 1, SIGHASH_ALL (docs/campaign.md)."""
    return {'tx_hex': tx.hex(), 'input_index': index, 'script_code_hex': code, 'hash_type': 1, 'key_ids': [1]}


def signing_key(request: dict) -> str:
    return json.dumps({k: v for k, v in request.items() if k != 'id'}, sort_keys=True)


def vary(sig: bytes, variant: str) -> bytes:
    """Change a DER signature with its hash type byte, as the variant of `op_signed` says."""
    der, hash_type = sig[:-1], sig[-1]
    assert der[0] == 0x30 and der[2] == 0x02
    r_len = der[3]
    r = der[4:4 + r_len]
    assert der[4 + r_len] == 0x02
    s_ = der[6 + r_len:6 + r_len + der[5 + r_len]]
    if variant in ('sig_byte', 'nonstrict_wrong'):
        s_ = s_[:-1] + bytes([s_[-1] ^ 1])
    if variant in ('nonstrict', 'nonstrict_wrong'):
        r = b'\x00' + r
    if variant == 'hash_type':
        hash_type = 2
    body = b'\x02' + bytes([len(r)]) + r + b'\x02' + bytes([len(s_)]) + s_
    return b'\x30' + bytes([len(body)]) + body + bytes([hash_type])


def fees_of(d: Draft) -> int:
    """The fees of the made transactions: the supplied coins and earlier outputs they spend, less their outputs."""
    values = {bytes.fromhex(e['txid_hex']) + le(o['n'], 4): int(o['value']) for e in d.coins for o in e['outputs']}
    fees = 0
    for k, t in enumerate(d.txs):
        if isinstance(t, bytes):
            raise Skip('a real block gets no claim')
        if k:
            fees += (sum(values.get(bytes.fromhex(i['prev']), 0) for i in t['ins'] if i['prev'] != 'null')
                     - sum(o['value'] for o in t['outs']))
        txid = spec_txid(t, d.ctx.height)
        for n, o in enumerate(t['outs']):
            values[txid + le(n, 4)] = o['value']
    return fees


def fix_up(d: Draft, signatures: dict | None):
    """The fix-ups of section 5.4 that follow the transactions: the coinbase claim, the signatures of
    made spends (rule 3), and the coins of the BIP30 mutations. The Merkle root follows in `block_of`."""
    height = d.ctx.height
    if d.claim is not None:
        if not d.txs or isinstance(d.txs[0], bytes) or [i['prev'] for i in d.txs[0]['ins']] != ['null']:
            raise Skip('a claim needs the coinbase first')
        fees = fees_of(d)
        if 'bound' in d.claim:
            top = (1000000 >> (height // 100000)) * COIN
            amount = top + fees + 1 if d.claim['bound'] == 'high' else COIN + fees
        else:
            amount = subsidy(height) + fees + d.claim['delta']
        d.txs[0]['outs'] = [{'value': amount, 'script': '51'}]
    needed = []
    for t in d.txs:
        if isinstance(t, bytes):
            continue
        signed = [i for i, item in enumerate(t['ins']) if 'sign' in item]
        if not signed:
            continue
        unsigned = dict(t, ins=[dict(item, script='') if 'sign' in item else item for item in t['ins']])
        raw = tx_bytes(unsigned, height, wire=False)
        for i in signed:
            item = t['ins'][i]
            request = signing_request(raw, i, item['sign']['code'])
            sig = None if signatures is None else signatures.get(signing_key(request))
            if sig is None:
                needed.append(request)
                continue
            item['script'] = push(vary(bytes.fromhex(sig), item['sign']['variant'])).hex()
    if needed:
        raise NeedSignatures(needed)
    # One entry for each transaction ID: the `coins` argument refuses a repeated one (section 5.5). Two
    # positions can hold one transaction, as after `dup_tail`, and then share one entry. Core looks up the
    # coins of each transaction ID, so one unspent entry under the ID meets the condition (lines 1882 to 1887).
    supplied = {coin['txid_hex'] for coin in d.coins}
    for index in sorted(set(d.bip30)):
        if d.ctx.seed['kind'] != 'made' or index >= len(d.txs) or isinstance(d.txs[index], bytes):
            raise Skip('BIP30 needs a made transaction')
        txid = spec_txid(d.txs[index], height).hex()
        if txid in supplied:
            continue
        supplied.add(txid)
        d.coins.append({'txid_hex': txid, 'coinbase': False, 'height': height - 1000,
                        'outputs': [{'n': 3, 'value': '1000', 'script_hex': '51'}]})


def build(plan: dict, signatures: dict | None = None) -> list[dict]:
    """The requests of a plan. Raise `PayloadChanged` for a block that the generator must drop, and
    `NeedSignatures` for a plan whose made spends need signatures that `signatures` lacks."""
    if plan['op'] == 'block.header_sequence':
        import campaign_headers
        try:
            return campaign_headers.build(plan)
        except campaign_headers.Skip as error:
            raise Skip(str(error)) from None
    d = apply(plan)
    fix_up(d, signatures)
    if d.op == 'tx.check':
        return [{'op': 'tx.check', 'tx_hex': tx_bytes(d.txs[-1], d.ctx.height, wire=False).hex(), 'mode': 'base',
                 'check_duplicate_inputs': True}]
    if d.mode == 'allow_witness' and any(isinstance(t, dict) and not t['ins'] for t in d.txs):
        # In the witness read mode an empty input list reads as the marker of the extended form, so the
        # block does not read, and a request gives a read error instead of a verdict (section 3.3).
        raise Skip('a transaction without inputs does not read in the witness mode')
    data = block_of(d)
    if not keeps_payload(d, data):
        raise PayloadChanged()
    if d.op == 'block.check':
        return [{'op': 'block.check', 'block_hex': data.hex(), 'mode': d.mode, 'check_pow': d.check_pow,
                 'check_merkle_root': d.check_merkle_root}]
    if d.op == 'block.contextual_check_body':
        return [{'op': 'block.contextual_check_body', 'block_hex': data.hex(), 'mode': d.mode, 'chain': d.ctx.chain}]
    if d.op == 'block.contextual_check':
        chain = base(d.header_chain).chain if d.header_chain else d.ctx.chain
        return [{'op': 'block.contextual_check', 'bytes_hex': data[:80].hex(), 'network': 'mainnet', 'chain': chain,
                 'adjusted_time': d.ctx.adjusted_time, 'checkpoints_enabled': True,
                 'known_checkpoints': d.known_checkpoints}]
    assert d.op == 'block.validate'
    if d.sd is not None:
        blocks = [data] + ([d.ctx.state.block] if d.then_real else [])
        return [{'op': 'block.validate', 'mode': d.mode, 'check_pow': d.check_pow,
                 'check_merkle_root': d.check_merkle_root, 'adjusted_time': d.sd.adjusted_time, 'chain': d.sd.request_chain(), 'bip34_ancestor_hex': d.sd.ancestor(),
                 'coins': d.sd.coins_for(blocks), 'blocks_hex': [b.hex() for b in blocks]}]
    # `header_chain` judges the block on the chain of another candidate height, as for block.contextual_check.
    chain_of = base(d.header_chain) if d.header_chain else d.ctx
    req = {'op': 'block.validate', 'mode': d.mode, 'check_pow': d.check_pow, 'check_merkle_root': d.check_merkle_root,
           'adjusted_time': d.ctx.adjusted_time, 'chain': [] if d.ctx.prefix else chain_of.chain,
           'bip34_ancestor_hex': None if chain_of.ancestor is None else chain_of.ancestor.hex(),
           'coins': d.coins, 'blocks_hex': [b.hex() for b in d.ctx.prefix] + [data.hex()]}
    if d.plan.get('restrict'):
        req['coins'] = named_coins(req)     # section 7, step 4
    return [req]


# ---------------------------------------------------------------------------
# Directed plans (section 5.2). Each rule cites the lines of src/validation.cpp that give it.


def rejected(site: str, condition: str | None = None, reason: str | None = None) -> dict:
    _, name, line, score, code = SITES[site]
    return {'site': site, 'condition': condition, 'reason': reason or name, 'dos': score, 'code': code,
            'lines': str(line)}


ACCEPTED = None


def plan(seed: dict, mutations: list, expected, op: str = 'block.validate', txs: str = 'coinbase',
         rule: str = '', cls: str | None = None) -> dict:
    mutations = [dict(op=name, value=value) for name, value in mutations]
    cls = cls or (OPS[mutations[-1]['op']][0] if mutations else 'Control')
    return {'mode': 'directed', 'class': cls, 'op': op, 'seed': seed, 'txs': txs, 'mutations': mutations,
            'expected': expected, 'rule': rule}


def made(height):
    return {'kind': 'made', 'height': height}


def real(height):
    return {'kind': 'real', 'height': height}


def directed_plans() -> list[dict]:
    """The directed cases of stage 1: one for each site and condition of the five check functions."""
    out = []
    add = out.append
    # --- CheckTransaction (lines 527 to 574), through CheckBlock, which passes the reason on (lines 2984 to 2986).
    for kind, site, rule in (('no_inputs', 'bad-txns-vin-empty@531', 'tx.vin.empty() (line 530)'),
                             ('no_outputs', 'bad-txns-vout-empty@533', 'tx.vout.empty() (line 532)'),
                             ('negative', 'bad-txns-vout-negative@543', 'txout.nValue < 0 (line 542)'),
                             ('toolarge', 'bad-txns-vout-toolarge@545', 'txout.nValue > MAX_MONEY (line 544)'),
                             ('total_toolarge', 'bad-txns-txouttotal-toolarge@548',
                              'MAX_MONEY plus 1 leaves MoneyRange (lines 546 and 547)'),
                             ('dup_input', 'bad-txns-inputs-duplicate@557',
                              'CheckBlock calls CheckTransaction with fCheckDuplicateInputs true (lines 2984 and 551 to 557)'),
                             ('null_prevout', 'bad-txns-prevout-null@570',
                              'two inputs, so not a coinbase, and one null outpoint (lines 568 to 570)')):
        for height in (145000, 600001):
            add(plan(made(height), [('bad_tx', kind)], rejected(site), rule=rule))
            add(plan(made(height), [('bad_tx', kind)], rejected(site), op='block.check', rule=rule))
        add(plan(made(145000), [('bad_tx', kind)], rejected(site), op='tx.check', rule=rule))
    add(plan(made(145000), [('bad_tx', 'total_max')], ACCEPTED, op='tx.check',
             rule='an output total of exactly MAX_MONEY is in MoneyRange (line 547)'))
    for n, cond in ((1, 'script below 2 bytes'), (101, 'script above 100 bytes')):
        for op in ('block.validate', 'block.check', 'tx.check'):
            add(plan(made(145000), [('cb_script_len', n)], rejected('bad-cb-length@564', cond), op=op,
                     rule=f'a coinbase scriptSig of {n} bytes (line 563)'))
    for n in (2, 100):
        add(plan(made(145000), [('cb_script_len', n)], ACCEPTED, rule=f'a coinbase scriptSig of {n} bytes passes line 563'))
    # bad-txns-oversize: CheckBlock's size test of line 2972 comes first, so tx.check alone reaches line 536.
    out.append({'mode': 'directed', 'class': 'Transaction form', 'op': 'tx.check', 'seed': made(145000),
                'txs': 'coinbase', 'mutations': [{'op': 'oversize_tx', 'value': 1000001}],
                'expected': rejected('bad-txns-oversize@536'),
                'rule': 'a base serialization of 1,000,001 bytes, above MAX_BLOCK_BASE_SIZE (lines 535 and 536)'})
    out.append({'mode': 'directed', 'class': 'Transaction form', 'op': 'tx.check', 'seed': made(145000),
                'txs': 'coinbase', 'mutations': [{'op': 'oversize_tx', 'value': 1000000}],
                'expected': ACCEPTED, 'rule': 'a base serialization of exactly 1,000,000 bytes passes line 535'})
    # --- CheckBlockHeader (lines 2927 to 2937): a changed nonce of a real header without AuxPoW.
    for height in (144998, 145000, 371336, 600001):
        add(plan(real(height), [('nonce_delta', 1)], rejected('high-hash@2934'),
                 rule='check_pow true, and the scrypt digest of the changed header is above its target '
                      '(CheckAuxPowProofOfWork, line 2933); the generator computes the digest with hashlib.scrypt'))
    # --- CheckBlock (lines 2939 to 3000)
    for height in (145000, 1034383):
        add(plan(made(height), [('root', '00' * 32)], rejected('bad-txnmrklroot@2956'),
                 rule='a Merkle root without its fix-up (lines 2952 to 2956)'))
    for height in (145000, 371337, 3464751):
        add(plan(real(height), [('real_lock', None)], rejected('bad-txnmrklroot@2956'),
                 rule='a changed real transaction under the unchanged header, with check_pow true (lines 2952 to 2956)'))
    add(plan(made(145000), [('dup_tail', None)], rejected('bad-txns-duplicate@2962'), txs='spends',
             rule='a repeated tail with the same root, CVE-2012-2459 (lines 2958 to 2962)'))
    for height in (145000, 371337, 1034383):
        add(plan(real(height), [('dup_tail', None)], rejected('bad-txns-duplicate@2962'),
                 rule='a repeated tail of a real block keeps the header, with check_pow true (lines 2958 to 2962)'))
    add(plan(made(145000), [('no_txs', None)], rejected('bad-blk-length@2973', 'no transaction'),
             rule='block.vtx.empty() (line 2972); the root of an empty list is null, so line 2956 passes'))
    for op in ('block.validate', 'block.check'):
        add(plan(made(145000), [('size', 1000001)], rejected('bad-blk-length@2973', 'base size above 1,000,000 bytes'),
                 op=op, rule='a base size of 1,000,001 bytes (line 2972)'))
        add(plan(made(145000), [('size', 1000000)], ACCEPTED, op=op, rule='a base size of exactly 1,000,000 bytes'))
    add(plan(made(145000), [('drop_coinbase', None)], rejected('bad-cb-missing@2977'), txs='spends',
             rule='the first transaction is not a coinbase (lines 2976 and 2977)'))
    add(plan(made(145000), [('second_coinbase', None)], rejected('bad-cb-multiple@2980'),
             rule='a second coinbase (lines 2978 to 2980)'))
    for where in ('output', 'script_sig', 'coinbase_sig'):
        add(plan(made(145000), [('sigops', {'count': 20000, 'where': where})], rejected('bad-blk-sigops@2994'),
                 rule=f'20,000 legacy operations in coinbase outputs and one more in the {where} (lines 2989 to 2994)'))
    add(plan(made(145000), [('sigops', {'count': 20000, 'where': 'none'})], ACCEPTED,
             rule='exactly 20,000 legacy operations: 80,000 is not above MAX_BLOCK_SIGOPS_COST (line 2993)'))
    # --- ContextualCheckBlockHeader (lines 3066 to 3119)
    for version in (1, 2):
        add(plan(made(600001), [('version', version)], rejected('late-legacy-block@3077'),
                 rule=f'IsLegacy of version {version} from height 371,337 (lines 3073 to 3077, pureheader.h 150 to 155)'))
    add(plan(made(371336), [('version', 1)], ACCEPTED, rule='a legacy block below 371,337 passes lines 3073 to 3086'))
    out.append({'mode': 'directed', 'class': 'Header fields', 'op': 'block.contextual_check', 'seed': made(371337),
                'txs': 'coinbase', 'mutations': [{'op': 'header_chain', 'value': 371336}],
                'expected': rejected('early-auxpow-block@3086'),
                'rule': 'the real AuxPoW header of 371,337 on the chain of candidate height 371,336, where legacy '
                        'blocks are allowed (lines 3082 to 3086)'})
    # The same through block.validate, for the path contextualHeader.earlyAuxpowBlock of section 9.2. The made
    # block keeps the header and the AuxPoW payload of 371,337, and runs with check_pow false.
    add(plan(made(371337), [('header_chain', 371336)], rejected('early-auxpow-block@3086'),
             rule='the made block on the AuxPoW header of 371,337 on the chain of candidate height 371,336, where '
                  'legacy blocks are allowed (lines 3082 to 3086)'))
    for height in (145000, 371337, 600001, 3464751):
        add(plan(made(height), [('bits_delta', 1)], rejected('bad-diffbits@3090'),
                 rule='nBits is not GetNextWorkRequired (lines 3089 and 3090)'))
    add(plan({'kind': 'genesis', 'height': 5}, [('bits_delta', 1)], rejected('bad-diffbits@3090'),
             rule='below height 240 the required bits are those of the predecessor (lines 3089 and 3090)'))
    out.append({'mode': 'directed', 'class': 'Header fields', 'op': 'block.contextual_check', 'seed': made(371336),
                'txs': 'coinbase', 'mutations': [{'op': 'checkpoint', 'value': [371337]}],
                'expected': rejected('bad-fork-prior-to-checkpoint@3099'),
                'rule': 'checkpoints enabled and the known checkpoint 371,337 above the candidate height (lines 3093 to 3099)'})
    out.append({'mode': 'directed', 'class': 'Header fields', 'op': 'block.contextual_check', 'seed': made(371337),
                'txs': 'coinbase', 'mutations': [{'op': 'checkpoint', 'value': [371337]}], 'expected': ACCEPTED,
                'rule': 'a candidate at the height of the last checkpoint passes line 3098'})
    for seed in (made(145000), made(1034383), {'kind': 'genesis', 'height': 15}):
        add(plan(seed, [('time', {'at': 'mtp', 'delta': 0})], rejected('time-too-old@3104'),
                 rule='a block time equal to the median time past (lines 3103 and 3104)'))
        add(plan(seed, [('time', {'at': 'mtp', 'delta': 1})], ACCEPTED, rule='one second above the median time past'))
        add(plan(seed, [('time', {'at': 'adjusted', 'delta': 7201})], rejected('time-too-new@3108'),
                 rule='a block time one second above the adjusted time plus 7,200 (lines 3107 and 3108)'))
        add(plan(seed, [('time', {'at': 'adjusted', 'delta': 7200})], ACCEPTED,
                 rule='a block time at the adjusted time plus 7,200 passes line 3107'))
    add(plan(made(1034383), [('base_version', 2)],
             rejected('bad-version@3115', 'base version below 3 from BIP66Height', 'bad-version(0x00000002)'),
             rule='base version 2 at BIP66Height 1,034,383 (lines 3113 to 3116)'))
    add(plan(made(1034382), [('base_version', 2)], ACCEPTED, rule='base version 2 below BIP66Height'))
    add(plan(made(3464751), [('base_version', 3)],
             rejected('bad-version@3115', 'base version below 4 from BIP65Height', 'bad-version(0x00000003)'),
             rule='base version 3 at BIP65Height 3,464,751 (lines 3113 to 3116)'))
    add(plan(made(3464750), [('base_version', 3)], ACCEPTED, rule='base version 3 below BIP65Height'))
    # --- ContextualCheckBlock (lines 3121 to 3203)
    for height in (145000, 1034384):
        for by in ('height', 'time'):
            add(plan(made(height), [('lock', {'tx': 1, 'by': by, 'delta': 0, 'seq': 0})],
                     rejected('bad-txns-nonfinal@3141'), txs='spends',
                     rule=f'a lock time at the block {by} with a sequence that is not final (IsFinalTx, lines 3137 to 3141)'))
            add(plan(made(height), [('lock', {'tx': 1, 'by': by, 'delta': -1, 'seq': 0})], ACCEPTED, txs='spends',
                     rule=f'a lock time one below the block {by} is final'))
            add(plan(made(height), [('lock', {'tx': 1, 'by': by, 'delta': 0, 'seq': 0xffffffff})], ACCEPTED, txs='spends',
                     rule='final sequences make the transaction final'))
        add(plan(made(height), [('lock', {'tx': 0, 'by': 'height', 'delta': 0, 'seq': 0})],
                 rejected('bad-txns-nonfinal@3141'), rule='the coinbase is tested too (line 3139)'))
    for value, cond in (('none', 'scriptSig shorter than the height push'),
                        ('truncated', 'scriptSig shorter than the height push'),
                        ('other', 'scriptSig without the height push as its prefix'),
                        ('padded', 'scriptSig without the height push as its prefix')):
        for height in (1034383, 3464751):
            add(plan(made(height), [('cb_height', value)], rejected('bad-cb-height@3151', cond),
                     rule=f'coinbase scriptSig {value} at height {height} (lines 3146 to 3151)'))
    add(plan(made(1034382), [('cb_height', 'none')], ACCEPTED, rule='below BIP34Height the height is not required'))
    add(plan(made(1034384), [('cb_height', 'kept')], ACCEPTED, rule='the height push and more bytes'))
    for index in (0, 1):
        add(plan(made(145000), [('witness', index)], rejected('unexpected-witness@3187'), txs='spends',
                 rule='witness data without a commitment, as SegWit is never active (lines 3182 to 3187)'))
    for height in (145000, 3464751):
        add(plan(real(height), [('witness', 1)], rejected('unexpected-witness@3187'),
                 rule='witness data in a real transaction keeps the root, with check_pow true (lines 3182 to 3187)'))
    add(plan(made(145000), [('size', 1000001)], rejected('bad-blk-weight@3199'), op='block.contextual_check_body',
             rule='a base size of 1,000,001 bytes without witness has weight 4,000,004 (lines 3197 to 3199)'))
    add(plan(made(145000), [('size', 1000000)], ACCEPTED, op='block.contextual_check_body',
             rule='weight exactly 4,000,000 is not above MAX_BLOCK_WEIGHT'))
    out += connect_plans()
    # The operations that run one check alone get the same directed cases (section 3.1).
    mirror = {'CheckBlockHeader': 'block.check', 'CheckBlock': 'block.check', 'CheckTransaction': 'block.check',
              'ContextualCheckBlockHeader': 'block.contextual_check', 'ContextualCheckBlock': 'block.contextual_check_body'}
    for p in list(out):
        e = p['expected']
        if p['op'] != 'block.validate' or not e or p['seed']['kind'] == 'genesis':
            continue
        op = mirror.get(SITES[e['site']][0])
        if op is None:
            continue    # ConnectBlock, CheckTxInputs and CheckInputs run only in block.validate
        if op == 'block.check' and SITES[e['site']][0] == 'CheckTransaction':
            continue    # already sent to block.check above
        out.append(dict(p, op=op, rule=p['rule'] + f'; the same rule through {op}'))
    # Accepted controls of each seed with its transactions.
    for height in MADE_HEIGHTS:
        add(plan(made(height), [], ACCEPTED, txs='spends', rule='the made block of the seed'))
    # Stage 3: the header plans of block.header_sequence.
    import campaign_headers
    return out + campaign_headers.directed_plans()


def script_rejected(mandatory: bool, text: str) -> dict:
    site = 'mandatory-script-verify-flag-failed@1512' if mandatory else 'non-mandatory-script-verify-flag@1503'
    return rejected(site, reason=script_reason(mandatory, text))


def connect_plans() -> list[dict]:
    """The directed cases of ConnectBlock (lines 1881 to 2001), CheckTxInputs (lines 1415 to 1459) and
    CheckInputs (lines 1462 to 1512), on made blocks with made coins (exit condition 2)."""
    out = []
    add = out.append
    # --- BIP30. Core skips the test when the ancestor at BIP34Height has the hash BIP34Hash (lines 1877
    # to 1879). The ancestor of a made block is the real block at that height, whose hash is another.
    for height in (145000, 600001, 1034384, 3464751):
        for index, which in ((0, 'the coinbase'), (1, 'a spend')):
            add(plan(made(height), [('bip30', index)], rejected('bad-txns-BIP30@1886'), txs='spends',
                     rule=f'an unspent supplied coin under the ID of {which} of the block (lines 1881 to 1887)'))
    # --- Coins and inputs
    for height in (145000, 1034384):
        add(plan(made(height), [('missing', None)], rejected('bad-txns-inputs-missingorspent@1946'),
                 rule='an outpoint without a coin: HaveInputs fails (lines 1944 to 1946)'))
        add(plan(made(height), [('double_spend', None)], rejected('bad-txns-inputs-missingorspent@1946'),
                 rule='a coin that an earlier transaction of the block spent: UpdateCoins removed it (lines 1944 '
                      'to 1946 and 1989)'))
    for height in (145000, 600001):
        add(plan(made(height), [('fund_order', 'reversed')], rejected('bad-txns-inputs-missingorspent@1946'),
                 rule='a transaction before the one that funds it (lines 1944 to 1946)'))
        add(plan(made(height), [('fund_order', 'ordered')], ACCEPTED,
                 rule='the same two transactions in funding order'))
    # Maturity is that of the coin's height: 30 below 145,000 and 240 from it (line 1433,
    # src/chainparams.cpp lines 92 and 131). A depth below it is premature (lines 1434 to 1437).
    for height, depth, verdict in ((145000, 29, False), (145000, 30, True), (145001, 30, True), (145001, 1, False),
                                   (371337, 239, False), (371337, 240, True), (600001, 239, False),
                                   (600001, 240, True)):
        coin = height - depth
        maturity = 30 if coin < 145000 else 240
        assert (depth >= maturity) == verdict
        add(plan(made(height), [('coinbase_coin', depth)],
                 ACCEPTED if verdict else rejected('bad-txns-premature-spend-of-coinbase@1436'),
                 rule=f'a coinbase coin of height {coin} at depth {depth}, maturity {maturity} (lines 1430 to 1437)'))
    for height in (145000, 1034384):
        add(plan(made(height), [('value_sum', 'over')],
                 rejected('bad-txns-inputvalues-outofrange@1443', 'sum of the inputs outside MoneyRange'),
                 rule='two coins of 0.6 MAX_MONEY: nValueIn leaves MoneyRange (lines 1440 to 1443)'))
    add(plan(made(145000), [('value_sum', 'max')], ACCEPTED, rule='one coin of exactly MAX_MONEY is in MoneyRange'))
    for height in (145000, 3464751):
        add(plan(made(height), [('below_out', 1)], rejected('bad-txns-in-belowout@1448'),
                 rule='outputs one koinu above the inputs (lines 1446 to 1448)'))
        add(plan(made(height), [('below_out', 0)], ACCEPTED, rule='outputs equal to the inputs'))
    # --- Subsidy and coinbase amount (lines 1994 to 2001): on each side of 145,000 and of 600,000.
    for height in (145000, 145001, 599999, 600000, 600001):
        for fee in (True, False):
            add(plan(made(height), [('cb_amount', {'delta': 1, 'fee': fee})], rejected('bad-cb-amount@2001'),
                     rule=f'a claim one koinu above the subsidy {subsidy(height)} and the fees, '
                          f'{"with" if fee else "without"} a fee (src/dogecoin.cpp, lines 142 to 148)'))
            add(plan(made(height), [('cb_amount', {'delta': 0, 'fee': fee})], ACCEPTED,
                     rule='a claim of exactly the subsidy and the fees'))
    for height in (144998, 144999):
        for fee in (True, False):
            add(plan(made(height), [('cb_amount', {'bound': 'high', 'fee': fee})], rejected('bad-cb-amount@2001'),
                     rule='the random subsidy: one koinu above its largest value and the fees (src/dogecoin.cpp, '
                          'lines 16 to 21 and 136 to 141)'))
            add(plan(made(height), [('cb_amount', {'bound': 'low', 'fee': fee})], ACCEPTED,
                     rule='the random subsidy: one coin, below its smallest value of two coins'))
    # --- Signature operations: P2SH inputs (lines 1961 to 1969, GetP2SHSigOpCount of src/script/script.cpp).
    sigops = {'exact': ACCEPTED,
              'over_p2sh': rejected('bad-blk-sigops@1969'),
              'over_next_tx': rejected('bad-blk-sigops@1969'),
              'over_output': rejected('bad-blk-sigops@1969'),
              'over_coinbase': rejected('bad-blk-sigops@1969'),
              'accurate': ACCEPTED,
              'accurate_over': rejected('bad-blk-sigops@1969'),
              'empty_last': script_rejected(True, EVAL_FALSE),
              'malformed': script_rejected(True, BAD_OPCODE),
              'not_push_only': script_rejected(True, SIG_PUSHONLY),
              'plain': ACCEPTED}
    rules = {'exact': '10 P2SH inputs of 2,000 operations each: exactly 20,000',
             'over_p2sh': 'the 20,001st operation is the accurate count 1 of a P2SH input',
             'over_next_tx': 'the count adds over the transactions of the block',
             'over_output': 'one legacy OP_CHECKSIG in an output of the same transaction',
             'over_coinbase': 'one legacy OP_CHECKSIG in the coinbase output',
             'accurate': '18,000, 1,600 and 400 in the accurate count; the inaccurate count would give 20,400',
             'accurate_over': 'the accurate count of OP_16 OP_CHECKMULTISIG adds 16',
             'empty_last': 'a last push OP_1 is the redeem script, which counts 0 and leaves false',
             'malformed': 'a malformed scriptSig counts 0, and the script fails to read',
             'not_push_only': 'a scriptSig that is not push-only counts 0, and P2SH refuses it',
             'plain': 'a scriptSig of a coin that is not P2SH counts nothing'}
    for case in SIGOP_CASES:
        for height in ((145000, 1034384) if case in ('exact', 'over_p2sh') else (145000,)):
            add(plan(made(height), [('sigops_p2sh', case)], sigops[case], rule=rules[case] + ' (lines 1961 to 1969)'))
    # --- Scripts. The flags are P2SH, DERSIG from BIP66Height and CHECKLOCKTIMEVERIFY from BIP65Height
    # (lines 1891 to 1905). A failure that passes without the flags of STANDARD_NOT_MANDATORY_VERIFY_FLAGS
    # is non-mandatory (lines 1495 to 1503, src/policy/policy.h lines 88 to 105); others are mandatory (line 1512).
    for height in (1034382, 1034383, 3464751):
        dersig = height >= BIP34_HEIGHT     # BIP66Height equals BIP34Height on mainnet (src/chainparams.cpp, lines 84 and 87)
        add(plan(made(height), [('signed', 'good')], ACCEPTED, rule='a spend signed by core-signer'))
        add(plan(made(height), [('signed', 'nonstrict')],
                 script_rejected(False, SIG_DER) if dersig else ACCEPTED,
                 rule='an R with one more leading zero: strict DER fails from BIP66Height, and passes without DERSIG'))
        add(plan(made(height), [('signed', 'nonstrict_wrong')],
                 script_rejected(True, SIG_DER if dersig else EVAL_FALSE),
                 rule='a wrong signature that is not strict DER fails both runs; the reason has the first error'))
        for variant, what in (('sig_byte', 'a changed byte of S'), ('hash_type', 'the hash type SIGHASH_NONE'),
                              ('pubkey', 'a changed byte of the public key')):
            add(plan(made(height), [('signed', variant)], script_rejected(True, EVAL_FALSE),
                     rule=f'{what}: OP_CHECKSIG gives false under every flag'))
    for height, lock, verdict in ((3464750, 0, ACCEPTED),
                                  (3464751, 0, script_rejected(False, UNSATISFIED_LOCKTIME)),
                                  (3464752, 0, script_rejected(False, UNSATISFIED_LOCKTIME)),
                                  (3464751, 100, ACCEPTED)):
        add(plan(made(height), [('cltv', lock)], verdict,
                 rule=f'OP_CHECKLOCKTIMEVERIFY of 100 with lock time {lock}: a NOP below BIP65Height (lines 1901 to 1905)'))
    for height in (145000, 1034384):
        add(plan(made(height), [('p2sh_fail', None)], script_rejected(True, EVAL_FALSE),
                 rule='a P2SH redeem script that leaves false: SCRIPT_VERIFY_P2SH is mandatory (line 1512)'))
    return out


# Block mutations of a derived seed (stage 2). Each one changes the transactions of the real block, so
# the Merkle root follows them (section 5.4, rule 1), and the request has `check_pow` false: the
# changed header has no proof of work ("Unmined", section 5.4). The AuxPoW payload stays the seed's.


@operator('real_reorder', 'Coins and inputs')
def op_real_reorder(d: Draft, value):
    """Move the real spend at `value` before the transaction of the block that funds it (lines 1944 to 1946)."""
    if d.sd is None:
        raise Skip('a derived seed only')
    tx = d.txs[value]
    funders = {read_tx(t, 0)[0]['txid']: k for k, t in enumerate(d.txs) if isinstance(t, bytes)}
    spent = [funders[prev[:32]] for prev, _, _ in read_tx(tx, 0)[0]['ins'] if prev[:32] in funders]
    if not spent or min(spent) == 0:
        raise Skip('the spend has no funding transaction in the block')
    first = min(spent)
    d.txs = d.txs[:first] + [tx] + [t for k, t in enumerate(d.txs[first:], first) if k != value]
    d.recompute_root, d.check_pow = True, False


@operator('real_missing', 'Coins and inputs')
def op_real_missing(d: Draft, value):
    """Append a made spend of an outpoint without a coin (lines 1944 to 1946)."""
    if d.sd is None:
        raise Skip('a derived seed only')
    d.txs.append(spend_of([MISSING + le(0, 4)]))
    d.recompute_root, d.check_pow = True, False


@operator('oversize_tx', 'Transaction form')
def op_oversize_tx(d: Draft, value):
    """A transaction of exactly `value` base bytes: one input whose scriptSig is one push."""
    def spec(n):
        return {'ins': [{'prev': (MISSING + le(0, 4)).hex(), 'script': one_push(n).hex(), 'seq': 0xffffffff}],
                'outs': [{'value': 1, 'script': '51'}], 'version': 1, 'lock': 0, 'witness': None}
    d.txs = [padded(spec, value, measure=lambda s: len(tx_bytes(s, 0, wire=False)))]


# ---------------------------------------------------------------------------
# Free plans (section 5.2): one to four mutations from random.Random(seed). Their property is agreement alone.

FREE_HEIGHTS = MADE_HEIGHTS


def free_mutation(rng: random.Random, seed: dict):
    height = seed['height']
    choices = [
        ('version', lambda: rng.choice((1, 2, 3, 4, 0x00620002, 0x00620102, 0x00620104, 0x80000000))),
        ('base_version', lambda: rng.choice((0, 1, 2, 3, 4, 5))),
        ('time', lambda: {'at': rng.choice(('mtp', 'adjusted')), 'delta': rng.choice((-1, 0, 1, 7200, 7201))}),
        ('bits_delta', lambda: rng.choice((-1, 1))),
        ('root', lambda: rng.choice(('00' * 32, 'ff' * 32))),
        ('no_txs', lambda: None),
        ('drop_coinbase', lambda: None),
        ('second_coinbase', lambda: None),
        ('dup_tail', lambda: None),
        ('bad_tx', lambda: rng.choice(('no_inputs', 'no_outputs', 'negative', 'toolarge', 'total_toolarge',
                                       'total_max', 'dup_input', 'null_prevout'))),
        ('cb_script_len', lambda: rng.choice((1, 2, 3, 100, 101))),
        ('out_value', lambda: {'tx': rng.randrange(3), 'value': rng.choice((-1, 0, MAX_MONEY, MAX_MONEY + 1))}),
        ('sigops', lambda: {'count': rng.choice((0, 1, 19999, 20000)),
                            'where': rng.choice(('none', 'output', 'script_sig', 'coinbase_sig'))}),
        ('lock', lambda: {'tx': rng.randrange(3), 'by': rng.choice(('height', 'time')), 'delta': rng.choice((-1, 0, 1)),
                          'seq': rng.choice((0, 0xfffffffe, 0xffffffff))}),
        ('witness', lambda: rng.randrange(3)),
    ]
    if height >= BIP34_HEIGHT:
        choices.append(('cb_height', lambda: rng.choice(('none', 'truncated', 'other', 'padded', 'kept'))))
    if seed['kind'] == 'made':
        # The classes of ConnectBlock, CheckTxInputs and CheckInputs, on made coins.
        claim = ((lambda: {'bound': rng.choice(('high', 'low')), 'fee': rng.random() < 0.5}) if height < 145000 else
                 (lambda: {'delta': rng.choice((-1, 0, 1)), 'fee': rng.random() < 0.5}))
        choices += [
            ('missing', lambda: None),
            ('double_spend', lambda: None),
            ('fund_order', lambda: rng.choice(('reversed', 'ordered'))),
            ('coinbase_coin', lambda: rng.choice((1, 29, 30, 239, 240, 1000))),
            ('value_sum', lambda: rng.choice(('over', 'max'))),
            ('below_out', lambda: rng.choice((-1, 0, 1))),
            ('bip30', lambda: rng.randrange(4)),
            ('cb_amount', claim),
            ('sigops_p2sh', lambda: rng.choice(SIGOP_CASES)),
            ('signed', lambda: rng.choice(SIGNED_VARIANTS)),
            ('cltv', lambda: rng.choice((0, 99, 100, 101))),
            ('p2sh_fail', lambda: None),
        ]
    name, value = rng.choice(choices)
    return {'op': name, 'value': value()}


def free_plans(seed: int, count: int, start: int = 0):
    rng = random.Random(seed)
    for _ in range(count):
        if rng.random() < 0.2:
            seed_spec = {'kind': 'genesis', 'height': rng.randrange(12, 240)}
        else:
            seed_spec = made(rng.choice(FREE_HEIGHTS))
        mutations = [free_mutation(rng, seed_spec) for _ in range(rng.randint(1, 4))]
        yield {'mode': 'free', 'class': sorted({OPS[m['op']][0] for m in mutations}), 'op': 'block.validate',
               'seed': seed_spec, 'txs': rng.choice(('coinbase', 'spends')), 'mutations': mutations,
               'expected': None, 'rule': None}


# ---------------------------------------------------------------------------
# Checks that a plan holds what its rule says, made without either program


def check_plan(p: dict, requests: list[dict]):
    """Confirm the facts of a directed rule that the bytes alone decide."""
    if p['op'] == 'block.header_sequence':
        import campaign_headers
        try:
            return campaign_headers.check_plan(p, requests)
        except campaign_headers.Skip as error:
            raise Skip(str(error)) from None
    if any(m['op'] == 'nonce_delta' for m in p['mutations']):
        r = requests[0]
        header = bytes.fromhex(r['blocks_hex'][-1] if 'blocks_hex' in r else r.get('block_hex', r.get('bytes_hex')))[:80]
        if not core_pow_fails(header):
            raise Skip('the changed header meets its target')


# ---------------------------------------------------------------------------
# Domain checks of the exclusions (section 6.3). Each one reads the request and the plan, never a response.


def refusal_rule(req: dict) -> str | None:
    """The stated rule of the argument domain that the request breaks, or None."""
    if req['op'] != 'block.validate':
        return None
    for entry in req.get('coins', []):
        for output in entry['outputs']:
            if int(output['value']) > MAX_MONEY:
                return 'coin_value_out_of_range'
    return None


def txid_of_wire(raw: bytes) -> bytes:
    from oracle_block_validate import parse_transaction
    base_bytes, _, _, _ = parse_transaction(raw, 0)
    return sha256d(base_bytes)


def block_txs(raw: bytes) -> list[tuple[bytes, list[bytes], list[int]]]:
    """For each transaction: its ID, its outpoints and its output amounts."""
    from oracle_block_validate import parse_transaction
    _, txs = split_block(raw)
    out = []
    for tx in txs:
        base_bytes, inputs, outputs, _ = parse_transaction(tx, 0)
        out.append((sha256d(base_bytes), inputs, [value for value, _ in outputs]))
    return out


def supplied(req: dict) -> dict[bytes, int]:
    coins = {}
    for entry in req.get('coins', []):
        for output in entry['outputs']:
            coins[bytes.fromhex(entry['txid_hex']) + le(output['n'], 4)] = int(output['value'])
    return coins


def new_coins_exist(req: dict, index: int) -> bool:
    """A transaction of the block at `index`, other than its coinbase, has an ID of a supplied coin."""
    ids = {point[:32] for point in supplied(req)}
    txs = block_txs(bytes.fromhex(req['blocks_hex'][index]))
    return any(txid in ids for txid, _, _ in txs[1:])


# The execution path of ConnectBlock, for the domain check of `out-of-domain`. The walk follows Core's
# text on the request alone, and says True only when Core's execution reaches a sum outside the int64_t
# range. It says False when Core stops before any such sum, and None when it cannot establish the path.

INT64_MIN = -2**63
OP_PUSHDATA1, OP_PUSHDATA2, OP_PUSHDATA4 = 0x4c, 0x4d, 0x4e
OP_CHECKSIGVERIFY, OP_CHECKMULTISIGVERIFY = 0xad, 0xaf
MAX_BLOCK_SIGOPS_COST = 80000   # src/consensus/consensus.h
WITNESS_SCALE_FACTOR = 4


def script_ops(script: bytes) -> tuple[list[tuple[int, bytes]], bool]:
    """The operations of a script by GetScriptOp (src/script/script.h), and False if one does not read."""
    ops, pc = [], 0
    while pc < len(script):
        op = script[pc]
        pc += 1
        data = b''
        if op <= OP_PUSHDATA4:
            if op < OP_PUSHDATA1:
                n = op
            else:
                width = {OP_PUSHDATA1: 1, OP_PUSHDATA2: 2, OP_PUSHDATA4: 4}[op]
                if pc + width > len(script):
                    return ops, False
                n = int.from_bytes(script[pc:pc + width], 'little')
                pc += width
            if pc + n > len(script):
                return ops, False
            data = script[pc:pc + n]
            pc += n
        ops.append((op, data))
    return ops, True


def sigop_count(script: bytes, accurate: bool) -> int:
    """CScript::GetSigOpCount(bool) (src/script/script.cpp, lines 156 to 178)."""
    n, last = 0, 0xff
    for op, _ in script_ops(script)[0]:
        if op in (OP_CHECKSIG, OP_CHECKSIGVERIFY):
            n += 1
        elif op in (OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY):
            n += last - OP_1 + 1 if accurate and OP_1 <= last <= OP_16 else 20
        last = op
    return n


def is_p2sh(script: bytes) -> bool:
    """CScript::IsPayToScriptHash (src/script/script.cpp, lines 204 to 211)."""
    return len(script) == 23 and script[0] == 0xa9 and script[1] == 0x14 and script[22] == 0x87


def p2sh_sigops(script_sig: bytes) -> int:
    """CScript::GetSigOpCount(scriptSig) of a P2SH coin (lines 180 to 202): the accurate count of the last push."""
    ops, ok = script_ops(script_sig)
    if not ok or any(op > OP_16 for op, _ in ops):
        return 0
    return sigop_count(ops[-1][1] if ops else b'', True)


def read_tx(data: bytes, pos: int) -> tuple[dict, int]:
    """A transaction in the base form: its ID, its inputs, its outputs and its lock time."""
    from oracle_block_validate import read_size
    start = pos
    pos += 4
    n, pos = read_size(data, pos)
    ins = []
    for _ in range(n):
        prev = data[pos:pos + 36]
        pos += 36
        size, pos = read_size(data, pos)
        script = data[pos:pos + size]
        pos += size
        ins.append((prev, script, int.from_bytes(data[pos:pos + 4], 'little')))
        pos += 4
    n, pos = read_size(data, pos)
    outs = []
    for _ in range(n):
        value = int.from_bytes(data[pos:pos + 8], 'little', signed=True)
        size, pos = read_size(data, pos + 8)
        outs.append((value, data[pos:pos + size]))
        pos += size
    lock = int.from_bytes(data[pos:pos + 4], 'little')
    pos += 4
    if pos > len(data):
        raise ValueError('truncated transaction')
    return {'txid': sha256d(data[start:pos]), 'ins': ins, 'outs': outs, 'lock': lock, 'raw': data[start:pos]}, pos


def legacy_sigops(tx: dict) -> int:
    """GetLegacySigOpCount (src/validation.cpp, lines 475 to 487)."""
    return (sum(sigop_count(script, False) for _, script, _ in tx['ins'])
            + sum(sigop_count(script, False) for _, script in tx['outs']))


def checks_before_connect(header: bytes, raws: list[bytes], txs: list[dict], height: int) -> bool:
    """The checks of CheckBlock and ContextualCheckBlock that read the transactions, in Python.

    `header` is the full header, with the AuxPoW payload of an AuxPoW block. The size is the size of
    line 2972: the serialization of the header with its AuxPoW payload, the count of the transactions,
    and each transaction in its base form (src/primitives/block.h, lines 37 to 48 and 88 to 91). The
    header fields are not checked here: the caller requires a plan with no mutation of them."""
    from oracle_block_check import is_mutated
    size = len(header) + len(compact_size(len(raws))) + sum(len(r) for r in raws)
    if not txs or len(raws) > 1000000 or size > 1000000:
        return False                                                          # lines 2971 to 2973
    if header[36:68] != root_of(raws) or is_mutated(raws):
        return False                                                          # lines 2952 to 2962
    for k, tx in enumerate(txs):
        coinbase = len(tx['ins']) == 1 and tx['ins'][0][0] == NULL_PREVOUT
        if coinbase != (k == 0):
            return False                                                      # lines 2976 to 2980
        values = [v for v, _ in tx['outs']]
        points = [prev for prev, _, _ in tx['ins']]
        if (not tx['ins'] or not tx['outs'] or any(not 0 <= v <= MAX_MONEY for v in values)
                or sum(values) > MAX_MONEY or len(set(points)) != len(points)):
            return False                                                      # lines 530 to 557
        if coinbase and not 2 <= len(tx['ins'][0][1]) <= 100:
            return False                                                      # lines 561 to 564
        if not coinbase and NULL_PREVOUT in points:
            return False                                                      # lines 567 to 570
        final = (tx['lock'] == 0 or tx['lock'] < (height if tx['lock'] < 500000000 else
                                                   int.from_bytes(header[68:72], 'little'))
                 or all(seq == 0xffffffff for _, _, seq in tx['ins']))
        if not final:
            return False                                                      # lines 3137 to 3141
    if sum(legacy_sigops(tx) for tx in txs) * WITNESS_SCALE_FACTOR > MAX_BLOCK_SIGOPS_COST:
        return False                                                          # lines 2989 to 2994
    if height >= BIP34_HEIGHT and not txs[0]['ins'][0][1].startswith(push(script_num(height))):
        return False                                                          # lines 3146 to 3151
    return True


def reaches_overflow(req: dict, index: int, plan: dict | None = None, prefix_accepted: bool = False) -> bool | None:
    """Whether Core's ConnectBlock reaches a sum outside the int64_t range on the block at `index`.

    The walk applies the changes of the blocks before `index` only when `prefix_accepted` says that
    both programs accepted each of them. A rejected block changes nothing and keeps the tip, so a
    walk that cannot establish the state before `index` gives None. On the candidate it follows ConnectBlock (src/validation.cpp, lines 1881 to 2001):
    BIP30, HaveInputs, the signature operations, the sum of GetValueIn (src/coins.cpp), the fees of
    line 1974, CheckTxInputs, and the reward `nFees` plus the subsidy of line 1996. The scripts of an
    input are established only for a coin `OP_1` with an empty scriptSig, which passes under every flag.
    The result is None when a step depends on what the walk does not model.

    The coin set follows ConnectBlock and UpdateCoins exactly. The genesis block connects nothing
    (line 1821), so its coinbase output never enters the set, and ConnectBlock accepts the block
    itself without a sum. Each other transaction spends its inputs and adds its outputs, except the
    unspendable ones that FromTx clears (lines 1366 to 1390, src/coins.h, lines 90 to 96 and 121 to 128).
    The supplied coins are those of `coins`. A request with a file of coins or with the CSV state
    forced gives None."""
    plan = plan or {}
    if req.get('op') != 'block.validate' or req.get('mode') != 'base' or 'blocks_hex' not in req:
        return None
    if 'coins_file' in req or req.get('force_csv_active'):
        return None
    if index and not prefix_accepted:
        return None
    if any(OPS.get(m.get('op'), ('',))[0] == 'Header fields' for m in plan.get('mutations', [])):
        return None     # the walk does not model ContextualCheckBlockHeader
    if req.get('bip34_ancestor_hex') == BIP34_HASH.hex():
        return None     # Core skips BIP30 (lines 1877 to 1879), and a repeated ID is outside the model
    chain = req.get('chain') or []
    first = chain[0]['height'] + 1 if chain else 0
    coins = {}
    for entry in req.get('coins', []):
        for output in entry['outputs']:
            coins[bytes.fromhex(entry['txid_hex']) + le(output['n'], 4)] = (
                int(output['value']), bytes.fromhex(output['script_hex']), entry['height'], entry['coinbase'])

    def update(tx: dict, height: int, coinbase: bool):
        """UpdateCoins: spend the inputs, and add the outputs that are not unspendable (src/coins.cpp)."""
        if not coinbase:
            for prev, _, _ in tx['ins']:
                del coins[prev]
        for n, (value, script) in enumerate(tx['outs']):
            if not (script[:1] == b'\x6a' or len(script) > 10000):
                coins[tx['txid'] + le(n, 4)] = (value, script, height, coinbase)

    try:
        for k, raw in enumerate(bytes.fromhex(b) for b in req['blocks_hex'][:index]):
            if sha256d(raw[:80]) == GENESIS_HASH:
                continue                                                      # line 1821
            for j, t in enumerate(split_block(raw)[1]):
                update(read_tx(t, 0)[0], first + k, j == 0)
        header, raws = split_block(bytes.fromhex(req['blocks_hex'][index]))
        txs = []
        for t in raws:
            tx, end = read_tx(t, 0)
            if end != len(t):
                return None
            txs.append(tx)
    except (IndexError, KeyError, ValueError, AssertionError):
        return None
    height = first + index
    if sha256d(header[:80]) == GENESIS_HASH:
        return False                                                          # line 1821
    if not checks_before_connect(header, raws, txs, height):
        return None
    ids = {tx['txid'] for tx in txs}
    if any(point[:32] in ids for point in coins):
        return False                                                          # BIP30, lines 1881 to 1887
    fees = sigops = 0
    for k, tx in enumerate(txs):
        if k and any(prev not in coins for prev, _, _ in tx['ins']):
            return False                                                      # lines 1944 to 1946
        # The sequence locks of line 1956 need CSV, which is never active on the mainnet chains of the seeds.
        cost = legacy_sigops(tx)
        if k:
            cost += sum(p2sh_sigops(script) for prev, script, _ in tx['ins'] if is_p2sh(coins[prev][1]))
        sigops += cost * WITNESS_SCALE_FACTOR
        if sigops > MAX_BLOCK_SIGOPS_COST:
            return False                                                      # lines 1966 to 1969
        if k:
            value_in = 0
            for prev, _, _ in tx['ins']:
                value_in += coins[prev][0]
                if value_in > INT64_MAX:
                    return True                                               # GetValueIn, at line 1974
            fees += value_in - sum(v for v, _ in tx['outs'])
            if not INT64_MIN <= fees <= INT64_MAX:
                return True                                                   # line 1974
            total = 0
            for prev, _, _ in tx['ins']:
                value, _, coin_height, coinbase = coins[prev]
                if coinbase and height - coin_height < (30 if coin_height < 145000 else 240):
                    return False                                              # lines 1430 to 1437
                total += value
                if not (0 <= value <= MAX_MONEY and 0 <= total <= MAX_MONEY):
                    return False                                              # lines 1440 to 1443
            if total < sum(v for v, _ in tx['outs']):
                return False                                                  # lines 1446 to 1448
            if any(coins[prev][1] != TRUE or script != b'' for prev, script, _ in tx['ins']):
                return None     # the walk does not evaluate other scripts
        update(tx, height, k == 0)
    # Line 1996: nFees plus GetDogecoinBlockSubsidy. Below 145,000 the subsidy is from 2 to
    # 1,000,000 >> halvings coins (src/dogecoin.cpp, lines 16 to 21 and 136 to 141).
    if height >= 145000:
        low = high = 10000 * COIN if height >= 600000 else (500000 * COIN) >> (height // 100000)
    else:
        low, high = 2 * COIN, (1000000 >> (height // 100000)) * COIN
    if fees + low > INT64_MAX:
        return True
    if fees + high > INT64_MAX:
        return None
    return False


# ---------------------------------------------------------------------------
# Classification (section 6.3)


def records(op: str, response: dict) -> list[dict]:
    """The verdict objects of a response: the block records of block.validate, or the one `ok` object."""
    ok = response.get('ok')
    if not isinstance(ok, dict):
        return []
    return ok.get('blocks', []) if op == 'block.validate' else [ok]


def meets(op: str, record: dict | None, expected) -> bool:
    """Property R2: the record has the expected verdict, reason, score and code."""
    if record is None:
        return False
    if expected is None:
        return record.get('valid') is True
    if record.get('valid') is not False or record.get('reject_reason') != expected['reason']:
        return False
    if op == 'block.contextual_check':
        return True     # the operation reports no score and no code (section 3.1)
    if op == 'block.header_sequence' and record.get('failed_at') != expected['position']:
        return False    # the rejection must be at the header that the plan names
    return record.get('dos') == expected['dos'] and record.get('reject_code') == expected['code']


def unsupported_fault(req: dict, ours: dict, core: dict, target: int) -> str | None:
    """A fault in the form of the two responses of an `unsupported` case, or None (section 6.3).

    The oracle's response is exactly the documented error `outside_model` at the candidate, with the
    detail `newCoinsExist`. Core's response is a well-formed result with a record for each block, as
    the comparison requires of any result of the harness (`scripts/oracle_block_validate.py`, `malformed`)."""
    from oracle_block_validate import malformed
    error = ours.get('error')
    if set(ours) != {'id', 'error'} or ours['id'] != req.get('id'):
        return 'the oracle response is not exactly an id and an error'
    if (not isinstance(error, dict) or set(error) != {'kind', 'reason', 'index', 'detail'}
            or error['kind'] != 'block_validate' or error['reason'] != 'outside_model'
            or type(error['index']) is not int or error['index'] != target
            or not isinstance(error['detail'], str) or 'newCoinsExist' not in error['detail']):
        return f'the oracle error is not the documented outside_model newCoinsExist at the candidate: {json.dumps(error)[:300]}'
    if set(core) != {'id', 'ok'} or core['id'] != req.get('id'):
        return 'Core response is not exactly an id and a result'
    fault = malformed(req, core['ok'], oracle=False)
    if fault is not None:
        return f'Core result {fault}'
    if len(core['ok']['blocks']) != len(req['blocks_hex']):
        return 'Core result does not have one record for each block'
    return None


def classify(case: dict, ours: list[dict], core: list[dict]):
    """The outcome of one case: None for a pass, or (class, side, message, code, property).

    A disagreement comes before an exclusion: a case is an exclusion only when its domain check passes."""
    p = case['plan']
    op = p['op']
    req = case['requests'][-1]
    a, b = ours[-1], core[-1]
    target = len(req['blocks_hex']) - 1 - (1 if p.get('then_real') else 0) if op == 'block.validate' else 0
    failure = None
    for r, x, y in zip(case['requests'], ours, core):
        failure = failure or compare_core(r, x, y)
    oracle_error = a.get('error') if isinstance(a.get('error'), dict) else None
    core_error = b.get('error') if isinstance(b.get('error'), dict) else None
    # Step 3: the exclusions with their domain checks.
    if oracle_error and oracle_error.get('reason') == 'outside_model' and 'ok' in b:
        fault = unsupported_fault(req, a, b, target)
        if fault is None and new_coins_exist(req, target):
            return 'unsupported', 'lean', 'outside_model: a repeated transaction ID outside a coinbase', None, 'R1'
        return ('verdict', 'core' if fault and fault.startswith('Core') else 'lean',
                fault or f'oracle error without a confirmed domain: {json.dumps(oracle_error)[:300]}', 'R1', 'R1')
    if oracle_error and core_error:
        rule = refusal_rule(req)
        if failure is None and rule is not None and oracle_error.get('reason') == rule:
            return 'refusal', 'both', f'both refuse the request: {rule}', None, 'R1'
        return 'verdict', 'both' if failure is None else 'undetermined', 'errors without a confirmed domain rule', 'R1', 'R1'
    if oracle_error or core_error:
        side = 'lean' if oracle_error else 'core'
        return 'verdict', side, (failure or ('', 'one program returned an error'))[1], 'R1', 'R1'
    end = a.get('ok', {}).get('out_of_domain_at') if op == 'block.validate' else None
    if end is not None:
        # The walk applies the blocks before the end only when both programs accepted each of them.
        prefix = all(len(records(op, x)) == end and all(r.get('valid') is True for r in records(op, x))
                     for x in (a, b))
        if failure is None and end == target and reaches_overflow(req, end, p, prefix) is True:
            return 'out-of-domain', 'lean', f'out_of_domain_at {end}', None, 'R1'
        return 'verdict', 'lean', f'out_of_domain_at {end} without a sum outside int64', 'R1', 'R1'
    if failure is not None:
        # Section 6.3: a difference of verdict, reason, score or code is `verdict`, whatever field the
        # comparison names first. Another difference of digests or counts is `digest`.
        fields = ('valid', 'reject_reason', 'dos', 'reject_code')
        ra, rb = records(op, a), records(op, b)
        verdicts = len(ra) != len(rb) or any(x.get(f) != y.get(f) for x, y in zip(ra, rb) for f in fields)
        kind = 'verdict' if verdicts or not any(word in failure[1] for word in ('digest', 'set_coins', 'set_value',
                                                                                  'spent', 'created')) else 'digest'
        return kind, side_of(p, op, a, b, target), failure[1], failure[0], 'R1'
    if op == 'block.header_sequence':
        import campaign_headers
        fault = campaign_headers.text_fault(a, b)
        if fault is not None:
            return 'verdict', fault[0], f'R1 against the table of section 3.2: {fault[1]}', 'TEXT', 'R1'
    if p['mode'] == 'directed':
        ra, rb = records(op, a), records(op, b)
        ok_ours = meets(op, ra[target] if len(ra) > target else None, p['expected'])
        ok_core = meets(op, rb[target] if len(rb) > target else None, p['expected'])
        if not (ok_ours and ok_core):
            return 'verdict', side_of(p, op, a, b, target), 'R2: the response differs from the rule of the directed class', 'R2', 'R2'
        if op == 'block.validate':
            # The records before the candidate are the accepted blocks of its seed.
            if not all(r.get('valid') for r in records(op, b)[:target]):
                return 'verdict', 'both', 'R2: a block of the seed was rejected', 'R2', 'R2'
    return None


def side_of(p: dict, op: str, a: dict, b: dict, target: int) -> str:
    """The failing side, by the table of design record 0009, section 7.2: the side that differs from the
    independent expectation, or `undetermined` when the case has none."""
    if p['mode'] != 'directed':
        if op == 'block.header_sequence':
            # A free header case has an independent expectation in the table of section 3.2: the score
            # and the code of the site that each side's own result names.
            import campaign_headers
            fault = campaign_headers.text_fault(a, b)
            return fault[0] if fault else 'undetermined'
        return 'undetermined'
    ra, rb = records(op, a), records(op, b)
    ok_a = meets(op, ra[target] if len(ra) > target else None, p['expected'])
    ok_b = meets(op, rb[target] if len(rb) > target else None, p['expected'])
    return {(True, False): 'core', (False, True): 'lean', (False, False): 'both'}.get((ok_a, ok_b), 'undetermined')


# ---------------------------------------------------------------------------
# The twin requests of properties R3 and R4 (section 6.2, stage 2)


def named_coins(req: dict) -> list[dict]:
    """The entries of the `coins` of a request whose transaction ID a block of the request names."""
    from fetch_blocks import FetchError
    from oracle_block_validate import parse_transaction
    ids = set()
    try:
        for raw in req['blocks_hex']:
            for tx in split_block(bytes.fromhex(raw))[1]:
                base_bytes, inputs, _, _ = parse_transaction(tx, 0)
                ids.add(sha256d(base_bytes))
                ids.update(point[:32] for point in inputs)
    except (FetchError, ValueError, IndexError, AssertionError):
        # A block that does not read names no set of IDs, so the twin keeps every coin. `split_block`
        # asserts that its reading gives the block's bytes again. A transaction without inputs whose
        # next byte is 1 reads as the marker and flag of a witness transaction, and fails that test.
        return list(req['coins'])
    return [e for e in req['coins'] if bytes.fromhex(e['txid_hex']) in ids]


def twins_of(case: dict, workdir: pathlib.Path) -> list[tuple[str, dict]]:
    """The twin requests of a case. `r4`: the same blocks on the whole carried set of a derived seed
    (`coins_file`), or on the restricted coins of a made case. `r3`: for a rejected candidate before the
    real block, the real block alone on the same coins. Each twin has the id of its request and a suffix."""
    p, req = case['plan'], case['requests'][-1]
    if p['op'] != 'block.validate':
        return []
    out = []
    if p['seed'] and p['seed'].get('kind') == 'derived':
        d = apply(p)
        st = d.ctx.state
        # A record has the height of its candidate. A derived request has one candidate, or a candidate
        # that R2 expects rejected and then the real block of the same height (docs/oracle.md).
        data = b''.join(d.sd.height.to_bytes(4, 'little') + len(raw).to_bytes(4, 'little') + raw
                        for raw in map(bytes.fromhex, req['blocks_hex']))
        workdir.mkdir(parents=True, exist_ok=True)
        blocks = workdir / f'blocks-{hashlib.sha256(data).hexdigest()}.bin'
        blocks.write_bytes(data)
        if d.sd.edits:
            whole = st.whole(d.sd.edits)
            coins = workdir / f'coins-{hashlib.sha256(whole).hexdigest()}.bin'
            if not coins.exists():
                coins.write_bytes(whole)
        else:
            coins = st.path
        twin = {k: v for k, v in req.items() if k not in ('coins', 'blocks_hex', 'id')}
        twin.update(blocks_file=str(blocks.resolve()), coins_file=str(pathlib.Path(coins).resolve()))
        out.append(('r4', dict(twin, id=req['id'] + '-r4')))
    else:
        out.append(('r4', dict(req, coins=named_coins(req), id=req['id'] + '-r4')))
    if p.get('then_real'):
        out.append(('r3', dict(req, blocks_hex=req['blocks_hex'][-1:], id=req['id'] + '-r3')))
    return out


def twin_fault(case: dict, ours: dict, core: dict, twins: list, lean_twins: list, core_twins: list):
    """The first failure of R1 on a twin, of R4, or of R3, as the tuple of `classify`, or None."""
    import campaign_states as cs
    p = case['plan']
    req = case['requests'][-1]
    # R4 and R3 compare each program with itself, so they name the failing side. R1 on a twin follows.
    for (kind, twin), a, b in zip(twins, lean_twins, core_twins):
        if kind == 'r4':
            sides = [side for side, x, y in (('lean', ours, a), ('core', core, b)) if cs.project(x) != cs.project(y)]
            if sides:
                pa, pb = (cs.project(ours), cs.project(a)) if 'lean' in sides else (cs.project(core), cs.project(b))
                return (cs.r4_kind(pa, pb), sides[0] if len(sides) == 1 else 'both',
                        'R4: the restricted coins and the whole set give other projected records', 'R4', 'R4')
        if kind == 'r3':
            # No change after a rejection: the real block after the candidate gives the coins of the real
            # block alone on the same coins.
            sides = [side for side, x, y in (('lean', ours, a), ('core', core, b))
                     if (x.get('ok') or {}).get('set_digest_hex') != (y.get('ok') or {}).get('set_digest_hex')
                     or (x.get('ok') or {}).get('set_coins') != (y.get('ok') or {}).get('set_coins')]
            if sides:
                return ('digest', sides[0] if len(sides) == 1 else 'both',
                        'R3: the coins after the rejected candidate and the real block differ from the real block alone',
                        'R3', 'R3')
    for (kind, twin), a, b in zip(twins, lean_twins, core_twins):
        failure = compare_core(twin, a, b)
        if failure is not None:
            fields = ('valid', 'reject_reason', 'dos', 'reject_code')
            ra, rb = records('block.validate', a), records('block.validate', b)
            verdicts = ('error' in a) != ('error' in b) or len(ra) != len(rb) or any(
                x.get(f) != y.get(f) for x, y in zip(ra, rb) for f in fields)
            return ('verdict' if verdicts else 'digest', 'undetermined', f'R1 on the {kind} twin: {failure[1]}',
                    failure[0], 'R1')
    if p.get('committed') or p.get('then_real'):
        expected = apply(p).ctx.state.meta['expected']
        faults = [(side, cs.committed_fault((records('block.validate', x) or [None])[-1], expected))
                  for side, x in (('lean', ours), ('core', core))]
        faults = [(s, f) for s, f in faults if f]
        if faults:
            side = faults[0][0] if len(faults) == 1 else 'both'
            kind = 'verdict' if any(f == 'verdict' for _, f in faults) else 'digest'
            return kind, side, 'R3: the real block differs from its line of expected.jsonl', 'R3', 'R3'
    return None


def judge(case: dict, result, ours: list, theirs: list, own: list, a: list, b: list):
    """The outcome of a case with its twins: a failure of R1, R3 or R4 on the twins replaces a pass or an
    exclusion (a disagreement comes before an exclusion, section 6.3). It also gives the failing side of
    a digest difference that the request alone cannot attribute, when R3 or R4 separates the sides."""
    if result is not None and result[0] not in EXCLUSIONS and not (result[0] == 'digest' and result[1] == 'undetermined'):
        return result
    fault = twin_fault(case, ours[-1], theirs[-1], own, a, b)
    if fault is None:
        return result
    if result is not None and result[0] == 'digest' and fault[1] == 'undetermined':
        return result
    return fault


# ---------------------------------------------------------------------------
# The third program (docs/core-harness.md, "The third program")
#
# The third program gets the requests and the twins of each completed batch, as the harness gets
# them (`harness_request`). Each response is compared with both references. R2, the table of
# section 3.2 for header cases, R3 and R4 then apply to the third program's own responses. The run's
# exit conditions, sites and inventory stay those of the two references: third participation is not
# a run of this gate with the third program in the place of the oracle.

# The property groups of the third program, in the summary.
THIRD_PROPERTIES = {'R2': 'R2 of the directed case', 'TEXT': 'score and code of the site of section 3.2',
                    'R3': 'R3 against the expected results', 'R3_TWIN': 'R3 after a rejected candidate',
                    'R4': 'R4 on the restricted coins and the whole set'}


def third_paths(third, op: str, values: list) -> None:
    """Count the constructor paths of the diagnostics that the third program supplied, apart from the
    references' inventory. A diagnostic that names no path counts as one without a path."""
    report = third.workload.setdefault('diagnostic_paths', {'inventory': {}, 'outside_inventory': {},
                                                            'without_path': 0, 'inventory_reached': 0,
                                                            'inventory_size': sum(map(len, INVENTORY.values()))})
    for value in values:
        if value is None:
            continue
        path = path_of(value)
        if path is None:
            report['without_path'] += 1
            continue
        key = 'inventory' if path in INVENTORY.get(op, ()) else 'outside_inventory'
        name = f'{op} {path}'
        report[key][name] = report[key].get(name, 0) + 1
    report['inventory_reached'] = len(report['inventory'])


def third_requests(third, requests: list[dict], sent: list[dict], ours: list[dict], core: list[dict], phase: str,
                   context: str, timeout: float) -> dict:
    """Compare the third program with both references on requests that both references answered.

    A request that both references refuse by a rule of the argument domain counts as
    `reference_excluded`. Returns the judgements of `Third.compare_requests` by request index."""
    refused = {r['id'] for r, x, y in zip(requests, ours, core)
               if refusal_rule(r) is not None and 'error' in x and 'error' in y}
    for r, x, y in zip(requests, ours, core):
        third.coverage.baseline(r['op'], phase, compare_core(r, x, y) is None)
    judged = third.compare_requests(requests, ours, core, phase, context, timeout,
                                    excluded=lambda r: r['id'] in refused, sent=sent)
    import third_program
    for i, (judgement, response) in judged.items():
        req = requests[i]
        third_paths(third, req['op'], judgement.notes.get('diagnostic_values', []))
        if req['op'] == 'block.validate' and 'blocks_hex' in req:
            third.coverage.add_work(req['op'], phase, 'blocks_requested', len(req['blocks_hex']))
            third.coverage.add_work(req['op'], phase, 'blocks_sent', len(sent[i]['blocks_hex']))
            third.coverage.add_work(req['op'], phase, 'blocks_excluded', len(req['blocks_hex']) - len(sent[i]['blocks_hex']))
        if req['op'] == 'block.validate' and judgement.outcome == 'compared' and judgement.failure is None:
            ok = third_program.project(req, response)[0].get('ok')
            if isinstance(ok, dict):
                third.coverage.add_work(req['op'], phase, 'block_records_compared', len(ok.get('blocks', [])))
    return judged


def third_projected(case: dict, entries: list) -> dict | None:
    """The third program's projected response to the last request of a case, or None when a request of
    the case has no compared result."""
    import third_program
    if any(entry is None or entry[0].outcome != 'compared' for entry in entries):
        return None
    return third_program.project(case['requests'][-1], entries[-1][1])[0]


def third_property(third, key: str, context: str, check) -> None:
    """Run one property check of the third program, `check`, which returns a fault or None, and record
    the group: passed without a fault, else failed. A response of the wrong shape, such as `blocks:
    null`, fails the group, and the run goes on. The fault text can hold values of a response, so it
    goes to the private failure list and not to the reason of the group, which the coverage table prints."""
    try:
        fault = check()
    except (KeyError, TypeError, ValueError, AttributeError, IndexError) as error:
        third.fail('MALFORMED', context, f'{third.name}: {THIRD_PROPERTIES[key]} cannot read a response: {error!r}')
        third.coverage.property(THIRD_PROPERTIES[key], 'failed', 'malformed third response')
        return
    if fault is None:
        third.coverage.property(THIRD_PROPERTIES[key], 'passed')
        return
    third.fail(key, context, f'{third.name}: {fault}')
    third.coverage.property(THIRD_PROPERTIES[key], 'failed', 'the third response breaks the property')


def third_case(third, case: dict, result, entries: list) -> None:
    """R2, the table of section 3.2 and R3 against the expected results on one case's third response.

    `result` is the outcome of the references. A property is unavailable when the operation is not
    declared, the third program has no compared result, or the references excluded the case."""
    p = case['plan']
    op = p['op']
    keys = ((['R2'] if p['mode'] == 'directed' else []) + (['TEXT'] if op == 'block.header_sequence' else [])
            + (['R3'] if op == 'block.validate' and (p.get('committed') or p.get('then_real')) else []))
    if not keys:
        return
    reason = None
    if not third.supports(op):
        reason = f'{op} not declared'
    elif result is not None and result[0] in EXCLUSIONS:
        reason = f'the references excluded the case: {result[0]}'
    last = None if reason else third_projected(case, entries)
    if reason is None and last is None:
        reason = 'a request of the case has no compared third result'
    if reason:
        for key in keys:
            third.coverage.property(THIRD_PROPERTIES[key], 'unavailable', reason)
        return
    context = f"rejection case {case['case_index']}"
    req = case['requests'][-1]

    def found():
        values = records(op, last)
        if not isinstance(values, list) or not all(isinstance(r, dict) for r in values):
            raise TypeError('the records are not a list of objects')
        return values

    def r2():
        values = found()
        target = len(req['blocks_hex']) - 1 - (1 if p.get('then_real') else 0) if op == 'block.validate' else 0
        if not meets(op, values[target] if len(values) > target else None, p['expected']):
            return 'R2: the response differs from the rule of the directed class'
        if op == 'block.validate' and not all(r.get('valid') for r in values[:target]):
            return 'R2: a block of the seed was rejected'
        return None

    def text():
        import campaign_headers
        # The third program's result is in the Core projection, so its site comes from its marks,
        # score and code, as Core's does.
        fault = campaign_headers.text_fault({}, last)
        return fault and fault[1].replace('core:', 'the result:', 1)

    def r3():
        import campaign_states as cs
        kind = cs.committed_fault((found() or [None])[-1], apply(p).ctx.state.meta['expected'])
        return kind and f'R3: the real block differs from its line of expected.jsonl ({kind})'

    for key, check in (('R2', r2), ('TEXT', text), ('R3', r3)):
        if key in keys:
            third_property(third, key, context, check)


def third_twins(third, batch: list[dict], twins: dict, lean: dict, core: dict, errors: dict, judged: dict,
                offsets: dict, timeout: float) -> None:
    """The third program on the twins of R3 and R4 of a batch, and R3 and R4 on its own responses.

    A twin with `coins_file` runs alone, with its own time limit, as it does for the references."""
    import campaign_states as cs
    import third_program
    from oracle_block_validate import harness_request
    flat = [(case, kind, r) for case in batch for kind, r in twins.get(case['case_index'], [])]
    usable = [(case, kind, r) for case, kind, r in flat
              if case['case_index'] not in errors and r['id'] in lean and r['id'] in core]
    for case, kind, r in flat:
        if (case, kind, r) not in usable:
            third.coverage.count(r['op'], 'twin', 'reference_excluded' if third.supports(r['op']) else 'unsupported_operation')
    answers = {}
    light = [x for x in usable if 'coins_file' not in x[2]]
    groups = ([light] if light else []) + [[x] for x in usable if 'coins_file' in x[2]]
    for group in groups:
        requests = [r for _, _, r in group]
        ours, theirs = [lean[r['id']] for r in requests], [core[r['id']] for r in requests]
        sent = [harness_request(r, x) for r, x in zip(requests, ours)]
        judged_twins = third_requests(third, requests, sent, ours, theirs, 'twin', 'rejection twins', timeout)
        answers.update((requests[i]['id'], entry) for i, entry in judged_twins.items())
    for case in batch:
        own = twins.get(case['case_index'], [])
        if not own:
            continue
        index, size = offsets[case['case_index']]
        main = third_projected(case, [judged.get(index + j) for j in range(size)])
        for kind, twin in own:
            key = 'R4' if kind == 'r4' else 'R3_TWIN'
            entry = answers.get(twin['id'])
            if not third.supports('block.validate'):
                third.coverage.property(THIRD_PROPERTIES[key], 'unavailable', 'block.validate not declared')
                continue
            if main is None or entry is None or entry[0].outcome != 'compared':
                third.coverage.property(THIRD_PROPERTIES[key], 'unavailable', 'no compared third result of the case and its twin')
                continue
            other = third_program.project(twin, entry[1])[0]
            context = f"rejection case {case['case_index']} {kind} twin"

            def r4(main=main, other=other):
                return (None if cs.project(main) == cs.project(other) else
                        'R4: the restricted coins and the whole set give other projected records')

            def r3(main=main, other=other):
                fields = ('set_digest_hex', 'set_coins')
                return (None if all((main.get('ok') or {}).get(f) == (other.get('ok') or {}).get(f) for f in fields) else
                        'R3: the coins after the rejected candidate and the real block differ from the real block alone')
            third_property(third, key, context, r4 if key == 'R4' else r3)


# ---------------------------------------------------------------------------
# The run


# A placeholder DER signature with its hash type byte, for the first pass of `make_cases`.
PLACEHOLDER_SIG = '300602010102010101'


class Collect(dict):
    """The signatures of a first pass: each lookup records its signing request and gives the placeholder."""

    def __init__(self):
        super().__init__()
        self.requests = {}
        self.hit = False

    def get(self, key, default=None):
        self.requests.setdefault(key, json.loads(key))
        self.hit = True
        return PLACEHOLDER_SIG


def sign_all(signer: str, requests: list[dict], deadline: float | None = None, timeout: float = 120) -> dict:
    """Sign each request with `core-signer --sign`, in one process. Return signing key -> signature hex.

    With `deadline`, a time of `time.monotonic`, the signer gets at most the time left, and does not
    start after it (section 9.3). `campaign.run_captured` kills its process group at its timeout."""
    import campaign
    batch = [dict(r, id=f'sign-{i}') for i, r in enumerate(requests)]
    if deadline is not None:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise DeadlineExpired('the deadline passed before the signer started')
        timeout = min(timeout, remaining)
    signed = campaign.execute_signer(signer, batch, timeout)
    if 'error' in signed and deadline is not None and time.monotonic() >= deadline:
        raise DeadlineExpired('the deadline passed while the signer ran')
    if 'error' in signed:
        raise RuntimeError(f"core-signer failed: {signed['error']}")
    out = {}
    for request, response in zip(batch, signed['responses']):
        if 'error' in response:
            raise RuntimeError(f"core-signer refused a made spend: {response['error']}")
        out[signing_key(request)] = response['ok']['signatures_hex'][0]
    return out


def make_cases(args, deadline: float | None = None, on_error=None) -> tuple[list[dict], dict]:
    """The directed cases, then the free cases of the seed, until `args.cases`. Drop a block whose payload
    changed. Then sign the made spends with `core-signer --sign`, and build their cases again. The
    signer stops at `deadline`, as `sign_all` says.

    Without `on_error`, an exception of `build` or `check_plan` other than `Skip` and `PayloadChanged`
    ends the call. With it, `on_error(plan, exception)` gets each such exception, and the plan is
    dropped, so that `scripts/request_domain.py sweep` can count every one in a run."""
    stats = {'payload_changed': 0, 'skipped': 0, 'signed': 0}
    cases = []
    collect = Collect()

    def take(p):
        collect.hit = False
        try:
            requests = build(p, collect)
            check_plan(p, requests)
        except PayloadChanged:
            stats['payload_changed'] += 1
            return
        except Skip:
            stats['skipped'] += 1
            return
        except Exception as error:
            if on_error is None:
                raise
            on_error(p, error)
            return
        cases.append({'plan': p, 'requests': requests, 'signed': collect.hit})

    import campaign_headers
    derived_directed, derived_free = derived_cases(args, stats, deadline)
    for p in directed_plans() + derived_directed:
        if len(cases) >= args.cases:
            break
        take(p)
    # The free header plans take their slots of the budget after the directed plans (section 5.2).
    room = max(0, args.cases - len(cases) - len(derived_free))
    header_free = campaign_headers.free_plans(args.seed, getattr(args, 'free_headers', campaign_headers.FREE_COUNT))[:room] if room else []
    free = free_plans(args.seed, 10 * args.cases)
    while len(cases) < args.cases - len(derived_free) - len(header_free):
        take(next(free))
    for p in derived_free + header_free:
        take(p)
    if collect.requests:
        signer = getattr(args, 'signer', None)
        if not signer:
            raise ValueError('the rejection search signs made spends and requires --signer')
        signatures = sign_all(signer, list(collect.requests.values()), deadline)
        for case in cases:
            if case['signed']:
                case['requests'] = build(case['plan'], signatures)
                stats['signed'] += 1
    for case in cases:
        case.pop('signed')
    for i, case in enumerate(cases):
        case['case_index'] = i
        for j, r in enumerate(case['requests']):
            r['id'] = f'rejection-{i}-{j}'
    return cases, stats


def derived_cases(args, stats: dict, deadline: float | None) -> tuple[list[dict], list[dict]]:
    """Stage 2: derive the states of `args.ranges` in the harness, within the deadline, and return the
    directed and the free plans of their seeds."""
    names = getattr(args, 'ranges', None) or []
    if not names:
        return [], []
    import campaign_states as cs
    import derive_states
    directory = pathlib.Path(getattr(args, 'derived', None) or cs.DERIVED_DIR)
    cs.DERIVED_DIR = directory
    cs._states.clear()
    for name in names:
        try:
            derive_states.derive(name, pathlib.Path(args.corpus), args.harness, directory, deadline, args.timeout * 10,
                                 log=lambda line: print(line, file=sys.stderr))
        except derive_states.DeriveError as error:
            if deadline is not None and time.monotonic() >= deadline:
                raise DeadlineExpired(f'the deadline passed in the derivation: {error}') from error
            raise
    seeds = cs.available(directory, names)
    stats['derived_ranges'] = list(names)
    stats['derived_seeds'] = [f'{n}@{h}' for n, h in seeds]
    stats['sigops_1969_bound'] = {f'{n}@{h}': cs.sigop_bound(cs.state(n, h)) for n, h in seeds}
    return (cs.derived_plans(seeds, rejected, script_rejected, ACCEPTED),
            cs.free_derived(args.seed, seeds, getattr(args, 'free_derived', cs.FREE_DERIVED)) if args.cases > 0 else [])


# The file of a run's directory that holds its transcript, one line for each completed case.
TRANSCRIPT = 'transcript.jsonl'


# Section 9.3 gives the search and its self-test one budget. CI sets this variable to one deadline, in
# seconds since the epoch, for both commands. Every run and every child process stops at it.
DEADLINE_ENV = 'DOGELIB_REJECTION_DEADLINE'


def shared_remaining() -> float | None:
    """The seconds left before the shared deadline, or None without one."""
    value = os.environ.get(DEADLINE_ENV)
    return None if value is None else float(value) - time.time()


def kind_of(batch: list[dict]) -> str:
    """The `plan_kind` of a saved failure: `header` for a plan of block.header_sequence, else `block`."""
    import campaign_headers
    kinds = {campaign_headers.PLAN_KIND if c['plan']['op'] == campaign_headers.OP else PLAN_KIND for c in batch}
    assert len(kinds) == 1, 'a batch holds one kind of plan'
    return kinds.pop()


def batches(cases: list[dict], size: int):
    """Consecutive batches of at most `size` cases, each of one kind of plan."""
    batch = []
    for case in cases:
        if batch and (len(batch) == size or kind_of([case]) != kind_of(batch)):
            yield batch
            batch = []
        batch.append(case)
    if batch:
        yield batch


def run(args, cases=None, revisions=None, third=None) -> dict:
    """Run the cases, or make them from `args`. The reducer passes the revisions that it probed once.
    With `third`, a `third_program.Third`, the third program answers each completed batch and its
    twins after both references, within the program time limit and not the campaign budget."""
    import campaign
    import platform
    started = time.monotonic()
    deadline = started + args.seconds
    shared = shared_remaining()
    if shared is not None:
        deadline = min(deadline, started + shared)
    stats = {'payload_changed': 0, 'skipped': 0, 'signed': 0}
    if cases is None:
        cases, stats = make_cases(args, deadline)
    if revisions is None:
        try:
            revisions = campaign.metadata(args.oracle, args.harness, 0.25, deadline)
        except (TimeoutError, subprocess.TimeoutExpired) as error:
            raise DeadlineExpired(f'the deadline passed in the metadata: {error}') from error
    output = pathlib.Path(args.output) / f'run-{args.seed}-{time.time_ns()}'
    output.mkdir(parents=True, exist_ok=False)
    (output / 'failures').mkdir()
    build_info = dict(lean_toolchain=(ROOT / 'lean-toolchain').read_text().strip(), python=sys.version,
                      machine=platform.uname()._asdict())
    counts = dict.fromkeys(CLASSES, 0)
    counts['pass_count'] = 0
    batch_counts = dict(crash=0, timeout=0)
    report = new_report()
    saved, samples = [], {k: 0 for k in EXCLUSIONS}
    completed = 0
    # The transcript: for each completed case, in order, the SHA-256 of what each program got and gave.
    # The paths of this run, of its derived states and of the harness become names, so that two runs of
    # one search with two builds of the harness give equal lines (scripts/campaign_coverage.py).
    import campaign_states as cs
    derived = pathlib.Path(getattr(args, 'derived', None) or cs.DERIVED_DIR)
    places = sorted({(str(output.resolve()), '<run>'), (str(output), '<run>'),
                     (str(derived.resolve()), '<derived>'), (str(derived), '<derived>'),
                     (str(pathlib.Path(args.harness).resolve()), '<harness>'), (str(args.harness), '<harness>')},
                    key=lambda pair: -len(pair[0]))
    transcript = (output / TRANSCRIPT).open('w')

    def note(case, **parts):
        line = {'case': case['case_index']}
        for key, value in parts.items():
            text = campaign.canonical(value)
            for place, name in places:
                text = text.replace(place, name)
            line[key] = hashlib.sha256(text.encode()).hexdigest()
        transcript.write(json.dumps(line, sort_keys=True) + '\n')

    def save(batch, result, runs, harness_requests, history, directory='failures', twins=None):
        kind, side, message, code, prop = result
        requests = [r for case in batch for r in case['requests']]
        text = campaign.canonical(requests[0]) if len(requests) == 1 else campaign.canonical(requests)
        path = output / directory / f'{hashlib.sha256(text.encode()).hexdigest()}.json'
        path.parent.mkdir(parents=True, exist_ok=True)
        replay = shlex.join([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'replay',
                             str(path.resolve()), args.oracle, args.harness])
        record = dict(format=campaign.FORMAT, campaign='rejection', seed=args.seed, case_index=batch[0]['case_index'],
                      budget=dict(cases=args.cases, seconds=args.seconds), property=prop, **{'class': kind},
                      failing_side=side, plan_kind=kind_of(batch),
                      plan=dict(mode='rejection', inputs=[case['plan'] for case in batch]),
                      requests=requests, harness_requests=harness_requests, signer=[], responses=runs,
                      expected=[case['plan'].get('expected') for case in batch],
                      revisions=revisions, build=build_info, replay=replay, reduced_from=None,
                      detail=dict(message=message, code=code), timeout=args.timeout, batch_failures=history,
                      program_arguments={}, twins=twins or [])
        path.write_text(json.dumps(record, indent=2) + '\n')
        if directory == 'failures':
            saved.append(str(path))
        return str(path)

    def execute_side(program, requests):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        return campaign.execute(program, requests, min(args.timeout, remaining))

    def run_twins(batch):
        """Run the twins of R3 and R4 of a batch. A twin with `coins_file` is a child of its own, at most
        `args.jobs` at once. Return None when the deadline passed, or (twins, lean, core, errors)."""
        from concurrent.futures import ThreadPoolExecutor
        twins = {case['case_index']: (twins_of(case, output / 'states') if getattr(args, 'twins', True) else [])
                 for case in batch}
        flat = [(i, kind, r) for i, ts in twins.items() for kind, r in ts]
        if not flat:
            return twins, {}, {}, {}
        lean_out, core_out, errors = {}, {}, {}
        light = [x for x in flat if 'coins_file' not in x[2]]
        heavy = [x for x in flat if 'coins_file' in x[2]]
        if light:
            res = execute_side(args.oracle, [r for _, _, r in light])
            if res is None:
                return None
            for i, _, r in light:
                if 'error' in res:
                    errors[i] = ('lean', res['error'])
            if 'error' not in res:
                lean_out.update((r['id'], x) for (_, _, r), x in zip(light, res['responses']))
        with ThreadPoolExecutor(max_workers=getattr(args, 'jobs', 4)) as pool:
            futures = [(pool.submit(execute_side, args.oracle, [r]), (i, r)) for i, _, r in heavy]
            # The main thread waits in slices, so that a signal given to a worker stops the batch.
            results = list(zip(children.results([future for future, _ in futures]), [item for _, item in futures]))
        for res, (i, r) in results:
            if res is None:
                return None
            if 'error' in res:
                errors[i] = ('lean', res['error'])
            else:
                lean_out[r['id']] = res['responses'][0]
        sent = [(i, r) for i, _, r in flat if i not in errors]
        if sent:
            res = execute_side(args.harness, [harness_request(r, lean_out[r['id']]) for _, r in sent])
            if res is None:
                return None
            if 'error' in res:
                for i, _ in sent:
                    errors[i] = ('core', res['error'])
            else:
                core_out.update((r['id'], x) for (_, r), x in zip(sent, res['responses']))
        return twins, lean_out, core_out, errors

    def visit(batch, history) -> bool:
        nonlocal completed
        requests = [r for case in batch for r in case['requests']]
        lean = execute_side(args.oracle, requests)
        if lean is None:
            return False
        harness_requests = (requests if 'error' in lean else
                            [harness_request(r, x) for r, x in zip(requests, lean['responses'])])
        core = execute_side(args.harness, harness_requests)
        if core is None:
            return False
        runs = {'lean': lean, 'core': core}
        errors = [(side, run['error']) for side, run in runs.items() if 'error' in run]
        if errors:
            if time.monotonic() >= deadline and any(e['code'] == 'TIMEOUT' for _, e in errors):
                return False
            if len(batch) > 1:
                middle = len(batch) // 2
                evidence = history + [dict(requests=[r['id'] for r in requests],
                                           errors={s: e for s, e in errors})]
                before = counts['crash'] + counts['timeout']
                left, right = visit(batch[:middle], evidence), visit(batch[middle:], evidence)
                if left and right and counts['crash'] + counts['timeout'] == before:
                    kind = 'crash' if any(e['code'] != 'TIMEOUT' for _, e in errors) else 'timeout'
                    batch_counts[kind] += 1
                    save(batch, (kind, errors[0][0] if len(errors) == 1 else 'both',
                                 '; '.join(e['message'] for _, e in errors), errors[0][1]['code'], 'R1'),
                         runs, harness_requests, history)
                return left and right
            kind = 'crash' if any(e['code'] != 'TIMEOUT' for _, e in errors) else 'timeout'
            side = errors[0][0] if len(errors) == 1 else 'both'
            if third:
                import campaign
                campaign.count_requests(third, requests, 'stream', 'reference_excluded')
            counts[kind] += 1
            completed += 1
            record_case(report, batch[0], None, None, kind)
            note(batch[0], requests=requests, oracle=runs['lean'].get('responses', runs['lean'].get('error')),
                 harness_requests=harness_requests, core=runs['core'].get('responses', runs['core'].get('error')))
            save(batch, (kind, side, '; '.join(e['message'] for _, e in errors), errors[0][1]['code'], 'R1'),
                 runs, harness_requests, history)
            return True
        twinned = run_twins(batch)
        if twinned is None:
            return False
        twins, lean_twins, core_twins, twin_errors = twinned
        judged = {}
        if third:
            context = f"rejection cases {batch[0]['case_index']} to {batch[-1]['case_index']}"
            judged = third.contain(context, third_requests, third, requests, harness_requests, lean['responses'],
                                   core['responses'], 'stream', context, args.timeout) or {}
            offsets, offset = {}, 0
            for case in batch:
                offsets[case['case_index']] = (offset, len(case['requests']))
                offset += len(case['requests'])
            third.contain(context, third_twins, third, batch, twins, lean_twins, core_twins, twin_errors, judged,
                          offsets, args.timeout)
        offset = 0
        for case in batch:
            size = len(case['requests'])
            ours = lean['responses'][offset:offset + size]
            theirs = core['responses'][offset:offset + size]
            own = twins.get(case['case_index'], [])
            twin_runs = None
            try:
                result = classify(case, ours, theirs)
                if case['case_index'] in twin_errors:
                    side, error = twin_errors[case['case_index']]
                    if error['code'] == 'TIMEOUT' and any('coins_file' in r for _, r in own):
                        # A slow runner shows here, apart from the other candidates (section 9.3).
                        report['whole_set_twin_timeouts'] += 1
                    result = ('timeout' if error['code'] == 'TIMEOUT' else 'crash', side,
                              f"a twin request: {error['message']}", error['code'], 'R4')
                elif own:
                    a = [lean_twins[r['id']] for _, r in own]
                    b = [core_twins[r['id']] for _, r in own]
                    twin_runs = {'lean': a, 'core': b}
                    result = judge(case, result, ours, theirs, own, a, b)
                    record_twins(report, case, ours[-1], theirs[-1], own, a, b)
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as error:
                result = ('crash', 'undetermined', f'malformed response: {error}', 'MALFORMED', 'R1')
            if third:
                third.contain(f"rejection case {case['case_index']}", third_case, third, case, result,
                              [judged.get(offset + j) for j in range(size)])
            kind = result[0] if result else None
            if kind is None and case['plan'].get('known'):
                kind = 'known'
            counts[kind or 'pass_count'] += 1
            completed += 1
            record_case(report, case, ours, theirs, kind)
            note(case, requests=case['requests'], oracle=ours, harness_requests=harness_requests[offset:offset + size],
                 core=theirs, twins=[r for _, r in own], twin_oracle=[lean_twins.get(r['id']) for _, r in own],
                 twin_core=[core_twins.get(r['id']) for _, r in own], twin_error=twin_errors.get(case['case_index']))
            if result:
                evidence = {side: dict(run, responses=run['responses'][offset:offset + size],
                                       stdout_requests=[r['id'] for r in requests]) for side, run in runs.items()}
                local = harness_requests[offset:offset + size]
                if kind in EXCLUSIONS:
                    if samples[kind] < SAMPLES:
                        report['outcomes']['samples'][kind].append(
                            save([case], result, evidence, local, history, directory=f'samples/{kind}'))
                        samples[kind] += 1
                else:
                    save([case], result, evidence, local, history,
                         twins=[dict(kind=k, request=r) for k, r in own] if twin_runs is not None else None)
            offset += size
        return True

    try:
        for batch in batches(cases, args.batch_size):
            if not visit(batch, []):
                break
    finally:
        transcript.close()
    failures = sum(counts[k] for k in CANDIDATES) + sum(batch_counts.values())
    stats['twins'] = getattr(args, 'twins', True)
    finish_report(report, counts, completed, stats)
    summary = dict(output=str(output), campaign='rejection', seed=args.seed,
                   budget=dict(cases=args.cases, seconds=args.seconds), selected=len(cases), completed=completed,
                   exhausted=completed < len(cases), shared_deadline=shared is not None, counts=counts, batch_counts=batch_counts, failures=failures,
                   saved=saved, revisions=revisions, batch_size=args.batch_size, timeout=args.timeout,
                   elapsed_seconds=time.monotonic() - started, report=report)
    (output / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    if third:
        third.workload.update(selected=len(cases), completed=completed, output=str(output))
        if completed < len(cases):
            third.coverage.property('campaign workload', 'unavailable',
                                    f'{len(cases) - completed} cases did not complete within the budget')
    return summary


# ---------------------------------------------------------------------------
# The report of section 9.1


def new_report() -> dict:
    return {'sites': {key: {'directed': 0, 'free': 0, 'directed_agreed': 0, 'free_agreed': 0} for key in SITES},
            'conditions': {f'{site}: {c}': 0 for site, conds in CONDITIONS.items() for c in conds},
            'classes': {}, 'paths': {op: dict.fromkeys(paths, 0) for op, paths in INVENTORY.items()},
            'outcomes': {'samples': {k: [] for k in EXCLUSIONS}},
            'other_sites': {}, 'paths_outside_inventory': {}, 'unreachable_paths': {},
            'rejections_without_path': 0,
            'validate_cases': 0, 'whole_set_twin_timeouts': 0, 'r4': {'cases': 0, 'held': 0}, 'r3': {'cases': 0, 'held': 0},
            'r5': {'cases': 0, 'held': 0}, 'controls': {'cases': 0, 'held': 0},
            'derived': {}, 'moved': {}, 'real_sites': {}, 'condition_4': [], 'header_sites': {}, 'flags': {}}


# The sites that exit condition 2 of stage 2 asks for with a real block and both flags true.
STAGE2_FUNCTIONS = ('ConnectBlock', 'CheckTxInputs', 'CheckInputs')
SIGOPS_1969 = 'bad-blk-sigops@1969'
# Exit condition 3 of stage 2: the moved heights of section 5.3, each with the range whose seed the record
# names for it. A run that names the range must reach the site with that range's seed.
REQUIRED_MOVES = (('A', 'late-legacy-block@3077'), ('B', 'early-auxpow-block@3086'), ('C', 'bad-version@3115'),
                  ('D', 'bad-cb-height@3151'), ('C', 'bad-cb-amount@2001'))


def record_twins(report: dict, case: dict, ours: dict, core: dict, twins: list, lean: list, theirs: list):
    """Count R3 and R4, the controls of the derived seeds, the moved heights, the real sites of exit
    condition 2, and the case of exit condition 4, on a case whose twins ran."""
    import campaign_states as cs
    p = case['plan']
    held = twin_fault(case, ours, core, twins, lean, theirs) is None
    report['r4']['cases'] += 1
    report['r4']['held'] += held
    # R3 counts the rejected candidates before the real block. The controls of exit condition 1, which
    # check the same line of expected.jsonl without a candidate, count apart.
    if p.get('then_real'):
        report['r3']['cases'] += 1
        report['r3']['held'] += held
    elif p.get('committed'):
        report['controls']['cases'] += 1
        report['controls']['held'] += held
    seed = p.get('seed') or {}
    if seed.get('kind') != 'derived':
        return
    key = f"{seed['range']}@{seed['height']}"
    ok = held and classify(case, [ours], [core]) is None
    if p.get('committed') and not p['mutations']:
        report['derived'][key] = ok
    if isinstance(p['class'], list) and 'R5' in p['class']:
        report['r5']['cases'] += 1
        report['r5']['held'] += ok
    expected = p.get('expected') or {}
    if p.get('moved'):
        report['moved'][f"{seed['range']} {expected.get('site')}"] = ok
    if (p['mode'] == 'directed' and expected.get('site') in SITES and SITES[expected['site']][0] in STAGE2_FUNCTIONS
            and case['requests'][-1]['check_pow'] and case['requests'][-1]['check_merkle_root'] and ok):
        report['real_sites'][expected['site']] = report['real_sites'].get(expected['site'], 0) + 1
    if p.get('unnamed'):
        def differ(x, y):
            rx, ry = records('block.validate', x), records('block.validate', y)
            return bool(rx and ry and rx[-1].get('set_digest_hex') not in (None, ry[-1].get('set_digest_hex'))
                        and rx[-1].get('set_value') != ry[-1].get('set_value'))
        r4 = [i for i, (kind, _) in enumerate(twins) if kind == 'r4'][0]
        report['condition_4'].append({'case': key, 'height': seed['height'], 'agree_in_projection': held,
                                      'lean_differs_in_set_fields': differ(ours, lean[r4]),
                                      'core_differs_in_set_fields': differ(core, theirs[r4])})


def record_case(report: dict, case: dict, ours, theirs, kind):
    p = case['plan']
    op, mode = p['op'], p['mode']
    classes = p['class'] if isinstance(p['class'], list) else [p['class']]
    for cls in classes:
        report['classes'].setdefault(cls, {'cases': 0, 'sites': {}})['cases'] += 1
    report['validate_cases'] += op == 'block.validate'
    # The proof-of-work and Merkle flags of each operation, for the statement of what a run leaves
    # unchecked: a case with `check_pow` false skips line 2933 (docs/campaign.md).
    req = case['requests'][-1]
    flags = ', '.join(f'{k} {str(req[k]).lower()}' for k in ('check_pow', 'check_merkle_root') if k in req) or 'none'
    by_op = report['flags'].setdefault(op, {})
    by_op[flags] = by_op.get(flags, 0) + 1
    if ours is None:
        return
    lean_records, core_records = records(op, ours[-1]), records(op, theirs[-1])
    for index, record in enumerate(core_records):
        if record.get('valid') is not False:
            continue
        lean = lean_records[index] if index < len(lean_records) else {}
        path = path_of(lean.get('diagnostic'))
        if op == 'block.header_sequence':
            # Core's site from Core's own result. An ambiguous one is a site outside section 3.2.
            import campaign_headers
            site = campaign_headers.core_site(record)
            site = site if site in SITES else f"{record.get('reject_reason')}@?"
        else:
            site = site_of(op, record.get('reject_reason'), path)
        if path is None:
            report['rejections_without_path'] += 1
        elif path in INVENTORY.get(op, ()):
            report['paths'][op][path] += 1
        elif unreachable(op, path):
            report['unreachable_paths'][f'{op} {path}'] = report['unreachable_paths'].get(f'{op} {path}', 0) + 1
        else:
            report['paths_outside_inventory'][f'{op} {path}'] = report['paths_outside_inventory'].get(f'{op} {path}', 0) + 1
        if site in SITES:
            entry = report['sites'][site]
            entry[mode] += 1
            if kind is None:
                entry[mode + '_agreed'] += 1
                if op == 'block.header_sequence' and mode == 'directed':
                    report['header_sites'][site] = report['header_sites'].get(site, 0) + 1
        else:
            report['other_sites'][site] = report['other_sites'].get(site, 0) + 1
        for cls in classes:
            sites = report['classes'][cls]['sites']
            sites[site] = sites.get(site, 0) + 1
    expected = p.get('expected')
    if mode == 'directed' and expected and expected.get('condition') and kind is None:
        report['conditions'][f"{expected['site']}: {expected['condition']}"] += 1


def finish_report(report: dict, counts: dict, completed: int, stats: dict):
    report['payload_changed'] = stats.get('payload_changed', 0)
    report['skipped_plans'] = stats.get('skipped', 0)
    report['outcomes']['counts'] = {k: counts[k] for k in CLASSES}
    report['unreached_sites'] = [k for k, v in report['sites'].items() if not (v['directed'] + v['free'])]
    report['unreached_paths'] = [f'{op} {p}' for op, paths in report['paths'].items() for p, n in paths.items() if not n]
    report['unreachable_conditions'] = UNREACHABLE_CONDITIONS
    report['signed_cases'] = stats.get('signed', 0)
    report['sigops_1969_bound'] = stats.get('sigops_1969_bound', {})
    report['derived_seeds'] = stats.get('derived_seeds', [])
    report['derived_ranges'] = stats.get('derived_ranges', [])
    twins = stats.get('twins', True)
    exclusions = sum(counts[k] for k in EXCLUSIONS)
    report['exit'] = {
        'condition_1_sites': [k for k in REQUIRED_SITES if not report['sites'][k]['directed_agreed']],
        'condition_2_conditions': [k for k, n in report['conditions'].items() if not n],
        'condition_4_out_of_scope': sorted(k for k in report['other_sites']),
        'condition_5_exclusions': {'count': exclusions, 'cases': completed,
                                   'below_limit': completed > 0 and exclusions < EXCLUSION_LIMIT * completed},
        'condition_6_candidates': sum(counts[k] for k in CANDIDATES),
        'condition_3_paths': report['unreached_paths'],
        # Stage 3, exit condition 1: each site of AcceptBlockHeader and ContextualCheckBlockHeader has a
        # directed block.header_sequence case that both programs give with the rule's reason, score and code.
        'stage3_condition_1': [k for k in HEADER_SITES if not report['header_sites'].get(k)],
        # Each is also a `timeout` candidate. The count tells a slow runner from another candidate.
        'whole_set_twin_timeouts': report['whole_set_twin_timeouts'],
        'paths_outside_inventory': sorted(report['paths_outside_inventory']),
        'unreachable_paths': sorted(report['unreachable_paths']),
        'rejections_without_path': report['rejections_without_path'],
        # R4 on every case of block.validate, when the run has twins. The runs of the self-test's
        # mutants of stage 1 skip them, and their exit is not a gate.
        'r4_held': (not twins or (report['validate_cases'] > 0 and report['r4']['cases'] == report['validate_cases']
                                  and report['r4']['held'] == report['r4']['cases'])),
    }
    ranges = report['derived_ranges']
    if ranges:
        # Stage 2. Every check names what it requires, so an empty count or an empty map fails it.
        from derive_states import HEIGHTS
        required = [f'{n}@{h}' for n in ranges for h in HEIGHTS[n]]
        real = [k for k, s in SITES.items() if s[0] in STAGE2_FUNCTIONS]
        bounds = report['sigops_1969_bound']
        e = report['exit']
        # Condition 1: the control of each seed of the named ranges gives its line of expected.jsonl.
        e['stage2_condition_1'] = [k for k in required if report['derived'].get(k) is not True]
        # Condition 2: a real-block case of each site, or for line 1969 the bound of every seed under 20,001.
        sigops_bound = all(k in bounds for k in required) and max((bounds[k] for k in required), default=20001) <= 20000
        e['stage2_condition_2'] = [k for k in real if not report['real_sites'].get(k)
                                   and not (k == SIGOPS_1969 and sigops_bound)]
        # Condition 3: each required move of a named range reaches its site.
        e['stage2_condition_3'] = [f'{n} {site}' for n, site in REQUIRED_MOVES
                                   if n in ranges and report['moved'].get(f'{n} {site}') is not True]
        # Condition 4: a case whose two runs differ in the fields of the whole set and agree in the projection.
        e['stage2_condition_4'] = any(c['agree_in_projection'] and c['lean_differs_in_set_fields']
                                      and c['core_differs_in_set_fields'] for c in report['condition_4'])
        # R3 and R5: at least one case of each, and every one held.
        e['r3_held'] = report['r3']['cases'] > 0 and report['r3']['held'] == report['r3']['cases']
        e['r5_held'] = report['r5']['cases'] > 0 and report['r5']['held'] == report['r5']['cases']
    e = report['exit']
    report['exit']['pass'] = (not e['condition_1_sites'] and not e['condition_2_conditions']
                              and not e['condition_4_out_of_scope'] and e['condition_5_exclusions']['below_limit']
                              and not e['condition_6_candidates'] and not e['paths_outside_inventory']
                              and not e['condition_3_paths'] and not e['stage3_condition_1']
                              and not e['unreachable_paths'] and not e['rejections_without_path']
                              and e['r4_held'] and e.get('r3_held', True) and e.get('r5_held', True)
                              and not e.get('stage2_condition_1') and not e.get('stage2_condition_2')
                              and not e.get('stage2_condition_3') and e.get('stage2_condition_4', True))


# ---------------------------------------------------------------------------
# Replay


class DeadlineExpired(Exception):
    """The shared deadline of section 9.3 passed before a child could start."""


def replay(record: dict, oracle: str, harness: str, deadline: float | None = None) -> tuple[bool, list]:
    """Resend the stored requests unchanged to the oracle, and their harness form to the harness, and classify again.

    With `deadline`, a time of `time.monotonic`, each child gets at most the time left when it starts,
    and no child starts after it. `campaign.run_captured` kills a child's process group at its timeout."""
    import campaign

    def limit() -> float:
        if deadline is None:
            return record['timeout']
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise DeadlineExpired('the deadline passed before a replay child started')
        return min(record['timeout'], remaining)

    requests = record['requests']
    own = [(t['kind'], t['request']) for t in record.get('twins') or []]
    lean = campaign.execute(oracle, requests + [r for _, r in own], limit())
    if 'error' not in lean:
        harness_requests = [harness_request(r, x) for r, x in zip(requests + [r for _, r in own], lean['responses'])]
    else:
        harness_requests = requests + [r for _, r in own]
    core = campaign.execute(harness, harness_requests, limit())
    results = []
    errors = [(side, run['error']) for side, run in (('lean', lean), ('core', core)) if 'error' in run]
    if errors:
        kind = 'crash' if any(e['code'] != 'TIMEOUT' for _, e in errors) else 'timeout'
        results.append((kind, errors[0][0] if len(errors) == 1 else 'both'))
    else:
        offset = 0
        for p in record['plan']['inputs']:
            size = 1
            case = {'plan': p, 'requests': requests[offset:offset + size]}
            ours, theirs = lean['responses'][offset:offset + size], core['responses'][offset:offset + size]
            result = classify(case, ours, theirs)
            if own:
                n = len(requests)
                result = judge(case, result, ours, theirs, own, lean['responses'][n:], core['responses'][n:])
            if result:
                results.append(result[:2])
            offset += size
    reproduced = any(kind == record['class'] and side == record['failing_side'] for kind, side in results)
    return reproduced, results
