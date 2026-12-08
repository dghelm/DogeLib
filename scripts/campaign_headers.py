"""Header plans of the rejection search: design record 0013, stage 3 (header acceptance).

A header plan builds one `block.header_sequence` request: the index entries, the failed list, the
adjusted time, the checkpoint option and the headers (section 5.1). Its seeds are those of section 4
alone: the full mainnet headers of `tests/block/mainnet-*-full-headers` and the regtest header
sequences of `tests/block/regtest-header-sequences`. A real full header keeps all of its bytes, so it
keeps its seed's AuxPoW payload and AuxPoW bit (`Block.payloadNoWitness`). The one change of a header,
its nonce, is refused on a header with the AuxPoW bit.

The class *Header index* of section 5.3 aims at the four sites of `AcceptBlockHeader` (lines 3205 to
3267 of `src/validation.cpp` at e0a1c157) and at `bad-fork-prior-to-checkpoint`. The directed cases of
this module also reach the other six sites of `ContextualCheckBlockHeader` through
`block.header_sequence` (stage 3, exit condition 1).

Core's site of a rejection comes from Core's own result, never from the oracle (`core_site`).
"""

import copy
import json
import pathlib
import random

ROOT = pathlib.Path(__file__).resolve().parent.parent
OP = 'block.header_sequence'
PLAN_KIND = 'header'
MAINNET = {name: ROOT / f'tests/block/mainnet-{name}-full-headers/headers.txt'
           for name in ('auxpow-activation', 'bip66', 'bip65')}
REGTEST = ROOT / 'tests/block/regtest-header-sequences/sequences.json'
MAX_HEIGHT = 2147483646
INT64_MIN, INT64_MAX = -2**63, 2**63 - 1
# The free header cases of a run, from a stream of their own (section 5.2).
FREE_COUNT = 16


class Skip(Exception):
    """A plan that its seed cannot hold, or whose request leaves the documented domain of the operation."""


def sha256d(data: bytes) -> bytes:
    import hashlib
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def display(raw: bytes) -> str:
    return sha256d(raw[:80])[::-1].hex()


def prev_display(raw: bytes) -> str:
    return raw[4:36][::-1].hex()


_mainnet = {}


def mainnet_rows(name: str) -> dict[int, str]:
    """Height -> full header hex of a committed mainnet fixture."""
    if name not in _mainnet:
        _mainnet[name] = {int(h): raw for h, raw in (line.split() for line in MAINNET[name].read_text().splitlines())}
    return _mainnet[name]


_regtest = None


def regtest() -> dict:
    global _regtest
    if _regtest is None:
        _regtest = json.loads(REGTEST.read_text())
    return _regtest


def regtest_case(name: str) -> dict:
    return next(c for c in regtest()['cases'] if c['name'] == name)


def entry(raw_hex: str, height: int, anchor: bool = False) -> dict:
    return dict(header_hex=raw_hex[:160], height=height, anchor=anchor, failed_valid=False, failed_child=False,
                scripts_valid=False, chain_work='00' * 32)


def header_time(raw_hex: str) -> int:
    return int.from_bytes(bytes.fromhex(raw_hex)[68:72], 'little')


def auxpow_bit(raw_hex: str) -> bool:
    return bool(int.from_bytes(bytes.fromhex(raw_hex)[:4], 'little') & 0x100)


# ---------------------------------------------------------------------------
# Seeds and drafts


class Draft:
    """The parts of one request, which the mutations change in order."""

    def __init__(self, seed: dict):
        if seed['kind'] == 'mainnet':
            rows = mainnet_rows(seed['fixture'])
            low = seed['top'] - seed['count'] + 1
            if any(h not in rows for h in range(low, seed['top'] + 1)) or any(h not in rows for h in seed['headers']):
                raise Skip('the fixture does not hold the heights of the seed')
            self.network = 'mainnet'
            self.index = [entry(rows[h], h, anchor=h == low) for h in range(low, seed['top'] + 1)]
            self.failed = []
            self.headers = [rows[h] for h in seed['headers']]
            # The adjusted time of the comparison's mainnet sequences: the latest header time of the call.
            self.adjusted_time = max(header_time(r) for r in self.headers)
            self.checkpoints = True
        elif seed['kind'] == 'regtest':
            request = copy.deepcopy(regtest_case(seed['case'])['request'])
            self.network = request['network']
            self.index, self.failed, self.headers = request['index'], request['failed_blocks'], request['headers']
            self.adjusted_time, self.checkpoints = request['adjusted_time'], request['checkpoints_enabled']
        else:
            raise ValueError(f"unknown header seed kind {seed['kind']}")
        self.seed = seed

    def entry_at(self, offset: int) -> dict:
        """The index entry `offset` places below the top: 0 is the highest entry, as the seed lists them."""
        ordered = sorted(self.index, key=lambda e: e['height'])
        return ordered[-1 - offset]


OPS = {}


def operator(name, cls):
    def register(f):
        OPS[name] = (cls, f)
        return f
    return register


@operator('flag', 'Header index')
def op_flag(d: Draft, value):
    """A failure flag or `scripts_valid` on an index entry. A listed `failed_valid` entry joins the failed list,
    which holds only entries with `failed_valid` (docs/oracle.md, header-sequence validation)."""
    e = d.entry_at(value['entry'])
    e[value['flag']] = True
    if value['flag'] == 'failed_valid' and value.get('listed', True):
        h = display(bytes.fromhex(e['header_hex']))
        if h not in d.failed:
            d.failed.append(h)


@operator('anchor', 'Header index')
def op_anchor(d: Draft, value):
    d.entry_at(value)['anchor'] = True


@operator('drop_top', 'Header index')
def op_drop_top(d: Draft, value):
    """Remove the highest entry, so a header that names it has an unknown predecessor."""
    top = d.entry_at(0)
    d.index.remove(top)
    h = display(bytes.fromhex(top['header_hex']))
    d.failed = [f for f in d.failed if f != h]


@operator('second_chain', 'Header index')
def op_second_chain(d: Draft, value):
    """Add the anchored entries of the fixture heights `value[0]` to `value[1]`, as a second branch."""
    rows = mainnet_rows(d.seed['fixture'])
    heights = {e['height'] for e in d.index}
    for h in range(value[0], value[1] + 1):
        if h in heights or h not in rows:
            raise Skip('the second chain overlaps the index or leaves the fixture')
        d.index.append(entry(rows[h], h, anchor=h == value[0]))


@operator('shift', 'Supplied state')
def op_shift(d: Draft, value):
    """Move every index entry by `value` heights. The genesis entry cannot move."""
    for e in d.index:
        if e['height'] == 0 or not 1 <= e['height'] + value <= MAX_HEIGHT:
            raise Skip('a moved height leaves the domain')
        e['height'] += value


@operator('adjusted', 'Supplied state')
def op_adjusted(d: Draft, value):
    d.adjusted_time = header_time(d.headers[value['header']]) + value['delta']


@operator('checkpoints', 'Header index')
def op_checkpoints(d: Draft, value):
    d.checkpoints = bool(value)


@operator('nonce', 'Header fields')
def op_nonce(d: Draft, value):
    raw = d.headers[value['header']]
    if auxpow_bit(raw):
        raise Skip('the nonce of a header with the AuxPoW bit')
    data = bytearray.fromhex(raw)
    data[76:80] = ((int.from_bytes(data[76:80], 'little') + value['delta']) % 2**32).to_bytes(4, 'little')
    d.headers[value['header']] = data.hex()


@operator('replace_header', 'Header fields')
def op_replace_header(d: Draft, value):
    """Put the mined regtest fixture header `value['name']` in the place of header `value['index']`."""
    d.headers[value['index']] = regtest()['headers'][value['name']]['header_hex']


@operator('reverse', 'Header index')
def op_reverse(d: Draft, value):
    d.headers.reverse()


@operator('repeat', 'Header index')
def op_repeat(d: Draft, value):
    d.headers.append(d.headers[value])


def apply(plan: dict) -> Draft:
    d = Draft(plan['seed'])
    for m in plan['mutations']:
        try:
            OPS[m['op']][1](d, m.get('value'))
        except (IndexError, KeyError, StopIteration):
            raise Skip(f"{m['op']} has no target") from None
    for drop in sorted(plan.get('drop_headers', ()), reverse=True):
        if drop >= len(d.headers):
            raise Skip('no header to remove')
        del d.headers[drop]
    return d


def domain_fault(d: Draft) -> str | None:
    """The rule of the documented domain (docs/oracle.md, header-sequence validation) that the request breaks."""
    keys = {}
    for e in d.index:
        k = display(bytes.fromhex(e['header_hex']))
        if k in keys:
            return 'duplicate index key'
        keys[k] = e
    for e in d.index:
        raw = bytes.fromhex(e['header_hex'])
        if e['anchor'] or e['height'] == 0:
            continue
        parent = keys.get(prev_display(raw))
        if parent is None or parent['height'] + 1 != e['height']:
            return 'an entry without its predecessor'
    if any(f not in keys or not keys[f]['failed_valid'] for f in d.failed) or len(set(d.failed)) != len(d.failed):
        return 'a failed-list member without failed_valid, or a repeated member'
    if not INT64_MIN <= d.adjusted_time <= INT64_MAX - 7200:
        return 'the adjusted time'
    if any(len(a) > 4096 for a in (d.index, d.failed, d.headers)):
        return 'an array above 4096 members'
    return None


def build(plan: dict) -> list[dict]:
    d = apply(plan)
    fault = domain_fault(d)
    if fault:
        raise Skip(fault)
    return [{'op': OP, 'network': d.network, 'mode': 'base', 'adjusted_time': d.adjusted_time,
             'checkpoints_enabled': d.checkpoints, 'index': d.index, 'failed_blocks': d.failed,
             'headers': d.headers}]


def changed_nonces(plan: dict) -> list[str]:
    """The headers of the request whose nonce a mutation of `plan` changed, as hexadecimal strings. A later
    mutation can move a header (`reverse`, `repeat`), change it again or remove it, so the mutations run
    again in order, and the result names the bytes, not the position."""
    d = Draft(plan['seed'])
    changed = set()
    for m in plan['mutations']:
        OPS[m['op']][1](d, m.get('value'))
        if m['op'] == 'nonce':
            changed.add(d.headers[m['value']['header']])
    for drop in sorted(plan.get('drop_headers', ()), reverse=True):
        del d.headers[drop]
    return [h for h in dict.fromkeys(d.headers) if h in changed]


def check_plan(p: dict, requests: list[dict]):
    """The facts of a directed rule that the bytes alone decide: each header with a changed nonce fails
    Core's `CheckProofOfWork` (`oracle_block_check.core_pow_fails`). A compact target that line 124 of
    src/pow.cpp refuses fails it whatever the nonce."""
    import campaign_blocks as cb
    if not any(m['op'] == 'nonce' for m in p['mutations']):
        return
    for raw in changed_nonces(p):
        if raw not in requests[0]['headers']:
            raise ValueError('a changed header is not in the request')
        if not cb.core_pow_fails(bytes.fromhex(raw)[:80], requests[0]['network']):
            raise Skip('the changed header meets its target')


# ---------------------------------------------------------------------------
# Core's site of a rejection, from Core's own result


AMBIGUOUS = 'ambiguous'
# `bad-prevblk` of AcceptBlockHeader: the score and the code of lines 3231 and 3234.
PREVBLK_UNMARKED = {(10, 0): 'bad-prevblk@3231', (100, 16): 'bad-prevblk@3234'}


def core_site(record: dict) -> str | None:
    """The reject site of Core's result of `block.header_sequence`, or AMBIGUOUS, or None for acceptance.

    Three sites share `bad-prevblk`. On a rejection, `marked_failed_child` is Core's `setDirtyBlockIndex`
    after the call (`harness/core/core_oracle.cpp`, `headerSequence`). Between the start of
    `AcceptBlockHeader` and a `return false`, only the loop of lines 3246 to 3250 inserts into that set:
    `AddToBlockIndex` (line 2785) runs only after acceptance (line 3260). That loop starts at the
    predecessor, which line 3233 has already found without a failure flag, and stops at a failed member of
    `gFailedBlocks`, so it visits the predecessor at least. So a non-empty list is line 3253. With an empty
    list, the score and the code of line 3231 or line 3234 name the site. Any other result names none."""
    import campaign_blocks as cb
    if record.get('valid') is not False:
        return None
    reason = record.get('reject_reason')
    if not isinstance(reason, str):
        return AMBIGUOUS
    name = 'bad-version' if reason.startswith('bad-version(') else reason
    if name == 'bad-prevblk':
        marks = record.get('marked_failed_child')
        if isinstance(marks, list) and marks:
            return 'bad-prevblk@3253'
        if marks == []:
            return PREVBLK_UNMARKED.get((record.get('dos'), record.get('reject_code')), AMBIGUOUS)
        return AMBIGUOUS
    matches = [k for k, s in cb.SITES.items() if s[1] == name]
    return matches[0] if len(matches) == 1 else AMBIGUOUS


LEAN_PREVBLK = {'prevBlockNotFound': 'bad-prevblk@3231', 'prevBlockInvalid': 'bad-prevblk@3234',
                'failedAncestor': 'bad-prevblk@3253'}


def lean_site(record: dict, path: str | None) -> str | None:
    """The oracle's site: its reason, and for `bad-prevblk` the constructor of its diagnostic."""
    import campaign_blocks as cb
    if record.get('valid') is not False:
        return None
    reason = record.get('reject_reason') or ''
    name = 'bad-version' if reason.startswith('bad-version(') else reason
    if name == 'bad-prevblk':
        return LEAN_PREVBLK.get(path or '', AMBIGUOUS)
    matches = [k for k, s in cb.SITES.items() if s[1] == name]
    return matches[0] if len(matches) == 1 else AMBIGUOUS


def text_fault(ours: dict, core: dict) -> tuple[str, str] | None:
    """Section 6.1: each side's reason, score and code against the table of section 3.2, at the site that
    its own result names. `scripts/compare_core.py` compares the two sides, not their scores with Core's text."""
    import campaign_blocks as cb
    faults = []
    for side, response in (('lean', ours), ('core', core)):
        record = response.get('ok') if isinstance(response.get('ok'), dict) else None
        if not record or record.get('valid') is not False:
            continue
        site = (core_site(record) if side == 'core'
                else lean_site(record, cb.path_of(record.get('diagnostic'))))
        if site in (None, AMBIGUOUS) or site not in cb.SITES:
            faults.append((side, f'{side}: the rejection names no site of section 3.2'))
            continue
        _, _, _, dos, code = cb.SITES[site]
        if (record.get('dos'), record.get('reject_code')) != (dos, code):
            faults.append((side, f'{side}: score {record.get("dos")} and code {record.get("reject_code")} '
                                 f'differ from those of {site}'))
    if not faults:
        return None
    return ('both' if len(faults) == 2 else faults[0][0]), '; '.join(f for _, f in faults)


# ---------------------------------------------------------------------------
# Directed plans. Each rule cites the lines of src/validation.cpp at the pin.


def hplan(seed: dict, mutations: list, expected, rule: str, cls: str = 'Header index') -> dict:
    return {'mode': 'directed', 'class': cls, 'op': OP, 'seed': seed,
            'mutations': [dict(op=name, value=value) for name, value in mutations], 'expected': expected, 'rule': rule}


def aux(top=371330, headers=(371331,), count=11):
    """A seed of the auxpow-activation headers: `count` entries up to `top`, anchored at the lowest."""
    return {'kind': 'mainnet', 'fixture': 'auxpow-activation', 'top': top, 'count': count, 'headers': list(headers)}


def at(expected, position: int):
    return dict(expected, position=position)


def directed_plans() -> list[dict]:
    import campaign_blocks as cb

    def rej(site, position=0, condition=None, reason=None):
        return at(cb.rejected(site, condition, reason), position)

    out = []
    add = out.append
    # --- AcceptBlockHeader (lines 3205 to 3267)
    add(hplan(aux(), [], None, 'a real header on its real predecessor (lines 3226 to 3260)'))
    add(hplan(aux(headers=(371330,)), [], None, 'a known header without a failure flag is accepted (line 3221)'))
    for flag, listed in (('failed_child', False), ('failed_valid', True), ('failed_valid', False)):
        add(hplan(aux(headers=(371330,)), [('flag', {'entry': 0, 'flag': flag, 'listed': listed})],
                  rej('duplicate@3220'), f'a known header whose entry has {flag} (lines 3214 to 3220)'))
    add(hplan(aux(headers=(371332,)), [], rej('bad-prevblk@3231'),
              'the predecessor 371331 is not in the index (lines 3228 to 3231)'))
    add(hplan(aux(), [('drop_top', None)], rej('bad-prevblk@3231'),
              'the index without the predecessor (lines 3228 to 3231)'))
    for flag, listed in (('failed_child', False), ('failed_valid', True)):
        add(hplan(aux(), [('flag', {'entry': 0, 'flag': flag, 'listed': listed})], rej('bad-prevblk@3234'),
                  f'the predecessor has {flag} (lines 3233 and 3234)'))
    for below in (2, 3, 1):
        add(hplan(aux(), [('flag', {'entry': below, 'flag': 'failed_valid', 'listed': True})], rej('bad-prevblk@3253'),
                  f'a member of the failed list {below} entries below the predecessor, which has no flag and is not '
                  'BLOCK_VALID_SCRIPTS (lines 3241 to 3253)'))
    add(hplan(aux(), [('flag', {'entry': 2, 'flag': 'failed_valid', 'listed': False})], None,
              'a failed_valid ancestor outside the failed list: gFailedBlocks does not hold it (lines 3242 to 3253)'))
    add(hplan(aux(), [('flag', {'entry': 2, 'flag': 'failed_valid', 'listed': True}),
                      ('flag', {'entry': 0, 'flag': 'scripts_valid'})], None,
              'a BLOCK_VALID_SCRIPTS predecessor skips the failed list (line 3241)'))
    add(hplan(aux(top=371331, headers=(371332,), count=12),
              [('anchor', 10), ('flag', {'entry': 11, 'flag': 'failed_valid', 'listed': True})], None,
              'a failed entry below an anchor is no ancestor of the predecessor (docs/oracle.md, the anchor)'))
    add(hplan(aux(), [('second_chain', (371332, 371337))], rej('bad-fork-prior-to-checkpoint@3099'),
              'checkpoints enabled, and the index holds the checkpoint 371,337 (chainparams.cpp, line 185), '
              'above the candidate height 371,331 (lines 3093 to 3099)'))
    add(hplan(aux(), [('second_chain', (371332, 371337)), ('checkpoints', False)], None,
              'the same fork with checkpoints disabled passes line 3095'))
    # --- CheckBlockHeader and ContextualCheckBlockHeader through AcceptBlockHeader (lines 3224 and 3238)
    add(hplan(aux(), [('nonce', {'header': 0, 'delta': 1})], rej('high-hash@2934'),
              'the changed nonce of a pure header: its scrypt digest is above its target (lines 2933 and 2934); '
              'the generator computes the digest with hashlib.scrypt', cls='Header fields'))
    add(hplan(aux(top=371336, headers=(371337,)), [('shift', -1)], rej('early-auxpow-block@3086'),
              'the AuxPoW header of 371,337 at height 371,336, where legacy blocks are allowed (lines 3082 to 3086)',
              cls='Supplied state'))
    add(hplan(aux(top=371336, headers=(371337,)), [], None, 'the AuxPoW header of 371,337 at its height'))
    add(hplan(aux(), [('adjusted', {'header': 0, 'delta': -7201})], rej('time-too-new@3108'),
              'the header time is one second above the adjusted time plus 7,200 (lines 3107 and 3108)',
              cls='Supplied state'))
    add(hplan(aux(), [('adjusted', {'header': 0, 'delta': -7200})], None,
              'the header time at the adjusted time plus 7,200 passes line 3107', cls='Supplied state'))
    add(hplan({'kind': 'mainnet', 'fixture': 'bip65', 'top': 3464749, 'count': 11, 'headers': [3464750]},
              [('shift', 1)], rej('bad-version@3115', condition='base version below 4 from BIP65Height',
                                  reason='bad-version(0x00000003)'),
              'the base version 3 header of 3,464,750 at BIP65Height 3,464,751 (lines 3113 to 3116)',
              cls='Supplied state'))
    add(hplan({'kind': 'mainnet', 'fixture': 'bip65', 'top': 3464749, 'count': 11, 'headers': [3464750]}, [], None,
              'the base version 3 header of 3,464,750 below BIP65Height'))
    add(hplan(aux(), [('shift', 1034383 - 371331)],
              rej('bad-version@3115', condition='base version below 3 from BIP66Height', reason='bad-version(0x00000002)'),
              'the base version 2 header of 371,331 at BIP66Height 1,034,383 (lines 3113 to 3116); the required '
              'nBits reads only the predecessor entries and the parameter record (section 5.3)', cls='Supplied state'))
    add(hplan({'kind': 'mainnet', 'fixture': 'bip66', 'top': 1034382, 'count': 11, 'headers': [1034383, 1034384]},
              [], None, 'real headers across BIP66Height'))
    # Regtest: the mined headers of design record 0008. No mainnet seed holds a legacy header with 11 entries
    # below it, another nBits or an earlier time, without a new proof of work.
    for case, site, position, condition, reason, rule in (
            ('legacy_20', 'late-legacy-block@3077', 0, None, None,
             'a legacy header at the regtest AuxPoW start 20 (chainparams.cpp, line 390; lines 3073 to 3077)'),
            ('wrong-bits-middle', 'bad-diffbits@3090', 1, None, None,
             'nBits 0x207ffffe where GetNextWorkRequired gives the limit (lines 3089 and 3090)'),
            ('future-time', 'time-too-new@3108', 0, None, None,
             'a header time 19,900 seconds above the adjusted time (lines 3107 and 3108)'),
            ('version-boundary-1251', 'bad-version@3115', 1, 'base version below 3 from BIP66Height',
             'bad-version(0x00000002)', 'base version 2 at the regtest BIP66Height 1,251 (chainparams.cpp, line 391)'),
            ('version-boundary-1351', 'bad-version@3115', 1, 'base version below 4 from BIP65Height',
             'bad-version(0x00000003)', 'base version 3 at the regtest BIP65Height 1,351 (chainparams.cpp, line 432)'),
            ('failed-grandparent', 'bad-prevblk@3253', 0, None, None,
             'a failed grandparent in the failed list (lines 3241 to 3253)'),
            ('unknown-first', 'bad-prevblk@3231', 0, None, None, 'an unknown predecessor (lines 3229 to 3231)')):
        add(hplan({'kind': 'regtest', 'case': case}, [], rej(site, position, condition, reason), rule))
    add(hplan({'kind': 'regtest', 'case': 'future-time'}, [('replace_header', {'index': 0, 'name': 'old_time'})],
              rej('time-too-old@3104'), 'the header time equals the median time past of genesis, a and b, '
              '1,296,688,605 (lines 3103 and 3104)', cls='Header fields'))
    add(hplan({'kind': 'regtest', 'case': 'legacy_19'}, [], None, 'a legacy header below the regtest AuxPoW start'))
    return out


# ---------------------------------------------------------------------------
# Free plans (section 5.2): agreement alone, with requests inside the documented domain


def free_seed(rng: random.Random) -> dict:
    kind = rng.choice(('auxpow-activation', 'auxpow-activation', 'bip66', 'bip65', 'regtest'))
    if kind == 'regtest':
        # The cases with a verdict; `short-anchor-view` gives an adapter error.
        cases = [c['name'] for c in regtest()['cases']
                 if c['expected'].get('valid') is True or c['expected'].get('reject_reason') is not None]
        return {'kind': 'regtest', 'case': rng.choice(sorted(cases))}
    rows = mainnet_rows(kind)
    low, high = min(rows), max(rows)
    count = rng.randint(11, 14)
    n = rng.randint(1, 3)
    top = rng.randint(low + count - 1, high - n)
    return {'kind': 'mainnet', 'fixture': kind, 'top': top, 'count': count,
            'headers': list(range(top + 1, top + 1 + n))}


def free_mutation(rng: random.Random, seed: dict) -> dict:
    count = seed.get('count', 3)
    choices = [
        ('flag', lambda: {'entry': rng.randrange(min(count, 4)),
                          'flag': rng.choice(('failed_valid', 'failed_child', 'scripts_valid')),
                          'listed': rng.random() < 0.8}),
        ('drop_top', lambda: None),
        ('adjusted', lambda: {'header': 0, 'delta': rng.choice((-7201, -7200, 0, 1))}),
        ('checkpoints', lambda: rng.random() < 0.5),
        ('nonce', lambda: {'header': 0, 'delta': rng.choice((1, 2))}),
        ('reverse', lambda: None),
        ('repeat', lambda: 0),
    ]
    if seed['kind'] == 'mainnet':
        choices.append(('shift', lambda: rng.choice((-1, 1))))
        if count > 11:
            choices.append(('anchor', lambda: rng.randint(10, count - 1)))
    name, value = rng.choice(choices)
    return {'op': name, 'value': value()}


def free_plans(seed: int, count: int):
    """`count` free header plans. The stream is its own, so the free block plans of a seed stay the same."""
    rng = random.Random(f'header-{seed}')
    out = []
    tries = 0
    while len(out) < count and tries < 50 * count:
        tries += 1
        s = free_seed(rng)
        mutations = [free_mutation(rng, s) for _ in range(rng.randint(1, 4))]
        p = {'mode': 'free', 'class': sorted({OPS[m['op']][0] for m in mutations}), 'op': OP, 'seed': s,
             'mutations': mutations, 'expected': None, 'rule': None}
        try:
            build(p)
        except Skip:
            continue
        out.append(p)
    return out


# ---------------------------------------------------------------------------
# The reducer's step 2 for a header plan


def step_headers(plan: dict, failed_at: int | None):
    """Remove each header after the failure, which no step reads, then each earlier header that no later
    header of the request names as its predecessor. `drop_headers` holds positions of the headers after the
    mutations, and `failed_at` a position of the request, after the earlier removals."""
    try:
        d = apply(dict(plan, drop_headers=[]))
    except Skip:
        return
    dropped = set(plan.get('drop_headers', ()))
    remaining = [i for i in range(len(d.headers)) if i not in dropped]
    if failed_at is None or failed_at >= len(remaining):
        return
    tail = remaining[failed_at + 1:]
    if tail:
        yield dict(plan, drop_headers=sorted(dropped | set(tail))), f'remove {len(tail)} headers after the failure'
    for k in reversed(range(failed_at)):
        i = remaining[k]
        h = display(bytes.fromhex(d.headers[i]))
        if not any(prev_display(bytes.fromhex(d.headers[j])) == h for j in remaining[k + 1:]):
            yield dict(plan, drop_headers=sorted(dropped | {i})), f'remove header {k}'
