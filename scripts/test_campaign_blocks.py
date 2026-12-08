"""Self-test of the rejection search of design record 0013, stage 1 (section 10).

Usage: python3 -I scripts/test_campaign_blocks.py <dogelib-oracle> <core-oracle-trap> <core-signer>

The test checks, without a network:

- The inventory of constructor paths of section 9.2 against the inductive types of the Lean
  source, constructor by constructor (exit condition 5).
- The constructor path of sample diagnostics, and the site of each reason.
- The generator keeps each seed's AuxPoW payload unchanged, and drops and counts a block that does not.
- Each exclusion of section 6.3 on a request that passes its domain check, and a candidate on a
  request that fails it. The exclusion `unsupported` needs the documented oracle error and a
  well-formed result of Core. The exclusion `out-of-domain` needs a walk of ConnectBlock that reaches
  a sum outside the int64_t range, and a case whose path the walk cannot establish stays a candidate.
- The self-test stops at the shared deadline of section 9.3 in DOGELIB_REJECTION_DEADLINE, or after
  600 seconds without it, and each child process stops at that deadline.
- The planted mutants K1 to K4, K8 and K9 of section 10: each is detected on the cases of the CI
  seed, its saved failure keeps its trigger and replays with the planted program and not with the
  real one, and no K9 case is an exclusion (exit condition 4).
- Stage 3: the site of a header rejection from Core's own marks, score and code, the score and code of
  each side against its site, the reducer's removal of headers, and K7 on the directed header cases,
  with its reduction and replay (exit condition 3).
"""

import argparse
import copy
import hashlib
import json
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import campaign_blocks as cb  # noqa: E402
import children  # noqa: E402

CI_SEED = 20261130
LEAN_TYPES = {
    'CheckTransactionError': 'DogeLib/Transaction/Check.lean',
    'CheckBlockError': 'DogeLib/Block/Check.lean',
    'ContextualHeaderError': 'DogeLib/Block/ContextualCheck.lean',
    'ContextualBodyError': 'DogeLib/Block/ContextualBody.lean',
    'ValidateError': 'DogeLib/Block/Validate.lean',
    'ConnectBlockError': 'DogeLib/Block/Connect.lean',
    'CheckTxInputsError': 'DogeLib/Block/TxInputs.lean',
    'HeaderRejection': 'DogeLib/Block/HeaderSequence.lean',
}
ROOTS = {'tx.check': 'CheckTransactionError', 'block.check': 'CheckBlockError',
         'block.contextual_check': 'ContextualHeaderError', 'block.contextual_check_body': 'ContextualBodyError',
         'block.validate': 'ValidateError', 'block.header_sequence': 'HeaderRejection'}
# A constructor whose doc comment says it is not a rejection of Core (section 9.2, condition 3).
NOT_CORE = re.compile(r'Adapter error|Not a Core result')


def check(condition, detail='rejection self-test check failed'):
    if not condition:
        raise RuntimeError(detail)


# ---------------------------------------------------------------------------
# The inventory against the Lean source


def constructors(name: str) -> list[tuple[str, list[str], str]]:
    """The constructors of an inductive type: name, argument types and doc comment."""
    text = (ROOT / LEAN_TYPES[name]).read_text()
    start = text.index(f'inductive {name} where')
    body = text[start:text.index('deriving', start)]
    out = []
    for match in re.finditer(r'(/--(?:(?!-/).)*-/)?\s*\|\s*(\w+)([^\n]*)', body, re.S):
        doc, ctor, args = match.group(1) or '', match.group(2), match.group(3)
        out.append((ctor, re.findall(r':\s*([A-Z]\w*)\)', args), doc))
    return out


def lean_paths(op: str) -> dict[str, str]:
    """Each path from the error type of `op`, with its category: counted, unreachable or not-core."""
    found = {}

    def walk(type_name, prefix):
        for ctor, args, doc in constructors(type_name):
            path = prefix + [ctor]
            text = '.'.join(path)
            if text in cb.INVENTORY[op]:
                found[text] = 'counted'
                continue
            if cb.unreachable(op, text):
                found[text] = 'unreachable'
                continue
            if NOT_CORE.search(doc):
                found[text] = 'not-core'
                continue
            if ctor == 'script':
                for flag in ('true', 'false'):
                    found[f'{text}.{flag}'] = 'counted' if f'{text}.{flag}' in cb.INVENTORY[op] else 'uncategorized'
                continue
            nested = [a for a in args if a in LEAN_TYPES]
            if nested:
                walk(nested[0], path)
            else:
                found[text] = 'uncategorized'

    walk(ROOTS[op], [])
    return found


def inventory_check() -> list[str]:
    lines = []
    for op in cb.INVENTORY:
        found = lean_paths(op)
        counted = [p for p, c in found.items() if c == 'counted']
        check(not [p for p, c in found.items() if c == 'uncategorized'],
              f'{op}: a path of the Lean source is in no category: {[p for p, c in found.items() if c == "uncategorized"]}')
        check(sorted(counted) == sorted(cb.INVENTORY[op]),
              f'{op}: the inventory differs from the Lean source: {sorted(set(cb.INVENTORY[op]) ^ set(counted))}')
        check(all(found.get(p) == 'unreachable' or any(q.startswith(p + '.') for q in found if found[q] == 'unreachable')
                  for p in cb.UNREACHABLE.get(op, ())), f'{op}: an unreachable path is not in the Lean source')
        lines.append(f'{op}: {len(counted)} counted, '
                     f'{sum(c == "unreachable" for c in found.values())} unreachable, '
                     f'{sum(c == "not-core" for c in found.values())} not a Core rejection')
    return lines


def path_checks():
    samples = {
        'ConnectBlock: DogeLib.Block.ValidateError.connect\n  (DogeLib.Block.ConnectBlockError.txInputs 1 '
        '(DogeLib.Block.CheckTxInputsError.inBelowOut))': 'connect.txInputs.inBelowOut',
        'CheckBlockHeader: DogeLib.Block.ValidateError.header (DogeLib.Block.CheckPowError.highHash)': 'header',
        'ConnectBlock: DogeLib.Block.ValidateError.connect (DogeLib.Block.ConnectBlockError.script 1 0 false '
        '(DogeLib.Script.ScriptError.sigDer))': 'connect.script.false',
        'DogeLib.Block.CheckBlockError.transaction 1 (DogeLib.Transaction.CheckTransactionError.vinEmpty)':
            'transaction.vinEmpty',
        'DogeLib.Block.ContextualHeaderError.badVersion 2': 'badVersion',
    }
    for text, path in samples.items():
        check(cb.path_of(text) == path, f'path of {text!r}: {cb.path_of(text)!r}')
    check(cb.site_of('block.validate', 'bad-blk-sigops', 'connect.sigOps') == 'bad-blk-sigops@1969')
    check(cb.site_of('block.validate', 'bad-blk-sigops', 'checkBlock.sigOps') == 'bad-blk-sigops@2994')
    check(cb.site_of('block.validate', 'bad-version(0x00000002)', 'contextualHeader.badVersion') == 'bad-version@3115')
    check(cb.site_of('block.validate', 'bad-txns-nonfinal', None) == 'bad-txns-nonfinal@1958')
    header = {
        '{ position := 0, error := DogeLib.Block.HeaderStepError.rejection (DogeLib.Block.HeaderRejection.duplicate) }':
            'duplicate',
        '{ position := 0,\n  error := DogeLib.Block.HeaderStepError.rejection\n             '
        '(DogeLib.Block.HeaderRejection.highHash (DogeLib.Block.CheckPowError.proofOfWorkFailed)) }': 'highHash',
        '{ position := 1, error := DogeLib.Block.HeaderStepError.rejection (DogeLib.Block.HeaderRejection.contextual '
        '(DogeLib.Block.ContextualHeaderError.badVersion 2)) }': 'contextual.badVersion',
        '{ position := 0, error := DogeLib.Block.HeaderStepError.rejection (DogeLib.Block.HeaderRejection.failedAncestor '
        '[96, 187, 108]) }': 'failedAncestor',
    }
    for text, path in header.items():
        check(cb.path_of(text) == path, f'path of {text!r}: {cb.path_of(text)!r}')
    for path, site in (('prevBlockNotFound', 'bad-prevblk@3231'), ('prevBlockInvalid', 'bad-prevblk@3234'),
                       ('failedAncestor', 'bad-prevblk@3253'), (None, 'bad-prevblk@?')):
        check(cb.site_of('block.header_sequence', 'bad-prevblk', path) == site, f'header site of {path}')
    header_site_checks()


def header_site_checks():
    """Core's site of a header rejection comes from Core's own result: its marks, score and code. Every
    other combination is ambiguous (campaign_headers.core_site). Each side's score and code must be those
    of its site (section 6.1)."""
    import campaign_headers as ch
    mark = ('11' * 32,)

    def core(reason, dos, code, marks):
        record = dict(valid=False, failed_at=0, reject_reason=reason, dos=dos, reject_code=code)
        if marks is not None:
            record['marked_failed_child'] = list(marks)
        return record
    table = {('bad-prevblk', 10, 0, ()): 'bad-prevblk@3231', ('bad-prevblk', 100, 16, ()): 'bad-prevblk@3234',
             ('bad-prevblk', 100, 16, mark): 'bad-prevblk@3253', ('bad-prevblk', 10, 16, mark): 'bad-prevblk@3253',
             ('bad-prevblk', 10, 16, ()): ch.AMBIGUOUS, ('bad-prevblk', 100, 0, ()): ch.AMBIGUOUS,
             ('bad-prevblk', 50, 16, ()): ch.AMBIGUOUS, ('bad-prevblk', 10, 0, None): ch.AMBIGUOUS,
             ('duplicate', 0, 0, ()): 'duplicate@3220', ('bad-version(0x00000002)', 0, 17, ()): 'bad-version@3115',
             ('no-such-reason', 0, 0, ()): ch.AMBIGUOUS}
    for key, site in table.items():
        check(ch.core_site(core(*key)) == site, f'Core site of {key}: {ch.core_site(core(*key))}')
    check(ch.core_site(dict(valid=True)) is None, 'an accepted record names a site')
    lean = dict(valid=False, reject_reason='bad-prevblk', dos=100, reject_code=16, diagnostic=
                'DogeLib.Block.HeaderStepError.rejection (DogeLib.Block.HeaderRejection.failedAncestor [1])')
    agreed = ({'ok': dict(lean)}, {'ok': core('bad-prevblk', 100, 16, mark)})
    check(ch.text_fault(*agreed) is None, 'an agreed failed-ancestor rejection has a text fault')
    k7 = ({'ok': dict(lean)}, {'ok': core('bad-prevblk', 10, 16, mark)})
    check(ch.text_fault(*k7)[0] == 'core', f'the score 10 at line 3253: {ch.text_fault(*k7)}')
    other = ({'ok': dict(lean, diagnostic='DogeLib.Block.HeaderStepError.rejection '
                                         '(DogeLib.Block.HeaderRejection.prevBlockNotFound)')},
             {'ok': core('bad-prevblk', 100, 16, mark)})
    check(ch.text_fault(*other)[0] == 'lean', f'the oracle at line 3231 with the score 100: {ch.text_fault(*other)}')
    unnamed = ({'ok': dict(lean)}, {'ok': core('bad-prevblk', 100, 16, None)})
    check(ch.text_fault(*unnamed)[0] == 'core', 'a Core result without marks names a site')
    # Step 2 of the reducer on a header plan: the headers after the failure, then each earlier header that
    # no later header extends.
    plan = ch.hplan(ch.aux(headers=(371331, 371332, 371334)), [], None, 'reducer step')
    changes = [change for _, change in ch.step_headers(plan, 1)]
    check(changes == ['remove 1 headers after the failure'], f'header removals at position 1: {changes}')
    changes = [change for _, change in ch.step_headers(dict(plan, drop_headers=[1]), 1)]
    check(changes == ['remove header 0'], f'header removals after a removal: {changes}')
    check(ch.build(dict(plan, drop_headers=[2]))[0]['headers'] == ch.build(plan)[0]['headers'][:2], 'drop_headers')
    # The generator keeps each request in the documented domain, and refuses a nonce change of an AuxPoW header.
    for mutations in ([('flag', {'entry': 0, 'flag': 'failed_child'}), ('drop_top', None), ('drop_top', None)],
                      [('nonce', {'header': 0, 'delta': 1})], [('shift', -371330)]):
        seed = ch.aux(top=371336, headers=(371337,)) if mutations[0][0] == 'nonce' else ch.aux()
        if mutations[0][0] == 'flag':
            mutations = [('anchor', 5)] + mutations[1:]
        try:
            ch.build(ch.hplan(seed, mutations, None, ''))
            refused = mutations[0][0] == 'anchor'
        except ch.Skip:
            refused = True
        check(refused, f'the generator built {mutations}')
    check(cb.site_of('block.validate', 'bad-txns-fee-negative', None) == 'bad-txns-fee-negative@1454')


def payload_checks():
    """The generator keeps each seed's AuxPoW payload unchanged, and drops a block that does not."""
    plan = cb.plan(cb.made(371337), [], cb.ACCEPTED, txs='spends')
    data = bytes.fromhex(cb.build(plan)[0]['blocks_hex'][-1])
    seed = cb.Context(cb.made(371337))
    check(data[80:80 + len(seed.payload)] == seed.payload and len(seed.payload) > 0)
    for version in (0x00620002, 1):
        flipped = cb.plan(cb.made(371337), [('version', version)], cb.ACCEPTED)
        try:
            cb.build(flipped)
            check(False, 'a block without its seed\'s AuxPoW bit was emitted')
        except cb.PayloadChanged:
            pass
    stats = dict(cases=0)
    args = argparse.Namespace(seed=CI_SEED, cases=len(cb.directed_plans()) + 300, signer=SIGNER)
    left()
    _, stats = cb.make_cases(args, _deadline)
    check(stats['payload_changed'] > 0, 'the free mode never met the payload rule, so the count is not tested')


# ---------------------------------------------------------------------------
# Planted programs


def trigger_k8(request: dict) -> bool:
    """K8: a block of exactly 1,000,001 base bytes, in any operation."""
    blocks = request.get('blocks_hex') or ([request['block_hex']] if 'block_hex' in request else [])
    return any(len(b) == 2 * 1000001 for b in blocks)


def p2sh_spent(request: dict) -> bool:
    """A made block of block.validate that spends a supplied P2SH coin."""
    if request.get('op') != 'block.validate' or not request.get('blocks_hex'):
        return False
    scripts = {}
    for entry in request['coins']:
        for output in entry['outputs']:
            scripts[bytes.fromhex(entry['txid_hex']) + cb.le(output['n'], 4)] = bytes.fromhex(output['script_hex'])
    try:
        txs = cb.block_txs(bytes.fromhex(request['blocks_hex'][-1]))
    except Exception:   # a block that does not read spends nothing
        return False
    return any(len(s := scripts.get(point, b'')) == 23 and s[0] == 0xa9 and s[-1] == 0x87
               for _, inputs, _ in txs[1:] for point in inputs)


def candidate(request: dict):
    """The candidate of a block.validate request: its height, its transactions, and the coins before it, as
    outpoint -> (value, script, height, coinbase). None for another request or a block that does not read."""
    if request.get('op') != 'block.validate' or not request.get('blocks_hex') or len(request['blocks_hex']) != 1:
        return None
    chain = request.get('chain') or []
    if not chain:
        return None
    coins = {}
    for entry in request.get('coins', []):
        for output in entry['outputs']:
            coins[bytes.fromhex(entry['txid_hex']) + cb.le(output['n'], 4)] = (
                int(output['value']), bytes.fromhex(output['script_hex']), entry['height'], entry['coinbase'])
    try:
        _, raws = cb.split_block(bytes.fromhex(request['blocks_hex'][0]))
        txs = [cb.read_tx(raw, 0)[0] for raw in raws]
    except Exception:   # a block that does not read triggers nothing
        return None
    return chain[0]['height'] + 1, txs, coins


def trigger_k1(request: dict) -> bool:
    """K1: a coinbase that claims exactly one koinu above the subsidy and a fee that is not zero.

    The subsidy is that of src/dogecoin.cpp, lines 142 to 148, from height 145,000. The fees are those of
    the made transactions, from the supplied coins and the earlier outputs of the block."""
    found = candidate(request)
    if found is None or found[0] < 145000:
        return False
    height, txs, coins = found
    fees = 0
    for k, tx in enumerate(txs):
        if k:
            if any(prev not in coins for prev, _, _ in tx['ins']):
                return False
            fees += sum(coins[prev][0] for prev, _, _ in tx['ins']) - sum(v for v, _ in tx['outs'])
        for n, (value, script) in enumerate(tx['outs']):
            coins[tx['txid'] + cb.le(n, 4)] = (value, script, height, k == 0)
    return fees > 0 and sum(v for v, _ in txs[0]['outs']) == cb.subsidy(height) + fees + 1


def trigger_k2(request: dict) -> bool:
    """K2: a spend of a coinbase coin at depth 239, whose height is from 145,000, so its maturity is 240."""
    found = candidate(request)
    if found is None:
        return False
    height, txs, coins = found
    return any(prev in coins and coins[prev][3] and coins[prev][2] >= 145000 and height - coins[prev][2] == 239
               for tx in txs[1:] for prev, _, _ in tx['ins'])


def trigger_k3(request: dict) -> bool:
    """K3: the 20,001st signature operation of the block comes from a P2SH input.

    Core adds the legacy count of each transaction, then its P2SH count (GetTransactionSigOpCost,
    src/validation.cpp lines 504 to 521). The trigger is a total above 20,000 that the P2SH count reaches."""
    found = candidate(request)
    if found is None:
        return False
    height, txs, coins = found
    total = 0
    for k, tx in enumerate(txs):
        total += cb.legacy_sigops(tx)
        if total > 20000:
            return False
        if k:
            total += sum(cb.p2sh_sigops(script) for prev, script, _ in tx['ins']
                         if prev in coins and cb.is_p2sh(coins[prev][1]))
            if total > 20000:
                return True
        for n, (value, script) in enumerate(tx['outs']):
            coins[tx['txid'] + cb.le(n, 4)] = (value, script, height, k == 0)
    return False


def accepted(record: dict, lean: bool) -> dict:
    """A planted acceptance in the place of a rejected block record, in the form of an accepted one."""
    every = record['height'] % 1000 == 0
    out = dict(record, valid=True, reject_reason=None, dos=None, reject_code=None, changes_digest_hex='00' * 32,
               spent=0, created=0, set_digest_hex='00' * 32 if every else None, set_value='0' if every else None)
    if lean:
        out['diagnostic'] = None
    return out


DER_TEXT = 'non-mandatory-script-verify-flag (Non-canonical DER signature)'

# The sites of the class *Coins and inputs* (section 5.3).
COINS_AND_INPUTS = ('bad-txns-inputs-missingorspent', 'bad-txns-premature-spend-of-coinbase',
                    'bad-txns-inputvalues-outofrange', 'bad-txns-in-belowout')


def trigger_k5(request: dict, response: dict) -> bool:
    """K5: a rejected candidate of the class *Coins and inputs* in a block.validate result."""
    ok = response.get('ok') if request.get('op') == 'block.validate' else None
    return isinstance(ok, dict) and any(r['valid'] is False and (r['reject_reason'] or '').split(' (')[0] in COINS_AND_INPUTS
                                        for r in ok.get('blocks', []))


def trigger_k6(request: dict) -> bool:
    """K6: a real block, with both flags true, and a supplied coin under the ID of its second transaction."""
    if request.get('op') != 'block.validate' or 'coins' not in request or not request['check_pow']:
        return False
    ids = {e['txid_hex'] for e in request['coins']}
    for raw in request.get('blocks_hex', []):
        _, txs = cb.split_block(bytes.fromhex(raw))
        if len(txs) > 1 and cb.read_tx(txs[1], 0)[0]['txid'].hex() in ids:
            return True
    return False


def trigger_k7(request: dict, position: int | None) -> bool:
    """K7: the header at `position` has a predecessor in the index whose entry two below it, by the
    predecessor links of the index, is a member of the failed list."""
    import campaign_headers as ch
    if request.get('op') != ch.OP or type(position) is not int or not 0 <= position < len(request['headers']):
        return False
    index = {ch.display(bytes.fromhex(e['header_hex'])): e for e in request['index']}
    walk = ch.prev_display(bytes.fromhex(request['headers'][position]))
    for _ in range(2):
        entry = index.get(walk)
        if entry is None or entry['anchor'] or entry['height'] == 0:
            return False
        walk = ch.prev_display(bytes.fromhex(entry['header_hex']))
    return walk in index and walk in request['failed_blocks']


def plant_k7(request: dict, response: dict) -> dict:
    """K7 of section 10 on the Core side: report the score 10 for the rejection of a triggering header."""
    ok = response.get('ok')
    if (isinstance(ok, dict) and ok.get('valid') is False and ok.get('reject_reason') == 'bad-prevblk'
            and trigger_k7(request, ok.get('failed_at'))):
        ok['dos'] = 10
    return response


def plant_k5(response: dict) -> dict:
    """Report the digests of a set in which one spend of the rejected candidate took effect: one coin less."""
    ok = response['ok']
    ok['set_digest_hex'] = hashlib.sha256(bytes.fromhex(ok['set_digest_hex'])).hexdigest()
    ok['set_coins'] -= 1
    return response


def plant(mode: str, request: dict, response: dict) -> dict:
    """The response of a planted program of K1 to K4 (section 10)."""
    blocks = response.get('ok', {}).get('blocks') if isinstance(response.get('ok'), dict) else None
    if not blocks:
        return response
    last = blocks[-1]
    if mode in ('K1', 'K2', 'K3') and last['valid'] is False:
        if {'K1': trigger_k1, 'K2': trigger_k2, 'K3': trigger_k3}[mode](request):
            blocks[-1] = accepted(last, lean=mode == 'K2')
    if mode == 'K4' and last['reject_reason'] == DER_TEXT and last['height'] >= cb.BIP34_HEIGHT:
        blocks[-1] = dict(last, reject_reason='mandatory-script-verify-flag-failed (Non-canonical DER signature)',
                          dos=100, reject_code=16)
    return response


def wrap(mode: str, program: str, args: list[str]) -> int:
    if args:
        return subprocess.call([program, *args])
    requests = [json.loads(line) for line in sys.stdin]
    if mode == 'K8' and any(trigger_k8(r) for r in requests):
        sys.stderr.write('planted K8 exit\n')
        return 3
    if mode == 'batch-crash' and len({r['id'].split('-')[1] for r in requests if r['id'].startswith('rejection-')}) > 1:
        sys.stderr.write('planted batch-only exit\n')
        return 3
    run = subprocess.run([program], input=''.join(json.dumps(r) + '\n' for r in requests),
                         capture_output=True, text=True, check=True)
    for request, line in zip(requests, run.stdout.splitlines()):
        response = json.loads(line)
        if mode in ('K9', 'K9-adapter') and p2sh_spent(request) and 'ok' in response:
            error = (dict(kind='block_validate', reason='outside_model', index=len(request['blocks_hex']) - 1,
                          detail='DogeLib.Block.ValidateError.connect (DogeLib.Block.ConnectBlockError.scriptUnsupported '
                                 'DogeLib.Script.Unsupported.planted)')
                     if mode == 'K9' else dict(kind='block_validate', reason='not_linked',
                                               index=len(request['blocks_hex']) - 1))
            response = dict(id=response['id'], error=error)
        if mode in ('K1', 'K2', 'K3', 'K4'):
            response = plant(mode, request, response)
        if mode == 'K7':
            response = plant_k7(request, response)
        if mode == 'K5' and trigger_k5(request, response):
            response = plant_k5(response)
        if mode == 'K6' and trigger_k6(request) and 'ok' in response and response['ok']['blocks']:
            blocks = response['ok']['blocks']
            if blocks[-1]['valid'] is False:
                blocks[-1] = accepted(blocks[-1], lean=True)
        if mode == 'out-of-domain' and request.get('op') == 'block.validate' and 'ok' in response:
            # The planted oracle ends the range at the last block, and keeps the records before it.
            last = len(request['blocks_hex']) - 1
            response['ok']['out_of_domain_at'] = last
            response['ok']['blocks'] = response['ok']['blocks'][:last]
        print(json.dumps(response), flush=True)
    return 0


def wrapper(path: pathlib.Path, mode: str, program: str) -> str:
    command = [sys.executable, '-I', str(pathlib.Path(__file__).resolve()), '--wrap', mode, program]
    path.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
    path.chmod(0o755)
    return str(path)


# The self-test stops at the shared deadline of section 9.3, or after 600 seconds without one.
_deadline = None


def left() -> float:
    """The seconds left of the budget. The self-test fails when none are left."""
    global _deadline
    if _deadline is None:
        shared = cb.shared_remaining()
        _deadline = time.monotonic() + (600 if shared is None else shared)
    remaining = _deadline - time.monotonic()
    check(remaining > 0, 'the budget of section 9.3 expired')
    return remaining


SIGNER = None     # core-signer, set by main
# The mutants whose first saved failure the reducer reduces (stage 2, exit condition 5). CI reduces two:
# a Core verdict on made blocks (K1) and a Lean verdict through a state mutation (K6). The recorded gate
# `--reductions all` reduces all eight, which do not fit the ten minutes of section 9.3 with headroom.
# It includes K5, the only reduction with the twins of R3 and R4, and the costliest in time.
CI_REDUCTIONS = ('K1', 'K6')
ALL_REDUCTIONS = ('K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K8', 'K9')
REDUCTIONS = CI_REDUCTIONS


def options(output, oracle, harness, cases=None, twins=False):
    """The arguments of a run. The runs of the mutants of stage 1 measure detection, and skip the twins of
    R3 and R4, which the search itself runs on every case (section 9.3)."""
    return argparse.Namespace(campaign='rejection', seed=CI_SEED, cases=cases or len(cb.directed_plans()),
                              seconds=left(), timeout=120, batch_size=64, output=str(output),
                              oracle=oracle, harness=harness, signer=SIGNER, twins=twins, jobs=4)


def replay(record_path, oracle, harness) -> dict:
    """Replay a saved failure in this process, as `campaign.py replay` does for a block plan. Each child
    process stops at the budget, and its whole process group is killed (`campaign.run_captured`)."""
    record = json.loads(pathlib.Path(record_path).read_text())
    check(record['plan_kind'] in ('block', 'header'), record_path)
    left()
    try:
        reproduced, result = cb.replay(record, oracle, harness, deadline=_deadline)
    except cb.DeadlineExpired as error:
        check(False, f'the budget of section 9.3 expired: {error}')
    left()
    return {'reproduced': reproduced, 'result': result}


def made_case(request: dict, index: int) -> dict:
    request = dict(request, id=f'rejection-{index}-0')
    return {'plan': {'mode': 'free', 'op': 'block.validate', 'class': 'self-test', 'seed': None, 'mutations': [],
                     'expected': None}, 'requests': [request], 'case_index': index}


def exclusion_cases() -> dict[str, dict]:
    """Requests for each exclusion that pass its domain check, the two constructions of the review of
    PR 212 for the arithmetic domain, and a control."""
    from oracle_block_check import txout
    from oracle_block_validate import BIP34_HASH, Base, Coins, MAX_MONEY, coin_id, sha256d, spend
    out = {}
    # unsupported: Core skips BIP30 under the ancestor hash BIP34Hash (lines 1877 to 1879), and the oracle
    # returns outside_model for a repeated transaction ID outside a coinbase.
    b = Base(3464751)
    coins = Coins()
    point = coins.add(coin_id(1), 0, 1000)
    tx = spend([point], [txout(900)])
    coins.add(sha256d(tx), 3, 50)
    out['unsupported'] = b.request([b.block([b.coinbase(), tx])], coins, ancestor=BIP34_HASH)
    # refusal: a supplied amount above MAX_MONEY.
    b = Base(145000)
    coins = Coins()
    coins.add(coin_id(1), 0, MAX_MONEY + 1)
    out['refusal'] = b.request([b.block([b.coinbase()])], coins)
    # out-of-domain: ten coins of MAX_MONEY in one transaction leave the int64_t range in GetValueIn.
    coins = Coins()
    points = [coins.add(coin_id(n), 0, MAX_MONEY) for n in range(10)]
    out['value-in'] = b.request([b.block([b.coinbase(), spend(points, [txout(0)])])], coins)
    b = Base(600001)
    # out-of-domain: ten fees that sum to INT64_MAX - 1, each at most MAX_MONEY. The fees stay in the
    # range, and the reward nFees plus the subsidy of 10,000 coins leaves it (line 1996).
    coins = Coins()
    values = [MAX_MONEY] * 9 + [cb.INT64_MAX - 1 - 9 * MAX_MONEY]
    points = [coins.add(coin_id(n), 0, v) for n, v in enumerate(values)]
    out['reward'] = b.request([b.block([b.coinbase()] + [spend([p], [txout(0)]) for p in points])], coins)
    # Not out-of-domain: the first spend takes the first of ten coins of MAX_MONEY, and the next names all
    # ten. Core stops at HaveInputs (line 1944) before GetValueIn.
    coins = Coins()
    points = [coins.add(coin_id(n), 0, MAX_MONEY) for n in range(10)]
    out['spent-first'] = b.request([b.block([b.coinbase(), spend(points[:1], [txout(0)]), spend(points, [txout(0)])])],
                                   coins)
    # Not out-of-domain: the first candidate has ten spends of 1,000-koinu coins, each paying MAX_MONEY,
    # and Core rejects it at bad-txns-in-belowout (line 1448). The next candidate names their ten
    # outputs, which no accepted block created, so Core stops at HaveInputs (line 1944).
    coins = Coins()
    points = [coins.add(coin_id(n), 0, 1000) for n in range(10)]
    payers = [spend([p], [txout(MAX_MONEY)]) for p in points]
    outputs = [sha256d(tx) + cb.le(0, 4) for tx in payers]
    out['rejected-prefix'] = b.request([b.block([b.coinbase()] + payers),
                                        b.block([b.coinbase(tag=b'\x01'), spend(outputs, [txout(0)])])], coins)
    # Not out-of-domain: the genesis block, then a block at height 1 that spends the genesis coinbase
    # output and ten coins of MAX_MONEY. Core connects nothing of the genesis block (line 1821), so it
    # stops at HaveInputs (line 1944) before GetValueIn. `genesis-control` spends only the ten coins.
    out['genesis-output'], out['genesis-control'] = genesis_spends()
    # A control that every program accepts.
    b = Base(145000)
    out['control'] = b.request([b.block([b.coinbase()])])
    return out


def genesis_spends() -> tuple[dict, dict]:
    """The construction of the third review of PR 212, and its control without the genesis output."""
    from oracle_block_check import NULL_PREVOUT, compact_size, genesis_block, root_of, transaction, txin, txout
    from oracle_block_validate import Coins, MAX_MONEY, coin_id, request, sha256d, spend
    genesis = genesis_block()
    output = cb.read_tx(cb.split_block(genesis)[1][0], 0)[0]['txid'] + cb.le(0, 4)
    made = []
    for inputs in ([output], []):
        coins = Coins()
        points = [coins.add(coin_id(n), 0, MAX_MONEY) for n in range(10)]
        txs = [transaction([txin(NULL_PREVOUT, b'\x51\x51' + cb.le(1, 2))], [txout(0)]), spend(inputs + points, [txout(0)])]
        block = (cb.le(1, 4) + sha256d(genesis[:80]) + root_of(txs) + cb.le(cb.GENESIS_TIME + 60, 4)
                 + cb.le(cb.GENESIS_BITS, 4) + cb.le(0, 4) + compact_size(len(txs)) + b''.join(txs))
        made.append(request([genesis, block], [], coins))
    return made[0], made[1]


def sized_value_in(height: int, size: int) -> dict:
    """The block of `value-in` at `height`, with a coinbase output padded so that the serialization of
    line 2972, with the AuxPoW payload and the count of the transactions, has `size` bytes."""
    from oracle_block_check import one_push, txout
    from oracle_block_validate import Base, Coins, MAX_MONEY, coin_id, spend
    b = Base(height)
    coins = Coins()
    points = [coins.add(coin_id(n), 0, MAX_MONEY) for n in range(10)]
    payer = spend(points, [txout(0)])
    guess = size - len(b.block([b.coinbase(script=b'\x51'), payer])) - 8
    for n in range(guess - 16, guess + 16):
        block = b.block([b.coinbase(script=one_push(n)), payer])
        if len(block) == size:
            return b.request([block], coins)
    raise AssertionError(f'no padding gives {size} bytes')


def cases_of(requests: list[dict]) -> list[dict]:
    return [made_case(r, i) for i, r in enumerate(requests)]


def walk_checks():
    """The walk of ConnectBlock on the constructions, without either program."""
    from oracle_block_check import txout
    from oracle_block_validate import P2PK, Base, Coins, coin_id, spend
    requests = exclusion_cases()
    expected = {'value-in': True, 'reward': True, 'spent-first': False, 'control': False}
    for name, value in expected.items():
        got = cb.reaches_overflow(requests[name], 0)
        check(got is value, f'reaches_overflow({name}) is {got}, not {value}')
    # The walk does not evaluate a script other than OP_1, so a spend of a P2PK coin before a reward
    # overflow leaves the path unknown, and the case stays a candidate.
    b = Base(600001)
    coins = Coins()
    signed = coins.add(coin_id(50), 0, 1000, P2PK)
    req = copy.deepcopy(requests['reward'])
    _, txs = cb.split_block(bytes.fromhex(req['blocks_hex'][0]))
    req['coins'] += coins.json()
    req['blocks_hex'] = [b.block(txs[:1] + [spend([signed], [txout(0)])] + txs[1:]).hex()]
    check(cb.reaches_overflow(req, 0) is None, 'an unknown script gave a known path')
    # The size of line 2972 counts the AuxPoW payload and the count of the transactions. Height
    # 600,001 has no AuxPoW payload, and 371,337 has one.
    for height in (600001, 371337):
        at = sized_value_in(height, 1000000)
        over = sized_value_in(height, 1000001)
        header, _ = cb.split_block(bytes.fromhex(at['blocks_hex'][0]))
        check((len(header) > 80) == (height == 371337), f'the AuxPoW payload at {height}')
        check(cb.reaches_overflow(at, 0) is True, f'a block of 1,000,000 bytes at {height} gave no overflow')
        check(cb.reaches_overflow(over, 0) is None, f'a block of 1,000,001 bytes at {height} gave a known path')
    # A rejected block before the candidate changes nothing, so the walk does not apply it.
    check(cb.reaches_overflow(requests['rejected-prefix'], 1) is None, 'a prefix without acceptance gave a known path')
    check(cb.reaches_overflow(requests['rejected-prefix'], 1, prefix_accepted=True) is True,
          'the rejected-prefix construction does not test the prefix rule')
    # The genesis block adds no coin (line 1821): its output stays absent, and a spend of it stops at
    # HaveInputs. Without that input the same ten coins reach the sum, and the genesis block itself is
    # accepted without one.
    check(cb.reaches_overflow(requests['genesis-output'], 1, prefix_accepted=True) is False,
          'the walk added the genesis coinbase output')
    check(cb.reaches_overflow(requests['genesis-control'], 1, prefix_accepted=True) is True,
          'the genesis construction does not test the genesis rule')
    check(cb.reaches_overflow(requests['genesis-output'], 0) is False, 'the genesis block gave a sum')
    # A plan with a mutation of the header leaves the path unknown.
    check(cb.reaches_overflow(requests['reward'], 0, {'mutations': [{'op': 'time', 'value': None}]}) is None,
          'a header mutation gave a known path')


def unsupported_checks(oracle: str, harness: str):
    """The exclusion `unsupported` needs the documented error and a well-formed result of Core (section 6.3)."""
    import campaign
    case = cases_of([exclusion_cases()['unsupported']])[0]
    req = case['requests'][0]
    ours = campaign.execute(oracle, [req], min(120, left()))['responses'][0]
    core = campaign.execute(harness, [req], min(120, left()))['responses'][0]
    check(cb.classify(case, [ours], [core]) is not None and cb.classify(case, [ours], [core])[0] == 'unsupported',
          'the documented case is not unsupported')
    faults = {
        'an empty result of Core': (ours, {'id': core['id'], 'ok': {}}),
        'a result of Core without its records': (ours, {'id': core['id'], 'ok': dict(core['ok'], blocks=[])}),
        'a result of Core with another field': (ours, dict(core, extra=1)),
        'an oracle error of another kind': ({'id': ours['id'], 'error': dict(ours['error'], kind='read')}, core),
        'an oracle error with another field': ({'id': ours['id'], 'error': dict(ours['error'], extra=1)}, core),
        'an oracle error at another index': ({'id': ours['id'], 'error': dict(ours['error'], index=1)}, core),
        'an oracle error with another detail': ({'id': ours['id'], 'error': dict(ours['error'], detail='csv_active')}, core),
        'an oracle response with another id': (dict(ours, id='other'), core),
    }
    for name, (a, b) in faults.items():
        result = cb.classify(case, [a], [b])
        check(result is not None and result[0] == 'verdict', f'{name} gave {result}')


# Helper programs for the deadline tests. They answer JSON lines, and do no validation.
SLOW = """import json, os, sys, time
open(sys.argv[1], 'w').write(str(os.getpid()))
requests = [json.loads(line) for line in sys.stdin]
time.sleep(float(sys.argv[2]))
for r in requests:
    print(json.dumps({'id': r['id'], 'ok': {}}), flush=True)
"""


def helper(tmp: pathlib.Path, name: str, seconds: float) -> tuple[str, pathlib.Path]:
    """A program that writes its PID to a file, waits `seconds`, and answers each request."""
    pid_file = tmp / f'{name}.pid'
    script = tmp / f'{name}.py'
    script.write_text(SLOW)
    program = tmp / name
    program.write_text('#!/bin/sh\nexec ' + shlex.join([sys.executable, '-I', str(script), str(pid_file), str(seconds)])
                       + '\n')
    program.chmod(0o755)
    return str(program), pid_file


def alive(pid_file: pathlib.Path) -> bool:
    import os
    try:
        os.kill(int(pid_file.read_text()), 0)
    except ProcessLookupError:
        return False
    return True


def probe_record() -> dict:
    request = {'id': 'probe-0', 'op': 'block.validate', 'blocks_hex': []}
    return {'requests': [request], 'timeout': 120, 'class': 'verdict', 'failing_side': 'lean',
            'plan': {'inputs': [{'mode': 'free', 'op': 'block.validate', 'expected': None}]}}


def gone(pid_file: pathlib.Path) -> bool:
    """The helper is not running: it never wrote its PID, or its process has ended."""
    return not pid_file.exists() or not alive(pid_file)


def parallel_stop_checks(tmp: pathlib.Path):
    """The whole-set twins of R4 run as children of threads (stage 2). A recorded signal ends every
    active child at the next checkpoint of its thread, and no child starts after it, in any thread."""
    import campaign
    import concurrent.futures
    import signal
    hung = [helper(tmp, f'hung-twin-{i}', 30) for i in range(4)]
    stopped = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(campaign.execute, program, [{'id': 'x'}], 120) for program, _ in hung]
        limit = time.monotonic() + 10
        while not all(pid.exists() for _, pid in hung) and time.monotonic() < limit:
            time.sleep(0.05)
        check(all(pid.exists() for _, pid in hung), 'the four twin children did not start')
        children.record(signal.SIGTERM, None)
        for future in futures:
            try:
                future.result(timeout=10)
            except children.Stopped:
                stopped += 1
    check(stopped == 4, f'{stopped} of the four twins ended in the stop')
    check(all(gone(pid) for _, pid in hung), 'a twin child outlived the signal')
    late, late_pid = helper(tmp, 'late-twin', 0)
    try:
        campaign.execute(late, [{'id': 'x'}], 120)
        check(False, 'a child started after the signal')
    except children.Stopped:
        pass
    check(not late_pid.exists(), 'a child started after the signal')
    children.reset()


def deadline_checks(tmp: pathlib.Path):
    """Section 9.3: a replay child gets only the time left when it starts, no child starts after the
    deadline, and the backstop's signal ends the active child's process group. No check depends on the
    speed of the machine: a deadline that a check needs passed is already passed, and the bounds on a
    running child are 3 seconds against a child that would run 30 and a record timeout of 120."""
    # The oracle answers at once, and the harness would take 30 seconds. It gets only the time left.
    oracle, oracle_pid = helper(tmp, 'slow-oracle', 0)
    harness, harness_pid = helper(tmp, 'hung-harness', 30)
    started = time.monotonic()
    _, results = cb.replay(probe_record(), oracle, harness, deadline=started + 3)
    elapsed = time.monotonic() - started
    check(elapsed < 10, f'the replay took {elapsed:.2f} seconds of a budget of 3')
    check(results == [('timeout', 'core')], f'the hung harness gave {results}')
    check(gone(harness_pid), 'the hung harness outlived the deadline')
    oracle_pid.unlink()
    try:
        cb.replay(probe_record(), oracle, harness, deadline=time.monotonic())
        check(False, 'a replay started after the deadline')
    except cb.DeadlineExpired:
        pass
    check(not oracle_pid.exists(), 'a child started after the deadline')
    # The backstop: once the hung harness runs, SIGTERM, as `timeout` sends it, reaches the replay,
    # which must kill the harness before it exits with status 143.
    import signal
    fast, _ = helper(tmp, 'fast-oracle', 0)
    harness_pid.unlink(missing_ok=True)
    record = tmp / 'probe-record.json'
    record.write_text(json.dumps(probe_record()))
    probe = subprocess.Popen([sys.executable, '-I', str(pathlib.Path(__file__).resolve()), '--probe-replay', fast, harness,
                              str(record)])
    while not harness_pid.exists() and probe.poll() is None:
        check(left() > 0, 'the hung harness never started')
        time.sleep(0.05)
    time.sleep(0.2)     # the harness wrote its PID; let it reach its wait
    probe.send_signal(signal.SIGTERM)
    status = probe.wait(timeout=min(60, left()))
    check(status == 143, f'the backstop gave status {status}')
    # SIGKILL ends the process group asynchronously, so the dead harness can stay visible for a moment.
    limit = time.monotonic() + 5
    while harness_pid.exists() and alive(harness_pid) and time.monotonic() < limit:
        time.sleep(0.05)
    check(harness_pid.exists() and not alive(harness_pid), 'the hung harness outlived the backstop')
    signing_deadline_checks(tmp)


def signing_deadline_checks(tmp: pathlib.Path):
    """The signing child of `make_cases` keeps the same rule as a replay child (section 9.3)."""
    import os
    request = {'tx_hex': '00', 'input_index': 0, 'script_code_hex': '51', 'hash_type': 1, 'key_ids': [1]}
    signer, signer_pid = helper(tmp, 'hung-signer', 30)
    started = time.monotonic()
    try:
        cb.sign_all(signer, [request], deadline=started + 3)
        check(False, 'the hung signer gave signatures')
    except cb.DeadlineExpired:
        pass
    elapsed = time.monotonic() - started
    check(elapsed < 10, f'the signer took {elapsed:.2f} seconds of a budget of 3')
    check(gone(signer_pid), 'the hung signer outlived the deadline')
    signer_pid.unlink(missing_ok=True)
    try:
        cb.sign_all(signer, [request], deadline=time.monotonic())
        check(False, 'a signer started after the deadline')
    except cb.DeadlineExpired:
        pass
    check(not signer_pid.exists(), 'a signer started after the deadline')
    # Through the command: the shared deadline has passed when the command starts, so no signer starts
    # whatever the time to build the cases, and the command fails.
    run = subprocess.run(
        [sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'run', '--campaign', 'rejection', '--signer', signer,
         '--seed', str(CI_SEED), '--cases', '300', '--seconds', '600', '--output', str(tmp / 'signing-deadline'),
         signer, signer],
        env=dict(os.environ, **{cb.DEADLINE_ENV: str(time.time() - 1)}), stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE, text=True, timeout=min(120, left()))
    check(run.returncode == 1 and run.stderr.strip() == 'campaign: the deadline passed before the signer started',
          f'the command gave status {run.returncode} after its deadline: {run.stderr[-300:]}')
    check(not signer_pid.exists(), 'the command started a signer after the deadline')
    # The version queries of `run` keep the rule too.
    import campaign
    oracle, oracle_pid = helper(tmp, 'version-oracle', 30)
    try:
        campaign.metadata(oracle, oracle, 0.25, deadline=time.monotonic())
        check(False, 'a version query started after the deadline')
    except TimeoutError:
        pass
    check(not oracle_pid.exists(), 'a version query started after the deadline')


def probe_replay(oracle: str, harness: str, record: str) -> int:
    """Replay a record without a deadline, as the backstop test needs, inside the guard of `children`. A
    signal ends it with status 128 plus its number, as it ends campaign.py."""
    try:
        with children.guard():
            cb.replay(json.loads(pathlib.Path(record).read_text()), oracle, harness)
    except children.Stopped as error:
        return 128 + error.signum
    return 0


def exit_report():
    """A report of a run on the nine ranges that meets every exit condition, with its counts and stats."""
    from derive_states import HEIGHTS
    report = cb.new_report()
    for key in cb.REQUIRED_SITES:
        report['sites'][key]['directed_agreed'] = 1
    report['header_sites'] = dict.fromkeys(cb.HEADER_SITES, 1)
    for key in report['conditions']:
        report['conditions'][key] = 1
    for paths in report['paths'].values():
        for path in paths:
            paths[path] = 1
    ranges = list(HEIGHTS)
    seeds = [f'{n}@{h}' for n in ranges for h in HEIGHTS[n]]
    report['derived'] = dict.fromkeys(seeds, True)
    report['real_sites'] = {k: 1 for k, s in cb.SITES.items() if s[0] in cb.STAGE2_FUNCTIONS and k != cb.SIGOPS_1969}
    report['moved'] = {f'{n} {site}': True for n, site in cb.REQUIRED_MOVES}
    report['condition_4'] = [dict(agree_in_projection=True, lean_differs_in_set_fields=True, core_differs_in_set_fields=True)]
    report['validate_cases'] = 10
    for key in ('r4', 'r3', 'r5', 'controls'):
        report[key] = {'cases': 10 if key == 'r4' else 1, 'held': 10 if key == 'r4' else 1}
    stats = dict(derived_ranges=ranges, derived_seeds=seeds, sigops_1969_bound=dict.fromkeys(seeds, 5), twins=True)
    return report, dict.fromkeys(cb.CLASSES, 0), stats


def exit_checks():
    """Each exit condition of stage 2 requires its cases: removing each required class fails the gate,
    instead of passing on an empty count or an empty map."""
    def passes(change=None, completed=10):
        report, counts, stats = exit_report()
        if change:
            change(report, stats)
        cb.finish_report(report, counts, completed, stats)
        return report['exit']['pass']

    check(passes(), 'the complete report does not pass')
    faults = {'no completed case': (None, 0),
              'no R5 case': (lambda r, s: r.update(r5={'cases': 0, 'held': 0}), 10),
              'R3 with the controls alone': (lambda r, s: r.update(r3={'cases': 0, 'held': 0}), 10),
              'a failed R3 case': (lambda r, s: r.update(r3={'cases': 1, 'held': 0}), 10),
              'R4 on fewer cases than block.validate': (lambda r, s: r.update(r4={'cases': 9, 'held': 9}), 10),
              'no block.validate case': (lambda r, s: r.update(validate_cases=0, r4={'cases': 0, 'held': 0}), 10),
              'no case of exit condition 4': (lambda r, s: r.update(condition_4=[]), 10),
              'a seed without its bound of signature operations':
                  (lambda r, s: s['sigops_1969_bound'].pop('H@5049002'), 10),
              'a bound of 20,001 signature operations':
                  (lambda r, s: s['sigops_1969_bound'].update({'H@5049002': 20001}), 10)}
    for n, site in cb.REQUIRED_MOVES:
        faults[f'no move of {n} to {site}'] = (lambda r, s, key=f'{n} {site}': r['moved'].pop(key), 10)
    for seed in exit_report()[2]['derived_seeds']:
        faults[f'no control of {seed}'] = (lambda r, s, key=seed: r['derived'].pop(key), 10)
    for site in exit_report()[0]['real_sites']:
        faults[f'no real-block case of {site}'] = (lambda r, s, key=site: r['real_sites'].pop(key), 10)
    for site in cb.HEADER_SITES:
        faults[f'no directed block.header_sequence case of {site}'] = (
            lambda r, s, key=site: r['header_sites'].pop(key), 10)
        faults[f'no agreed directed case of {site}'] = (
            lambda r, s, key=site: r['sites'][key].update(directed_agreed=0), 10)
    for op, paths in cb.INVENTORY.items():
        for path in paths:
            faults[f'no case of the path {op} {path}'] = (lambda r, s, op=op, path=path: r['paths'][op].update({path: 0}), 10)
    for name, (change, completed) in faults.items():
        check(not passes(change, completed), f'the gate passes with {name}')
    return len(faults)


def kept_trigger(mode: str, record: dict) -> bool:
    """The trigger of a mutant on the requests of a saved failure, or on its responses for K4 and K5."""
    requests = record['requests']
    responses = {side: run.get('responses', []) for side, run in record['responses'].items()}
    if mode in ('K1', 'K2', 'K3'):
        return any({'K1': trigger_k1, 'K2': trigger_k2, 'K3': trigger_k3}[mode](r) for r in requests)
    if mode == 'K4':
        return any(b.get('reject_reason') == DER_TEXT for x in responses['core'] for b in (x.get('ok') or {}).get('blocks', []))
    if mode == 'K5':
        return any(trigger_k5(r, x) for r, x in zip(requests, responses['core']))
    if mode == 'K6':
        return any(trigger_k6(r) for r in requests)
    if mode == 'K8':
        return any(trigger_k8(r) for r in requests)
    if mode == 'K7':
        return any(trigger_k7(r, (x.get('ok') or {}).get('failed_at')) for r, x in zip(requests, responses['core']))
    return any(p2sh_spent(r) for r in requests)


def reduction_check(mode: str, path: str, lean: str, core: str, oracle: str, harness: str) -> str:
    """Exit condition 5 of stage 2: the reducer keeps the trigger of the mutant, and a `minimal` output
    replays with the planted program and not without it."""
    import campaign_reduce_blocks as reduce
    left()
    try:
        target, result = reduce.reduce_failure(path, lean, core, SIGNER, limit=300, deadline=_deadline)
    except cb.DeadlineExpired as error:
        check(False, f'the budget of section 9.3 expired: {error}')
    label = result['reduction']['label']
    check(kept_trigger(mode, result), f'{mode}: the reduced failure lost its trigger')
    if label == 'minimal':
        check(replay(target, lean, core)['reproduced'] is True, f'{mode}: the minimal output does not replay')
        check(replay(target, oracle, harness)['reproduced'] is False, f'{mode}: the minimal output reproduces without the fault')
    plan = result['plan']['inputs'][0]
    return (f"{label} after {result['reduction']['candidates']} candidates in {result['reduction']['runs']} runs, "
            f"{len(result['reduction']['steps'])} changes, {len(plan['mutations'])} mutations left")


def header_cases() -> list[dict]:
    """The directed header cases of the CI seed, built as `make_cases` builds them."""
    cases = []
    for p in cb.directed_plans():
        if p['op'] == 'block.header_sequence':
            requests = cb.build(p)
            cb.check_plan(p, requests)
            cases.append({'plan': p, 'requests': requests})
    for i, case in enumerate(cases):
        case['case_index'] = i
        case['requests'][0]['id'] = f'rejection-{i}-0'
    return cases


def k7_checks(tmp: pathlib.Path, oracle: str, harness: str):
    """Stage 3, exit condition 3: the search detects K7 on the directed header cases, each saved failure
    keeps its trigger and replays with the planted program and not without it, and the reducer keeps
    the trigger of the first."""
    cases = header_cases()
    triggered = [c for c in cases if c['plan']['expected'] and c['plan']['expected']['site'] == 'bad-prevblk@3253'
                 and trigger_k7(c['requests'][0], c['plan']['expected']['position'])]
    check(triggered, 'no directed header case meets the trigger of K7')
    core = wrapper(tmp / 'K7-core', 'K7', harness)
    summary = cb.run(options(tmp / 'K7', oracle, core, len(cases)), copy.deepcopy(cases))
    counts = summary['counts']
    check(summary['completed'] == len(cases) and not summary['exhausted'], summary['completed'])
    check(counts['verdict'] == len(triggered), f'K7: {counts["verdict"]} verdicts for {len(triggered)} triggered cases')
    check(sum(counts[k] for k in cb.CANDIDATES) == counts['verdict'] and not any(counts[k] for k in cb.EXCLUSIONS), counts)
    saved = [(p, json.loads(pathlib.Path(p).read_text())) for p in summary['saved']]
    check(all(r['failing_side'] == 'core' and r['plan_kind'] == 'header' and kept_trigger('K7', r) for _, r in saved),
          'K7: a saved failure has another side or kind, or lost its trigger')
    for path, _ in saved:
        check(replay(path, oracle, core)['reproduced'] is True, f'K7 saved failure did not replay: {path}')
    check(replay(saved[0][0], oracle, harness)['reproduced'] is False, 'K7 reproduces without the planted fault')
    first = min(saved, key=lambda item: item[1]['case_index'])
    print(f"ok K7: {counts['verdict']} verdict candidates on the core side, first at header case {first[1]['case_index']}, "
          'each replays with the planted program and not without it')
    print('ok K7 reduction: ' + reduction_check('K7', first[0], oracle, core, oracle, harness))


def reducer_checks(tmp: pathlib.Path, oracle: str, harness: str):
    """The reducer's failure condition: the reached site, one case, and both flags apart (section 7)."""
    import campaign_reduce_blocks as reduce
    plan = copy.deepcopy(cb.directed_plans()[0])

    def record(lean_diagnostic, prop='R1', inputs=None):
        block = dict(valid=False, reject_reason='bad-blk-sigops', dos=100, reject_code=16)
        return dict(property=prop, **{'class': 'verdict'}, failing_side='core', seed=CI_SEED, timeout=60,
                    plan=dict(inputs=inputs or [dict(plan, op='block.validate')]),
                    responses=dict(lean=dict(responses=[{'ok': {'blocks': [dict(block, diagnostic=lean_diagnostic)]}}]),
                                   core=dict(responses=[{'ok': {'blocks': [dict(block, valid=True)]}}])))
    # Only the site differs: the oracle's path puts the count in ConnectBlock (line 1969) or in CheckBlock
    # (line 2994), with one reason, score and code.
    connect = record('DogeLib.Block.ValidateError.connect DogeLib.Block.ConnectBlockError.sigops')
    check_block = record('DogeLib.Block.ValidateError.check DogeLib.Block.CheckBlockError.sigops')
    check(reduce.reached(connect)[0][2] == 'bad-blk-sigops@1969'
          and reduce.reached(check_block)[0][2] == 'bad-blk-sigops@2994', 'the sites of the two sigops counts')
    reducer = reduce.Reducer(connect, oracle, harness, SIGNER, tmp, 10)
    check(reducer.keeps(connect) and not reducer.keeps(check_block), 'a candidate at another site keeps the failure')
    # The oracle accepts and Core alone rejects with `bad-blk-sigops`: Core's reason does not name its
    # site, and the oracle's missing path is no evidence of it, so the reducer refuses the failure.
    core_only = dict(connect, failing_side='lean', responses=dict(
        lean=dict(responses=[{'ok': {'blocks': [dict(valid=True)]}}]),
        core=dict(responses=[{'ok': {'blocks': [dict(valid=False, reject_reason='bad-blk-sigops', dos=100,
                                                      reject_code=16)]}}])))
    check(reduce.reached(core_only)[0][4] == reduce.AMBIGUOUS, f'Core-only sigops site: {reduce.reached(core_only)}')
    try:
        reduce.Reducer(core_only, oracle, harness, SIGNER, tmp, 10)
        check(False, "the reducer took a failure whose Core site is ambiguous")
    except reduce.Ambiguous:
        pass
    check(all(reduce.core_site('block.validate', {'reject_reason': reason}) == reduce.AMBIGUOUS
              for reason in ('bad-blk-sigops', 'bad-prevblk', 'bad-txns-nonfinal')), 'a reason of several sites')
    check(reduce.core_site('block.validate', {'reject_reason': 'bad-txns-BIP30'}) == 'bad-txns-BIP30@1886',
          'a reason of one site')
    # A header failure whose Core result does not name its site among the three of `bad-prevblk` is refused.
    hplan = next(p for p in cb.directed_plans() if p['op'] == 'block.header_sequence')
    unnamed = dict(property='R1', **{'class': 'verdict'}, failing_side='core', seed=CI_SEED, timeout=60,
                   plan=dict(inputs=[hplan]),
                   responses=dict(lean=dict(responses=[{'ok': dict(valid=True)}]),
                                  core=dict(responses=[{'ok': dict(valid=False, failed_at=0, reject_reason='bad-prevblk',
                                                                   dos=10, reject_code=16, marked_failed_child=[])}])))
    check(reduce.reached(unnamed)[0][4] == reduce.AMBIGUOUS, f'ambiguous header site: {reduce.reached(unnamed)}')
    try:
        reduce.Reducer(unnamed, oracle, harness, SIGNER, tmp, 10)
        check(False, 'the reducer took a header failure whose Core site is ambiguous')
    except reduce.Ambiguous:
        pass
    # A record of two plans holds no single candidate's failure, and the reducer refuses it as a target.
    pair = record(None, inputs=[plan, plan])
    check(not reducer.keeps(pair), 'a record of two plans keeps the failure')
    try:
        reduce.Reducer(pair, oracle, harness, SIGNER, tmp, 10)
        check(False, 'the reducer took a record of two plans as its target')
    except ValueError:
        pass
    # A planted crash of the harness on any batch of two cases. The search saves the batch, with both
    # plans, and each candidate alone passes, so the reducer attributes the failure to neither.
    crash = wrapper(tmp / 'batch-crash-core', 'batch-crash', harness)
    target = dict(property='R1', **{'class': 'crash'}, failing_side='core', seed=CI_SEED, timeout=60,
                  plan=dict(inputs=[plan]), responses={})
    batch = reduce.Reducer(target, oracle, crash, SIGNER, tmp / 'batch', 10, _deadline)
    plans = [copy.deepcopy(p) for p in cb.directed_plans()[:2]]
    found = batch.evaluate(plans)
    saved = [json.loads(pathlib.Path(p).read_text()) for p in pathlib.Path(tmp / 'batch').glob('run-*/*/failures/*.json')]
    check(any(len(x['plan']['inputs']) == 2 and x['class'] == 'crash' for x in saved), 'the batch-only crash was not saved')
    check(found == [None, None], 'the reducer attributed a batch-only crash to a candidate')
    # A failure that needs the Merkle check but not proof of work: both flags are candidates of the plan.
    tried = []

    class Flags(reduce.Reducer):
        def evaluate(self, plans):
            tried.extend(dict(p.get('flags', {})) for p in plans)
            return [(None, None) if p.get('flags', {}).get('check_merkle_root') is not False else None for p in plans]
    steps = dict(reduce.STEP_FUNCTIONS)
    calls = {name: 0 for name in reduce.STEPS}

    def counted(name, function):
        def step(p):
            calls[name] += 1
            yield from (function(p) if name == 'flags' else ())
        return step
    try:
        reduce.STEP_FUNCTIONS.update({name: counted(name, f) for name, f in steps.items()})
        reduced, _, trace, label = Flags(connect, oracle, harness, SIGNER, tmp, 10).run(dict(plan, flags={}))
    finally:
        reduce.STEP_FUNCTIONS.update(steps)
    check(reduced['flags'] == {'check_pow': False} and label == 'minimal', f'flags: {reduced.get("flags")}, {label}')
    check({'check_merkle_root': False} in tried and {'check_pow': False} in tried, f'flags tried: {tried}')
    # `minimal` follows a pass after the last change in which each step was asked for candidates.
    check(all(n >= 2 for n in calls.values()), f'a step was not tried after the last change: {calls}')


def state_checks(st):
    """The whole-set twin of a derived seed: an edit of the snapshot keeps a set in order, with the coins
    that the edit adds or removes, and the restricted coins of the real block are entries of the snapshot."""
    import campaign_states as cs
    from oracle_block_validate import snapshot_summary
    base = snapshot_summary(st.data)
    check(st.whole({}) == st.data, 'an empty edit changes the snapshot')
    first, last = st.txids[0], st.txids[-1]
    removed = st.whole({first: None, last: None})
    added_id = bytes(31) + b'\x01'
    added = st.whole({added_id: {'txid_hex': added_id.hex(), 'coinbase': False, 'height': 1,
                                 'outputs': [{'n': 0, 'value': '5', 'script_hex': '51'}]}})
    n_first, n_last = (len(st.entry(x)['outputs']) for x in (first, last))
    check(snapshot_summary(removed)[1] == base[1] - n_first - n_last, 'a removal of the first and last entries')
    check(snapshot_summary(added)[1] == base[1] + 1 and added.startswith(cs.records_of(st.entry(added_id) or {
        'txid_hex': added_id.hex(), 'coinbase': False, 'height': 1, 'outputs': [{'n': 0, 'value': '5', 'script_hex': '51'}]})),
          'an insertion before the first entry')
    sd = cs.StateDraft(st)
    coins = sd.coins_for([st.block])
    check(coins and all(st.entry(bytes.fromhex(e['txid_hex'])) == e for e in coins), 'restricted coins of the snapshot')


def stage2_checks(tmp: pathlib.Path, oracle: str, harness: str, corpus: pathlib.Path):
    """K5 and K6 of section 10, on the derived state of the short range (stage 2, exit condition 5 in part)."""
    import campaign_states as cs
    opts = options(tmp / 'stage2', oracle, harness, twins=True)
    opts.ranges, opts.corpus, opts.derived = ['short'], str(corpus), str(tmp / 'derived')
    stats = {}
    try:
        directed, _ = cb.derived_cases(opts, stats, _deadline)
    except cb.DeadlineExpired as error:
        check(False, f'the budget of section 9.3 expired: {error}')
    state_checks(cs.state('short', 10000))
    print('ok states: an edit of the snapshot keeps a set in order, and the restricted coins are its entries')
    plans = {'K5': [p for p in directed if p.get('then_real')],
             'K6': [p for p in directed if [m['op'] for m in p['mutations']] == ['coin_bip30']
                    and p['mutations'][0]['value'] == {'tx': 1}]}
    for mode, side, expected in (('K5', 'core', 'digest'), ('K6', 'lean', 'verdict')):
        check(plans[mode], f'{mode}: no directed case of its trigger')
        cases = []
        for i, p in enumerate(plans[mode]):
            requests = cb.build(p)
            for j, r in enumerate(requests):
                r['id'] = f'rejection-{i}-{j}'
            cases.append({'plan': p, 'requests': requests, 'case_index': i})
        lean, core = oracle, harness
        if side == 'core':
            core = wrapper(tmp / f'{mode}-core', mode, harness)
        else:
            lean = wrapper(tmp / f'{mode}-lean', mode, oracle)
        run_opts = options(tmp / mode, lean, core, len(cases), twins=True)
        summary = cb.run(run_opts, cases)
        counts = summary['counts']
        check(counts[expected] == len(cases) and summary['failures'] == len(cases), f'{mode}: {counts}')
        records = [(path, json.loads(pathlib.Path(path).read_text())) for path in summary['saved']]
        check(all(r['class'] == expected and r['failing_side'] == side for _, r in records),
              f'{mode}: class or side {[(r["class"], r["failing_side"]) for _, r in records]}')
        if mode == 'K6':
            check(all(any(trigger_k6(q) for q in r['requests']) for _, r in records), 'K6: a saved failure lost its trigger')
        for path, _ in records:
            check(replay(path, lean, core)['reproduced'] is True, f'{mode} saved failure did not replay: {path}')
        check(replay(records[0][0], oracle, harness)['reproduced'] is False, f'{mode} reproduces without the planted fault')
        if mode in REDUCTIONS:
            print(f'ok {mode} reduction: ' + reduction_check(mode, records[0][0], lean, core, oracle, harness))
        print(f'ok {mode}: {counts[expected]} {expected} candidates on the {side} side, each replays with the planted '
              'program and not without it')


def twin_checks():
    """The twin of R4 on a made case keeps every coin when the Python reader cannot read a block of it.
    A transaction without inputs and with one output starts with the bytes 0 and 1, the marker and the
    flag of a witness transaction, so `split_block` fails its test that the reading gives the block again.
    A free plan of a fresh seed built such a block, and the run ended in the twin."""
    from oracle_block_check import transaction, txout
    from oracle_block_validate import Base, Coins, coin_id
    b = Base(600001)
    coins = Coins()
    for n in range(2):
        coins.add(coin_id(n), 0, 1000)
    raw = b.block([b.coinbase(script=b'\x51'), transaction([], [txout(0)])])
    try:
        cb.split_block(raw)
        tripped = False
    except AssertionError:
        tripped = True
    check(tripped, 'the construction no longer trips the reading test of split_block')
    req = dict(b.request([raw], coins), id='twin-0')
    plan = {'op': 'block.validate', 'seed': {'kind': 'made', 'height': 600001}}
    twins = cb.twins_of({'plan': plan, 'requests': [req]}, ROOT / 'build/campaign')
    check([k for k, _ in twins] == ['r4'], f'twins {[k for k, _ in twins]}')
    check(twins[0][1]['coins'] == req['coins'] and len(req['coins']) == 2,
          'the twin of a block that does not read lost a coin')


def header_nonce_checks():
    """The plan check of a changed nonce reads the header that the nonce mutation changed, and gives
    each compact target Core's result. A free header plan of a fresh seed changed the nonce of header 0 of
    the regtest case `limit-plus-one` and then reversed the headers. The old check read position 0 of the
    request, the unchanged header with bits 0x20800000, and its target helper failed an assertion, so the
    generation ended before any case ran."""
    import campaign_headers as ch
    from oracle_block_check import core_pow_fails, pure_header

    def plan(case, mutations):
        return {'mode': 'free', 'class': ['Header fields', 'Header index'], 'op': ch.OP,
                'seed': {'case': case, 'kind': 'regtest'}, 'mutations': mutations, 'expected': None, 'rule': None}

    p = plan('limit-plus-one', [{'op': 'nonce', 'value': {'delta': 1, 'header': 0}}, {'op': 'reverse', 'value': None}])
    requests = ch.build(p)
    headers = requests[0]['headers']
    changed = ch.changed_nonces(p)
    check([headers.index(h) for h in changed] == [1], f'the changed header is at {[headers.index(h) for h in changed]}')
    try:
        ch.check_plan(p, requests)
    except ch.Skip:
        pass
    except AssertionError as error:
        check(False, f'the plan check of limit-plus-one fails an assertion: {error!r}')
    # The nonce of the header with bits 0x20800000 itself: its zero target fails line 124 whatever the nonce,
    # so the plan check keeps the plan.
    p = plan('limit-plus-one', [{'op': 'reverse', 'value': None}, {'op': 'nonce', 'value': {'delta': 1, 'header': 0}}])
    requests = ch.build(p)
    changed = ch.changed_nonces(p)
    check(len(changed) == 1 and bytes.fromhex(changed[0])[72:76] == bytes.fromhex('00008020'),
          'the nonce of the header with bits 0x20800000 did not change')
    try:
        ch.check_plan(p, requests)
    except ch.Skip:
        check(False, 'the plan check drops a header whose compact target is zero')
    except AssertionError as error:
        check(False, f'the plan check of a zero target fails an assertion: {error!r}')
    # Each compact target that line 124 of src/pow.cpp refuses fails whatever the nonce, and a valid one
    # compares the digest. 0x1e0fffff is the compact form of the mainnet powLimit, and 0x207fffff of regtest.
    for bits, network, fails in ((0x20800000, 'regtest', True), (0x04923456, 'mainnet', True),
                                 (0x00000000, 'mainnet', True), (0x23000100, 'regtest', True),
                                 (0x22010000, 'regtest', True), (0x1e100000, 'mainnet', True),
                                 (0x207fffff, 'mainnet', True)):
        for nonce in range(3):
            got = core_pow_fails(pure_header(bytes(32), bits=bits, nonce=nonce), network)
            check(got is fails, f'bits {bits:#010x} on {network}, nonce {nonce}: {got}')
    valid = [core_pow_fails(pure_header(bytes(32), bits=0x207fffff, nonce=n), 'regtest') for n in range(32)]
    check(True in valid and False in valid, 'the regtest limit gives no digest on each side of its target')
    # A changed header that fails, behind an unchanged one that passes: the old check read position 0 and
    # dropped the plan. Find such a delta among the first ones, so the case is deterministic.
    found = False
    for delta in range(1, 40):
        p = plan('duplicate-in-call', [{'op': 'nonce', 'value': {'delta': delta, 'header': 0}},
                                       {'op': 'reverse', 'value': None}])
        try:
            requests = ch.build(p)
        except ch.Skip:
            continue
        first = bytes.fromhex(requests[0]['headers'][0])[:80]
        changed = ch.changed_nonces(p)
        if len(changed) != 1 or core_pow_fails(first, 'regtest'):
            continue
        if core_pow_fails(bytes.fromhex(changed[0])[:80], 'regtest'):
            found = True
            try:
                ch.check_plan(p, requests)
            except ch.Skip:
                check(False, f'delta {delta}: the plan check drops a changed header that fails its target')
            break
    check(found, 'no delta gives a failing changed header behind a passing one')



def bip30_coin_checks():
    """A plan that names two positions of one transaction for BIP30 sends one coin entry for its ID. The
    `coins` argument refuses a repeated ID as a request error (docs/oracle.md). A free plan of a fresh seed
    repeated the tail of the block with `dup_tail`, then named both copies with `bip30`. The generator
    added one entry for each position, and both programs refused the request."""
    from collections import Counter
    p = {'mode': 'free', 'class': ['BIP30 and BIP34', 'Block structure and order', 'Transaction form'],
         'op': 'block.validate', 'seed': {'kind': 'made', 'height': 600000}, 'txs': 'spends',
         'mutations': [{'op': 'dup_tail', 'value': None}, {'op': 'cb_script_len', 'value': 100},
                       {'op': 'bip30', 'value': 2}, {'op': 'bip30', 'value': 3}], 'expected': None, 'rule': None}
    d = cb.apply(p)
    named = {cb.spec_txid(d.txs[i], d.ctx.height).hex() for i in (2, 3)}
    check(len(named) == 1, 'positions 2 and 3 no longer hold one transaction')
    coins = cb.build(p)[0]['coins']
    counts = Counter(e['txid_hex'] for e in coins)
    check(max(counts.values()) == 1, f'a coin ID repeats: {sorted(n for n in counts.values() if n > 1)}')
    check(named <= set(counts), 'the transaction that BIP30 names has no supplied coin')

def main():
    if len(sys.argv) >= 4 and sys.argv[1] == '--wrap':
        return wrap(sys.argv[2], sys.argv[3], sys.argv[4:])
    if len(sys.argv) == 5 and sys.argv[1] == '--probe-replay':
        return probe_replay(*sys.argv[2:])
    with children.guard():
        return checks()


def checks():
    """The checks of the self-test, inside the guard of `children`."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('oracle')
    parser.add_argument('harness')
    parser.add_argument('signer')
    parser.add_argument('--corpus', default=str(ROOT / 'build/conformance'),
                        help='the ranges of scripts/conformance.py fetch; K5 and K6 use the short range')
    parser.add_argument('--reductions', choices=('ci', 'all'), default='ci',
                        help='reduce the failures of K1 and K6 (ci), or of all eight mutants (all)')
    args = parser.parse_args()
    global SIGNER, REDUCTIONS
    REDUCTIONS = ALL_REDUCTIONS if args.reductions == 'all' else CI_REDUCTIONS
    SIGNER = str(pathlib.Path(args.signer).resolve())
    oracle = str(pathlib.Path(args.oracle).resolve())
    harness = str(pathlib.Path(args.harness).resolve())
    for line in inventory_check():
        print('ok inventory:', line)
    path_checks()
    print('ok paths: diagnostics give their constructor paths and sites')
    payload_checks()
    print(f'ok exit: each of {exit_checks()} removals of a required class or path fails the gate')
    print('ok payload: each emitted block keeps its seed\'s AuxPoW payload, and a changed one is dropped and counted')
    walk_checks()
    print('ok walk: the sums of GetValueIn and of the reward leave int64_t, a spent coin and the genesis output stop the walk, and an '
          'unknown script or header leaves the path unknown')
    twin_checks()
    print('ok twins: a block that the Python reader cannot read keeps every coin in the twin of R4')
    header_nonce_checks()
    print('ok header nonce: the plan check reads the changed header and gives each compact target Core\'s result')
    bip30_coin_checks()
    print('ok BIP30 coins: two positions that hold one transaction give one supplied coin entry')
    unsupported_checks(oracle, harness)
    print('ok unsupported: a malformed result of Core and an undocumented oracle error are verdict candidates')
    base = ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='rejection-selftest-', dir=base) as tmp:
        tmp = pathlib.Path(tmp)
        deadline_checks(tmp)
        parallel_stop_checks(tmp)
        print('ok deadline: a replay or signing child gets the time left, none starts after the deadline, and '
              'the backstop kills the active child, and every child of the parallel twins, and no child starts after it')
        # The exclusions, each with a request that passes its domain check.
        requests = exclusion_cases()
        names = ('unsupported', 'refusal', 'value-in', 'reward', 'control')
        summary = cb.run(options(tmp / 'exclusions', oracle, harness, len(names)),
                         cases_of([copy.deepcopy(requests[n]) for n in names]))
        counts = summary['counts']
        check(counts['unsupported'] == 1 and counts['refusal'] == 1 and counts['out-of-domain'] == 2
              and counts['pass_count'] == 1 and summary['failures'] == 0, summary['counts'])
        check(all(len(v) >= 1 for v in summary['report']['outcomes']['samples'].values()), 'an exclusion has no sample')
        flags = summary['report']['flags']
        check(sum(n for by in flags.values() for n in by.values()) == summary['completed'] and set(flags) == {'block.validate'}
              and set(flags['block.validate']) <= {'check_pow false, check_merkle_root true', 'check_pow true, check_merkle_root true',
                                                   'check_pow false, check_merkle_root false', 'check_pow true, check_merkle_root false'},
              f'the flag counts {flags} do not count each case once')
        print('ok exclusions: unsupported, refusal and out-of-domain pass their domain checks and keep a sample')
        # An out_of_domain_at where Core reaches no sum outside the int64_t range fails its domain check:
        # on the control, where Core stops at HaveInputs before the sum of ten coins, and after a
        # rejected block whose outputs never exist, and on a spend of the genesis output, which Core never adds.
        planted = wrapper(tmp / 'ood-lean', 'out-of-domain', oracle)
        names = ('control', 'spent-first', 'rejected-prefix', 'genesis-output')
        summary = cb.run(options(tmp / 'ood', planted, harness, len(names)),
                         cases_of([copy.deepcopy(requests[n]) for n in names]))
        check(summary['counts']['verdict'] == len(names) and summary['counts']['out-of-domain'] == 0, summary['counts'])
        print('ok out-of-domain: a range end where Core reaches no sum outside int64_t is a verdict candidate')
        # The mutants on the directed cases of the CI seed.
        directed = len(cb.directed_plans())
        mutants = (('K1', 'core', 'verdict'), ('K2', 'lean', 'verdict'), ('K3', 'core', 'verdict'),
                   ('K4', 'lean', 'verdict'), ('K8', 'core', 'crash'), ('K9', 'lean', 'verdict'),
                   ('K9-adapter', 'lean', 'verdict'))
        triggers = {'K1': trigger_k1, 'K2': trigger_k2, 'K3': trigger_k3}
        for mode, side, expected in mutants:
            lean, core = oracle, harness
            if side == 'core':
                core = wrapper(tmp / f'{mode}-core', mode, harness)
            else:
                lean = wrapper(tmp / f'{mode}-lean', mode, oracle)
            summary = cb.run(options(tmp / mode, lean, core))
            counts = summary['counts']
            check(summary['completed'] == directed and not summary['exhausted'], summary['completed'])
            check(counts[expected] > 0, f'{mode} was not detected: {counts}')
            check(not any(counts[k] for k in cb.EXCLUSIONS), f'{mode} gave an exclusion: {counts}')
            check(sum(counts[k] for k in cb.CANDIDATES) == counts[expected], counts)
            saved = [(p, json.loads(pathlib.Path(p).read_text())) for p in summary['saved']]
            saved = [(p, r) for p, r in saved if r['class'] == expected]
            records = [r for _, r in saved]
            check(all(r['failing_side'] == side and r['plan_kind'] == 'block' for r in records), 'wrong failing side')
            first = min(r['case_index'] for r in records)
            if mode in triggers:
                check(all(any(triggers[mode](q) for q in r['requests']) for r in records),
                      f'{mode}: a saved failure lost its trigger')
            for path, _ in saved:
                again = replay(path, lean, core)
                check(again['reproduced'] is True, f'{mode} saved failure did not replay: {path}')
            clean = replay(summary['saved'][0], oracle, harness)
            check(clean['reproduced'] is False, f'{mode} reproduces without the planted fault')
            if mode in REDUCTIONS:      # K9-adapter is a form of K9, which the reduction of K9 covers
                first_saved = min(saved, key=lambda item: item[1]['case_index'])[0]
                print(f'ok {mode} reduction: ' + reduction_check(mode, first_saved, lean, core, oracle, harness))
            if mode.startswith('K9'):
                triggered = sum(p2sh_spent(r) for c in cb.make_cases(options(tmp, '', ''), _deadline)[0]
                                for r in c['requests'])
                check(counts['verdict'] == triggered, f'{mode}: {counts["verdict"]} verdicts for {triggered} triggered cases')
            print(f'ok {mode}: {counts[expected]} {expected} candidates on the {side} side, first at case {first}, '
                  f'each replays with the planted program and not without it')
        k7_checks(tmp, oracle, harness)
        reducer_checks(tmp, oracle, harness)
        print('ok reducer: a candidate at another site, a record of two plans and a batch-only crash do not keep '
              'the failure, a Core site that its reason does not name is refused, and each flag is a candidate of its own')
        stage2_checks(tmp, oracle, harness, pathlib.Path(args.corpus))
    print(f"ok reductions: {', '.join(REDUCTIONS)}")
    print('0 failures')
    return 0


if __name__ == '__main__':
    sys.exit(main())
