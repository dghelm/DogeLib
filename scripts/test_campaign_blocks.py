"""Self-test of the rejection search of design record 0013, stage 1 (section 10).

Usage: python3 -I scripts/test_campaign_blocks.py <dogelib-oracle> <core-oracle-trap>

The test checks, without a network:

- The inventory of constructor paths of section 9.2 against the inductive types of the Lean
  source, constructor by constructor (exit condition 5).
- The constructor path of sample diagnostics, and the site of each reason.
- The generator keeps each seed's AuxPoW payload unchanged, and drops and counts a block that does not.
- Each exclusion of section 6.3 on a request that passes its domain check, and a candidate on a
  request that fails it.
- The planted mutants K8 and K9 of section 10: each is detected on the cases of the CI seed, its
  saved failure replays with the planted program and not with the real one, and no K9 case is an
  exclusion (exit condition 4).
"""

import argparse
import copy
import json
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import campaign_blocks as cb  # noqa: E402

CI_SEED = 20261130
LEAN_TYPES = {
    'CheckTransactionError': 'DogeLib/Transaction/Check.lean',
    'CheckBlockError': 'DogeLib/Block/Check.lean',
    'ContextualHeaderError': 'DogeLib/Block/ContextualCheck.lean',
    'ContextualBodyError': 'DogeLib/Block/ContextualBody.lean',
    'ValidateError': 'DogeLib/Block/Validate.lean',
    'ConnectBlockError': 'DogeLib/Block/Connect.lean',
    'CheckTxInputsError': 'DogeLib/Block/TxInputs.lean',
}
ROOTS = {'tx.check': 'CheckTransactionError', 'block.check': 'CheckBlockError',
         'block.contextual_check': 'ContextualHeaderError', 'block.contextual_check_body': 'ContextualBodyError',
         'block.validate': 'ValidateError'}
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
    args = argparse.Namespace(seed=CI_SEED, cases=300)
    _, stats = cb.make_cases(args)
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


def wrap(mode: str, program: str, args: list[str]) -> int:
    if args:
        return subprocess.call([program, *args])
    requests = [json.loads(line) for line in sys.stdin]
    if mode == 'K8' and any(trigger_k8(r) for r in requests):
        sys.stderr.write('planted K8 exit\n')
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
        if mode == 'out-of-domain' and request.get('op') == 'block.validate' and 'ok' in response:
            response['ok']['out_of_domain_at'] = 0
            response['ok']['blocks'] = []
        print(json.dumps(response), flush=True)
    return 0


def wrapper(path: pathlib.Path, mode: str, program: str) -> str:
    command = [sys.executable, '-I', str(pathlib.Path(__file__).resolve()), '--wrap', mode, program]
    path.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
    path.chmod(0o755)
    return str(path)


def options(output, oracle, harness, cases=None):
    return argparse.Namespace(campaign='rejection', seed=CI_SEED, cases=cases or len(cb.directed_plans()),
                              seconds=600, timeout=120, batch_size=64, output=str(output),
                              oracle=oracle, harness=harness)


def replay(record_path, oracle, harness) -> dict:
    out = subprocess.run([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'replay', record_path, oracle, harness],
                         capture_output=True, text=True)
    check(out.returncode in (0, 1), out.stderr)
    return json.loads(out.stdout)


def made_case(request: dict, index: int) -> dict:
    request = dict(request, id=f'rejection-{index}-0')
    return {'plan': {'mode': 'free', 'op': 'block.validate', 'class': 'self-test', 'seed': None, 'mutations': [],
                     'expected': None}, 'requests': [request], 'case_index': index}


def exclusion_cases() -> list[dict]:
    """One request for each exclusion, each passing its domain check, and controls."""
    from oracle_block_check import txout
    from oracle_block_validate import BIP34_HASH, Base, Coins, MAX_MONEY, coin_id, sha256d, spend
    out = []
    # unsupported: Core skips BIP30 under the ancestor hash BIP34Hash (lines 1877 to 1879), and the oracle
    # returns outside_model for a repeated transaction ID outside a coinbase.
    b = Base(3464751)
    coins = Coins()
    point = coins.add(coin_id(1), 0, 1000)
    tx = spend([point], [txout(900)])
    coins.add(sha256d(tx), 3, 50)
    out.append(made_case(b.request([b.block([b.coinbase(), tx])], coins, ancestor=BIP34_HASH), 0))
    # refusal: a supplied amount above MAX_MONEY.
    b = Base(145000)
    coins = Coins()
    coins.add(coin_id(1), 0, MAX_MONEY + 1)
    out.append(made_case(b.request([b.block([b.coinbase()])], coins), 1))
    # out-of-domain: ten coins of MAX_MONEY in one transaction leave the int64_t range in GetValueIn.
    coins = Coins()
    points = [coins.add(coin_id(n), 0, MAX_MONEY) for n in range(10)]
    out.append(made_case(b.request([b.block([b.coinbase(), spend(points, [txout(0)])])], coins), 2))
    # A control that every program accepts.
    out.append(made_case(b.request([b.block([b.coinbase()])]), 3))
    return out


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == '--wrap':
        return wrap(sys.argv[2], sys.argv[3], sys.argv[4:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('oracle')
    parser.add_argument('harness')
    args = parser.parse_args()
    oracle = str(pathlib.Path(args.oracle).resolve())
    harness = str(pathlib.Path(args.harness).resolve())
    for line in inventory_check():
        print('ok inventory:', line)
    path_checks()
    print('ok paths: diagnostics give their constructor paths and sites')
    payload_checks()
    print('ok payload: each emitted block keeps its seed\'s AuxPoW payload, and a changed one is dropped and counted')
    base = ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='rejection-selftest-', dir=base) as tmp:
        tmp = pathlib.Path(tmp)
        # The exclusions, each with a request that passes its domain check.
        summary = cb.run(options(tmp / 'exclusions', oracle, harness, 4), copy.deepcopy(exclusion_cases()))
        counts = summary['counts']
        check(counts['unsupported'] == 1 and counts['refusal'] == 1 and counts['out-of-domain'] == 1
              and counts['pass_count'] == 1 and summary['failures'] == 0, summary['counts'])
        check(all(len(v) == 1 for v in summary['report']['outcomes']['samples'].values()), 'an exclusion has no sample')
        print('ok exclusions: unsupported, refusal and out-of-domain pass their domain checks and keep a sample')
        # An out_of_domain_at whose sums stay in the int64_t range fails its domain check.
        planted = wrapper(tmp / 'ood-lean', 'out-of-domain', oracle)
        summary = cb.run(options(tmp / 'ood', planted, harness, 1), copy.deepcopy(exclusion_cases()[3:]))
        check(summary['counts']['verdict'] == 1 and summary['counts']['out-of-domain'] == 0, summary['counts'])
        print('ok out-of-domain: a range end without a sum outside int64_t is a verdict candidate')
        # The mutants on the directed cases of the CI seed.
        directed = len(cb.directed_plans())
        for mode, side, expected in (('K8', 'core', 'crash'), ('K9', 'lean', 'verdict'), ('K9-adapter', 'lean', 'verdict')):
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
            for path, _ in saved:
                again = replay(path, lean, core)
                check(again['reproduced'] is True, f'{mode} saved failure did not replay: {path}')
            clean = replay(summary['saved'][0], oracle, harness)
            check(clean['reproduced'] is False, f'{mode} reproduces without the planted fault')
            if mode.startswith('K9'):
                triggered = sum(p2sh_spent(r) for c in cb.make_cases(options(tmp, '', ''))[0] for r in c['requests'])
                check(counts['verdict'] == triggered, f'{mode}: {counts["verdict"]} verdicts for {triggered} triggered cases')
            print(f'ok {mode}: {counts[expected]} {expected} candidates on the {side} side, first at case {first}, '
                  f'each replays with the planted program and not without it')
    print('0 failures')
    return 0


if __name__ == '__main__':
    sys.exit(main())
