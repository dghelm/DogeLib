#!/usr/bin/env python3
"""Self-test of scripts/request_domain.py: the domain accepts the requests of the rejection search, and
each planted fault fails it with the message of its own condition.

Usage: python3 -I scripts/test_request_domain.py [--signer <core-signer>]

Without arguments the test needs no Core build, no oracle and no network:

- generated: every directed plan of `campaign_blocks.directed_plans`, and the directed and free header
  plans and 400 free block plans of the CI seed 20261130, built with placeholder signatures. Each
  request and each R4 and R3 twin is in the domain.
- planted: for each condition of `CONDITIONS`, a copy of a real request with one planted fault gives
  exactly the fault of that condition. The fault of pull request #230, one transaction ID twice in
  `coins`, fails on a made case and on its R4 twin. A condition without a planted case fails the test.
- sweep: `sweep` with a stand-in signer and no derived state makes the 373 cases of the CI seed and
  passes. With one planted exception in `check_plan`, it reports the exception and fails.

With `--signer`, the test also runs the sweep of the CI seed, as the gate of AGENTS.md does: 373 cases
with the derived states of `short` and `D`, which need the Core harness and `scripts/conformance.py
fetch short D`. Every request and twin, the twins of the derived cases with their files included, must
be in the domain. A derived R4 twin with a changed snapshot must fail with `coins-file`.
"""

import argparse
import collections
import contextlib
import copy
import decimal
import io
import json
import os
import pathlib
import re
import shutil
import stat
import struct
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))

import campaign_blocks as cb  # noqa: E402
import campaign_headers  # noqa: E402
import children  # noqa: E402
import request_domain as rd  # noqa: E402

CI_SEED = 20261130
DROP = object()   # a field that `changed` removes
FAILURES = []
PLANTED = set()


def check(condition: bool, message: str):
    if not condition:
        FAILURES.append(message)


def built(plans) -> list[dict]:
    """The cases of `plans`, built as the first pass of `make_cases` builds them: placeholder signatures."""
    collect = cb.Collect()
    cases = []
    for p in plans:
        try:
            requests = cb.build(p, collect)
            cb.check_plan(p, requests)
        except (cb.Skip, cb.PayloadChanged):
            continue
        for j, r in enumerate(requests):
            r['id'] = f'test-{len(cases)}-{j}'
        cases.append({'plan': p, 'requests': requests, 'case_index': len(cases)})
    return cases


def expect(name: str, req, condition: str):
    """`req` must give exactly one fault, of `condition`."""
    PLANTED.add(condition)
    got = rd.faults(req)
    check(len(got) == 1 and rd.condition_of(got[0]) == condition, f'{name}: expected {condition}, got {got}')


def generated() -> list[dict]:
    plans = cb.directed_plans() + campaign_headers.free_plans(CI_SEED, campaign_headers.FREE_COUNT) + \
        list(cb.free_plans(CI_SEED, 400))
    cases = built(plans)
    counts, bad = rd.check_cases(cases, None)
    check(not bad, f'generated requests outside the domain: {json.dumps(list(bad.values()))[:2000]}')
    ops = {c['plan']['op'] for c in cases}
    check(ops == set(rd.OPERATIONS), f'the generated cases cover {sorted(ops)}, not the six operations')
    print(f'ok generated: {len(cases)} cases, {sum(counts.values())} requests and twins in the domain')
    return cases


def snapshot_record(txid: bytes, n: int, script: bytes = b'\x51', tag: int = 2) -> bytes:
    return struct.pack('<B32sIIBQ', tag, txid, n, 5, 0, 1000) + bytes([len(script)]) + script


def planted(cases: list[dict], work: pathlib.Path):
    first = {}
    for case in cases:
        first.setdefault(case['plan']['op'], case['requests'][-1])
    for op, req in first.items():
        check(rd.faults(req) == [], f'the base request of {op} is outside the domain: {rd.faults(req)}')
    validate, sequence = first['block.validate'], first['block.header_sequence']
    body, header, block, tx = (first[o] for o in ('block.contextual_check_body', 'block.contextual_check',
                                                  'block.check', 'tx.check'))

    # The fault of #230: the made plan of the failure, with the coin entry of its BIP30 ID repeated.
    plan = {'mode': 'free', 'class': ['BIP30 and BIP34', 'Block structure and order', 'Transaction form'],
            'op': 'block.validate', 'seed': {'kind': 'made', 'height': 600000}, 'txs': 'spends',
            'mutations': [{'op': 'dup_tail', 'value': None}, {'op': 'cb_script_len', 'value': 100},
                          {'op': 'bip30', 'value': 2}, {'op': 'bip30', 'value': 3}], 'expected': None, 'rule': None}
    case = built([plan])[0]
    made = case['requests'][0]
    check(rd.faults(made) == [], f'the made case of #230 is outside the domain: {rd.faults(made)}')
    named = [e for e in made['coins'] if e['txid_hex'] == cb.spec_txid(cb.apply(plan).txs[2], 600000).hex()]
    check(len(named) == 1, 'the made case of #230 has no coin entry for its BIP30 ID')
    twice = dict(made, coins=made['coins'] + [copy.deepcopy(named[0])])
    expect('#230 on the made case', twice, 'coin-txid')
    twins = cb.twins_of({'plan': plan, 'requests': [twice], 'case_index': 0}, None)
    check([k for k, _ in twins] == ['r4'], f'the made case of #230 has the twins {[k for k, _ in twins]}')
    expect('#230 on the R4 twin', twins[0][1], 'coin-txid')
    check(sum(e['txid_hex'] == named[0]['txid_hex'] for e in twins[0][1]['coins']) == 2,
          'the R4 twin of #230 does not keep both entries')
    upper = copy.deepcopy(named[0])
    upper['txid_hex'] = upper['txid_hex'].upper()
    expect('#230 with an upper-case copy', dict(made, coins=made['coins'] + [upper]), 'coin-txid')

    def changed(req, **fields):
        """A copy of `req` with `fields`. `DROP` removes a field, and None is JSON null."""
        out = copy.deepcopy(req)
        for key, value in fields.items():
            if value is DROP:
                out.pop(key, None)
            else:
                out[key] = value
        return out

    expect('not an object', ['block.check'], 'object')
    expect('another operation', {'op': 'block.subsidy', 'cases': []}, 'operation')
    expect('a network without tables', changed(header, network='regtest'), 'unchecked')
    expect('an argument of the oracle alone', changed(validate, coins_in_memory=True), 'unknown-argument')
    expect('an argument of the harness alone', changed(body, force_csv_active=True), 'unknown-argument')
    expect('no check_pow', changed(validate, check_pow=DROP), 'missing-argument')
    expect('another mode', changed(block, mode='witness'), 'mode')
    expect('a number for a Boolean', changed(tx, check_duplicate_inputs=1), 'boolean')
    expect('adjusted time above the range', changed(validate, adjusted_time=2**63 - 7200), 'adjusted-time')
    expect('a float adjusted time', changed(validate, adjusted_time=1.5), 'adjusted-time')
    expect('another network', changed(sequence, network='signet'), 'network')
    expect('odd hexadecimal digits', changed(validate, blocks_hex=['abc']), 'bytes')
    expect('a byte after the block', changed(block, block_hex=block['block_hex'] + '00'), 'read')
    expect('a byte after the transaction', changed(tx, tx_hex=tx['tx_hex'] + '00'), 'read')
    expect('a truncated block', changed(validate, blocks_hex=[validate['blocks_hex'][-1][:-2]]), 'read')
    expect('coins and coins_file', changed(validate, coins_file='x'), 'coins-source')
    expect('coins_file without blocks_file', changed(validate, coins=DROP, coins_file='x'), 'coins-source')
    expect('no blocks', changed(validate, blocks_hex=DROP), 'blocks-source')
    expect('a number as the path', changed(validate, blocks_hex=DROP, blocks_file=5), 'path')
    entry = dict(validate['chain'][0], nonce=1)
    expect('a chain entry with another field', changed(validate, chain=[entry] + validate['chain'][1:]), 'chain-entry')
    expect('a version in the chain of the body', changed(body, chain=[dict(e, version=1) for e in body['chain']]),
           'chain-entry')
    expect('a predecessor at 2147483646', changed(body, chain=[{'height': 2147483646, 'time': 1, 'bits': 1}]),
           'chain-height')
    expect('a block.validate entry at 2147483646',
           changed(validate, chain=[{'height': 2147483646, 'time': 1, 'bits': 1}], bip34_ancestor_hex='00' * 32),
           'chain-height')
    swapped = validate['chain'][:]
    swapped[1], swapped[2] = swapped[2], swapped[1]
    expect('chain heights out of order', changed(validate, chain=swapped), 'chain-heights')
    expect('a chain too short for the median time', changed(validate, chain=validate['chain'][:5]), 'median-view')

    # Made chains around the boundary at 10,079, the last height of the first period of mainnet.
    def made_chain(top, bottom, time_of=lambda h: 1386000000 + 60 * h, version=None):
        out = [{'height': h, 'time': time_of(h), 'bits': 0x1e0ffff0} for h in range(top, bottom - 1, -1)]
        return [dict(e, version=version) for e in out] if version is not None else out

    expect('a chain above the boundary', changed(body, chain=made_chain(10090, 10075)), 'boundary-view')
    expect('a validate chain above the boundary', changed(validate, chain=made_chain(10090, 10075),
                                                          bip34_ancestor_hex=None), 'boundary-view')
    window = lambda h: rd.CSV_START + h  # noqa: E731
    expect('a boundary in the CSV gap', changed(body, chain=made_chain(10090, 10069, window)), 'csv-gap')
    expect('a CSV walk below the chain', changed(validate, chain=made_chain(10090, 10069, window),
                                                 bip34_ancestor_hex=None), 'csv-window')
    walk = lambda h: rd.CSV_START + (h - 10069) if h >= 20159 - 10 else rd.CSV_START - 100000 + h  # noqa: E731
    expect('an entry in the CSV window without a version',
           changed(validate, chain=made_chain(20170, 10069, walk), bip34_ancestor_hex=None), 'csv-window')
    check(rd.faults(changed(validate, chain=made_chain(20170, 10069, walk, version=1), bip34_ancestor_hex=None)) == [],
          'a CSV walk with every version is outside the domain')
    # Issue 288. A chain that reaches boundary 20,159 and its median, and not the median of 10,079, has a
    # short history. Past the CSV timeout both programs assume FAILED; inside the window it is an error.
    past = lambda h: rd.CSV_TIMEOUT + h  # noqa: E731
    check(rd.faults(changed(validate, chain=made_chain(20170, 20149, past), bip34_ancestor_hex=None)) == [],
          'a short history past the CSV timeout is outside the domain')
    expect('a short history in the CSV window',
           changed(validate, chain=made_chain(20170, 20149, window), bip34_ancestor_hex=None), 'csv-window')
    # The walk from boundary 10,079 in the window reaches the null boundary: every entry from height 0 with a version.
    check(rd.faults(changed(validate, chain=made_chain(10090, 0, window, version=1), bip34_ancestor_hex=None)) == [],
          'a walk to the null boundary with every version is outside the domain')
    nulled = made_chain(10090, 0, window, version=1)
    nulled[-1] = {k: v for k, v in nulled[-1].items() if k != 'version'}
    expect('a walk to the null boundary with an entry without a version',
           changed(validate, chain=nulled, bip34_ancestor_hex=None), 'csv-window')
    expect('an ancestor below 1034383', changed(validate, bip34_ancestor_hex='00' * 32), 'bip34-ancestor')
    expect('a coin entry with another field', changed(validate, coins=[dict(made['coins'][0], extra=1)]), 'coins')
    expect('a coin entry without outputs', changed(validate, coins=[dict(made['coins'][0], outputs=[])]), 'coins')
    coin = made['coins'][0]
    expect('a repeated output index', changed(validate, coins=[dict(coin, outputs=coin['outputs'] * 2)]),
           'coin-output-index')
    output = dict(coin['outputs'][0], value=str(rd.MAX_MONEY + 1))
    expect('a coin above MAX_MONEY', changed(validate, coins=[dict(coin, outputs=[output])]), 'coin-value')
    output = dict(coin['outputs'][0], script_hex='6a51')
    expect('an OP_RETURN coin', changed(validate, coins=[dict(coin, outputs=[output])]), 'coin-spendable')
    output = dict(coin['outputs'][0], script_hex='51' * 10001)
    expect('a coin script above 10,000 bytes', changed(validate, coins=[dict(coin, outputs=[output])]),
           'coin-spendable')
    expect('heights out of order', changed(validate, version_bits_heights=[5, 3]), 'version-bits-heights')
    expect('a block without the genesis block', changed(validate, chain=[], bip34_ancestor_hex=None), 'genesis')
    raw = bytes.fromhex(validate['blocks_hex'][-1])
    stray = raw[:4] + b'\x77' * 32 + raw[36:]
    expect('a block of another predecessor', changed(validate, blocks_hex=validate['blocks_hex'] + [stray.hex()]),
           'link')

    blocks = work / 'blocks.bin'
    height = validate['chain'][0]['height'] + 1
    blocks.write_bytes(struct.pack('<II', height, len(raw)) + raw)
    check(rd.faults(changed(validate, blocks_hex=DROP, blocks_file=str(blocks))) == [],
          'a file of the block is outside the domain')
    other = work / 'other-height.bin'
    other.write_bytes(struct.pack('<II', height + 1, len(raw)) + raw)
    expect('a record of another height', changed(validate, blocks_hex=DROP, blocks_file=str(other)), 'blocks-file')
    cut = work / 'cut.bin'
    cut.write_bytes(struct.pack('<II', height, len(raw)) + raw[:-1])
    expect('a truncated record', changed(validate, blocks_hex=DROP, blocks_file=str(cut)), 'blocks-file')
    expect('a missing file', changed(validate, blocks_hex=DROP, blocks_file=str(work / 'absent.bin')), 'blocks-file')

    good = snapshot_record(b'\x01' * 32, 0) + snapshot_record(b'\x01' * 32, 1) + snapshot_record(b'\x02' * 32, 0)
    snapshots = {'good': good, 'tag': snapshot_record(b'\x01' * 32, 0, tag=3),
                 'order': snapshot_record(b'\x02' * 32, 0) + snapshot_record(b'\x01' * 32, 0),
                 'script': snapshot_record(b'\x01' * 32, 0, script=b'\x6a'),
                 'truncated': good[:-1]}
    for name, data in snapshots.items():
        path = work / f'{name}.coins'
        path.write_bytes(data)
        req = changed(validate, coins=DROP, coins_file=str(path), blocks_hex=DROP, blocks_file=str(blocks))
        if name == 'good':
            check(rd.faults(req) == [], f'a good snapshot is outside the domain: {rd.faults(req)}')
        else:
            expect(f'a snapshot with a fault of {name}', req, 'coins-file')
            check(f'coins_file_{name}' in rd.faults(req)[0], f'the snapshot fault of {name}: {rd.faults(req)}')

    header80 = bytes.fromhex(body['block_hex'])[:80]
    expect('a block with no transaction', changed(body, block_hex=(header80 + b'\x00').hex(), chain=[]),
           'no-coinbase')
    expect('too many index entries', changed(sequence, index=[{}] * 4097), 'sequence-arrays')
    index_entry = {'header_hex': header80.hex(), 'height': 5, 'anchor': True, 'failed_valid': False,
                   'failed_child': False, 'scripts_valid': False, 'chain_work': '00' * 32}
    expect('an index entry without chain_work', changed(sequence, index=[{k: v for k, v in index_entry.items() if k != 'chain_work'}]),
           'index-entry')
    expect('a repeated index entry', changed(sequence, index=[index_entry, index_entry]), 'index-hash')
    expect('an index entry without its predecessor', changed(sequence, index=[dict(index_entry, anchor=False)]),
           'well-formed')
    expect('a failed block outside the index', changed(sequence, failed_blocks=['11' * 32]), 'well-formed')
    expect('a header above 1 MiB', changed(sequence, headers=['00' * 1048577]), 'header-size')
    expect('a header of 79 bytes', changed(header, bytes_hex=header['bytes_hex'][:-2]), 'header-bytes')
    expect('a height outside the checkpoint table', changed(header, known_checkpoints=[1]), 'checkpoints')
    expect('a view without the retarget ancestor', changed(header, chain=made_chain(239, 229)), 'retarget-view')
    review(validate, sequence, work)
    missing = set(rd.CONDITIONS) - PLANTED
    check(not missing, f'conditions without a planted fault: {sorted(missing)}')
    print(f'ok planted: each of the {len(rd.CONDITIONS)} conditions fails its planted faults, '
          'and #230 fails on the made case and its R4 twin')


def review(validate: dict, sequence: dict, work: pathlib.Path):
    """The findings of the second review of #232: the version-bits report before the first block, exact
    JSON numbers, and integer heights in another notation."""
    # The report of the supplied predecessor reads its view before the loop over the blocks.
    lone = {'op': 'block.validate', 'mode': 'base', 'check_pow': False, 'check_merkle_root': False,
            'adjusted_time': 0, 'chain': [{'height': 50, 'time': 1386000000, 'bits': 504365040}],
            'bip34_ancestor_hex': None, 'coins': [], 'blocks_hex': []}
    check(rd.faults(lone) == [], f'a request with no block and no report is outside the domain: {rd.faults(lone)}')
    expect('a report of a predecessor with a short view, and no block', dict(lone, version_bits_heights=[50]),
           'median-view')
    expect('a report of a predecessor with a short view', dict(validate, version_bits_heights=[
        validate['chain'][0]['height']], chain=validate['chain'][:3]), 'median-view')
    view = [{'height': h, 'time': 1386000000 + h, 'bits': 504365040, 'version': 2} for h in range(60, 49, -1)]
    check(rd.faults(dict(lone, chain=view, version_bits_heights=[60])) == [],
          'a report of a predecessor with eleven entries is outside the domain')

    # Exact numbers: a fraction that a binary float rounds to an integer stays a fraction.
    text = json.dumps(dict(sequence, adjusted_time=0)).replace('"adjusted_time": 0', '"adjusted_time": %s')
    for number in ('9007199254740992.5', '1e-400', '0.00000000000000000001'):
        expect(f'adjusted_time {number}', rd.load(text % number), 'adjusted-time')
    for number in ('5', '5.0', '5e0', '50e-1', '-7200.000'):
        check(rd.faults(rd.load(text % number)) == [], f'adjusted_time {number} is outside the domain')
    fraction = json.dumps(lone).replace('"height": 50', '"height": 50.000000000000000001')
    expect('a chain height with a small fraction', rd.load(fraction), 'chain-entry')
    for name in ('NaN', 'Infinity'):
        try:
            rd.load(text % name)
            check(False, f'load accepts {name}')
        except ValueError:
            pass
    lines = work / 'requests.jsonl'
    lines.write_text(text % '9007199254740992.5' + '\n' + text % '5e0' + '\n')
    with contextlib.redirect_stdout(io.StringIO()) as out:
        status = rd.main(['check', str(lines)])
    check(status == 1 and out.getvalue().startswith('line 1: adjusted-time') and 'line 2' not in out.getvalue(),
          f'check of a file with a fractional adjusted_time: {status} {out.getvalue()}')

    # Integer heights in decimal and exponent notation, at an aligned boundary and in the reported view.
    at_boundary = dict(validate, chain=[{'height': h, 'time': 1386000000 + 60 * h, 'bits': 504365040, 'version': 2}
                                        for h in range(10085, 10059, -1)], bip34_ancestor_hex=None,
                       version_bits_heights=[10085])
    check(rd.faults(at_boundary) == [], f'a chain at a boundary is outside the domain: {rd.faults(at_boundary)}')
    base = json.dumps(at_boundary)
    for form in ('{}.0', '{}e0', '{}0e-1', '{}.000'):
        def notation(match, form=form):
            return f'"{match.group(1)}": {form.format(match.group(2))}'
        written = re.sub(r'"(height|time|bits|version)": (\d+)', notation, base)
        req = rd.load(written)
        check(isinstance(req['chain'][0]['height'], decimal.Decimal), f'{form} does not give a Decimal height')
        check(rd.faults(req) == [], f'chain fields in the form {form} are outside the domain: {rd.faults(req)}')
        check(req == rd.load(written), f'the check of the form {form} changes the request')


STANDIN = '''import json, sys
for line in sys.stdin:
    request = json.loads(line)
    print(json.dumps({'id': request['id'], 'ok': {'digest_hex': '00' * 32, 'signatures_hex': ['300602010102010101'],
                      'CORE_SIGNER_BLOB': '', 'request_source_blob': ''}}), flush=True)
'''


def sweep_args(signer: str, output: pathlib.Path, ranges: list[str]) -> list[str]:
    return ['sweep', '--signer', signer, '--seed', str(CI_SEED), '--cases', '373', '--ranges', *ranges,
            '--output', str(output)]


def sweeps(work: pathlib.Path):
    """The sweep with a stand-in signer, which gives the placeholder signature to every made spend."""
    signer = work / 'signer'
    signer.write_text(f'#!{sys.executable} -I\n' + STANDIN)
    signer.chmod(signer.stat().st_mode | stat.S_IXUSR)
    report = rd.sweep(rd.parser().parse_args(sweep_args(str(signer), work / 'sweep', [])))
    check(rd.passed(report) and report['cases'] == 373 and report['signed'] > 0,
          f'the sweep of the CI seed without derived states: {json.dumps(report)[:2000]}')
    # The test replaces `check_plan` for one plan. The sweep itself has no such hook to misuse.
    original = cb.check_plan
    planted_plans = []

    def faulty(p, requests):
        if not planted_plans and p['op'] == 'block.header_sequence':
            planted_plans.append(p)
            raise RuntimeError('a planted generation fault')
        return original(p, requests)
    cb.check_plan = faulty
    try:
        report = rd.sweep(rd.parser().parse_args(sweep_args(str(signer), work / 'faulty', [])))
    finally:
        cb.check_plan = original
    errors = report['generation_errors']
    check(not rd.passed(report), 'the sweep with a planted generation fault passes')
    check(len(errors) == 1 and errors[0]['error'].startswith('RuntimeError') and errors[0]['count'] == 1,
          f'the sweep does not report the planted generation fault: {errors}')
    for cases in ('0', '-1'):
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                rd.parser().parse_args(['sweep', '--signer', str(signer), '--seed', '1', '--cases', cases,
                                        '--output', 'x'])
            check(False, f'the sweep accepts --cases {cases}')
        except SystemExit:
            pass
    original_make = cb.make_cases
    cb.make_cases = lambda options, deadline, on_error=None: ([], collections.Counter())
    try:
        report = rd.sweep(rd.parser().parse_args(sweep_args(str(signer), work / 'empty', [])))
    finally:
        cb.make_cases = original_make
    check(report['cases'] == 0 and not rd.passed(report), f'a sweep with no case passes: {report}')
    print('ok sweep: the CI seed without derived states passes. A planted generation fault, a sweep with no '
          'case and a case budget below 1 fail it')


def derived(signer: str, work: pathlib.Path):
    """The gate of AGENTS.md on the CI seed, with the derived states, and a changed derived snapshot."""
    status = rd.main(sweep_args(signer, work / 'derived', ['short', 'D']))
    check(status == 0, f'the sweep of the CI seed with the derived states exits with {status}')
    twins = sorted((work / 'derived' / 'twins').glob('coins-*.bin'))
    check(bool(twins), 'the derived cases wrote no changed snapshot')
    if twins:
        broken = work / 'broken.coins'
        shutil.copyfile(twins[0], broken)
        with open(broken, 'r+b') as handle:
            handle.seek(os.path.getsize(broken) // 2)
            handle.write(b'\xff' * 60)
        blocks = sorted((work / 'derived' / 'twins').glob('blocks-*.bin'))[0]
        req = {'op': 'block.validate', 'mode': 'allow_witness', 'check_pow': False, 'check_merkle_root': True,
               'adjusted_time': 0, 'chain': [], 'bip34_ancestor_hex': None, 'coins_file': str(broken),
               'blocks_file': str(blocks)}
        expect('a changed derived snapshot', req, 'coins-file')
    print('ok derived: the CI seed with the derived states of short and D passes, and a changed snapshot fails')


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--signer', help='core-signer: also run the sweep of the CI seed with the derived states')
    args = parser.parse_args()
    with children.guard(), tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        cases = generated()
        planted(cases, work)
        sweeps(work)
        if args.signer:
            derived(args.signer, work)
    for failure in FAILURES:
        print(f'FAIL: {failure}')
    print('FAIL' if FAILURES else 'PASS', f'{len(FAILURES)} failures')
    return 1 if FAILURES else 0


if __name__ == '__main__':
    sys.exit(main())
