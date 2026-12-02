"""The self-test of scripts/campaign_node_blocks.py and scripts/made_chain.py, without a node.

Usage:
  python3 -I scripts/test_campaign_node_blocks.py

It checks that:

- Both genesis blocks have their pinned hashes, and the regtest chain links, meets its target and is
  the same on each build.
- The committed made mainnet chain passes `made_chain.py --check`. A changed nonce, a changed block, a
  missing height and another genesis block fail it.
- The candidates of each chain are the classes of exit condition 2, and each names its site.
- The class table equals the classes of section 5.3 of the design record. A missing class, an added
  class and an empty row fail.
- A program that starts a helper and waits gives an error at the deadline, and neither survives.
- A complete report passes `check_report`. Each missing class, each missing control, each other reason of
  the node, the harness or the oracle, a missing answer and a chain that the node did not accept fail it.
"""

import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import campaign_node_blocks as nb  # noqa: E402
import made_chain as mc  # noqa: E402

failures = []


def check(condition, message):
    if not condition:
        failures.append(message)
        print('FAIL', message)


def complete_report() -> dict:
    report = {'mainnet_chain_accepted': True, 'regtest_chain_accepted': True}
    for network in ('mainnet', 'regtest'):
        chain = nb.mainnet_chain() if network == 'mainnet' else nb.regtest_chain()[:-1]
        rows = []
        for c in nb.candidates(network, chain):
            row = dict(c, raw=None, node=c['expected'])
            if network == 'mainnet':
                row.update(harness=c['expected'], oracle=c['expected'])
            rows.append(row)
        report[network] = rows
    return report


def chains():
    for network in ('mainnet', 'regtest'):
        nb.genesis(network)
    regtest = nb.regtest_chain()
    check(regtest == nb.regtest_chain(), 'the regtest chain is not the same on each build')
    for h in range(1, len(regtest)):
        check(regtest[h][4:36] == nb.sha256d(regtest[h - 1][:80]), f'regtest block {h} does not link')
        check(mc.scrypt_value(regtest[h][:80]) <= mc.target(0x207fffff), f'regtest block {h} misses its target')
    check(len(regtest) == nb.REGTEST_LAST + 1, 'the regtest chain does not end at its last height')
    check(mc.check(mc.DEFAULT) == 0, 'the committed made chain fails its check')
    data = json.loads(mc.DEFAULT.read_text())
    faults = {
        'a changed nonce': lambda d: d['blocks'][3].update(nonce=d['blocks'][3]['nonce'] ^ 1),
        'a changed block': lambda d: d['blocks'][7].update(block_hex=d['blocks'][7]['block_hex'][:-2] + '01'),
        'a missing height': lambda d: d['blocks'].pop(12),
        'another genesis block': lambda d: d.update(genesis_hash_display='00' * 32),
    }
    with tempfile.TemporaryDirectory() as directory:
        for name, fault in faults.items():
            changed = copy.deepcopy(data)
            fault(changed)
            path = pathlib.Path(directory) / 'blocks.json'
            path.write_text(json.dumps(changed))
            check(mc.check(path) != 0, f'the check of the made chain passes with {name}')
    print('ok chains: both genesis blocks, the regtest chain, the committed made chain and its four faults')


def candidates():
    for network, required in nb.REQUIRED_CLASSES.items():
        chain = nb.mainnet_chain() if network == 'mainnet' else nb.regtest_chain()[:-1]
        rows = nb.candidates(network, chain)
        check(sorted(r['cls'] for r in rows if r['cls']) == sorted(required),
              f'{network}: the candidates are not the classes of exit condition 2')
        check(all(r['site'].startswith(('src/', 'accepted')) for r in rows), f'{network}: a candidate without a site')
    print('ok candidates: four classes and a control on each chain, each with its site')


def table():
    classes = nb.record_classes()
    check(len(classes) == 13 and nb.check_table(classes, nb.CLASS_TABLE) == [],
          'the class table is not the table of section 5.3')
    missing = {k: v for k, v in nb.CLASS_TABLE.items() if k != 'Sizes'}
    check(nb.check_table(classes, missing) != [], 'a missing class passes the table check')
    check(nb.check_table(classes, dict(nb.CLASS_TABLE, Other=dict(mainnet='x', regtest='', not_comparable=''))) != [],
          'an added class passes the table check')
    check(nb.check_table(classes, dict(nb.CLASS_TABLE, Sizes=dict(mainnet='', regtest='', not_comparable=''))) != [],
          'an empty row passes the table check')
    print('ok table: the 13 classes of section 5.3, and a missing, an added and an empty row fail')


def reports():
    report = complete_report()
    check(nb.check_report(report) == [], f'a complete report fails: {nb.check_report(report)}')
    count = 0
    for network in ('mainnet', 'regtest'):
        for i, row in enumerate(report[network]):
            if row['cls']:
                changed = copy.deepcopy(report)
                changed[network].pop(i)
                check(nb.check_report(changed) != [], f'{network}: a report without {row["cls"]!r} passes')
                count += 1
            for program in ('node', 'harness', 'oracle') if network == 'mainnet' else ('node',):
                for value in ('inconclusive-not-best-prevblk', 'bad-blk-length', None if row['expected'] else 'x'):
                    if value == row['expected']:
                        continue
                    changed = copy.deepcopy(report)
                    changed[network][i][program] = value
                    check(nb.check_report(changed) != [], f'{network} {row["name"]}: the {program} gives {value!r}, '
                          'and the report passes')
                    count += 1
                changed = copy.deepcopy(report)
                del changed[network][i][program]
                check(nb.check_report(changed) != [], f'{network} {row["name"]}: no answer of the {program} passes')
                count += 1
        changed = copy.deepcopy(report)
        changed[network] = [r for r in changed[network] if r['cls']]
        check(nb.check_report(changed) != [], f'{network}: a report without its control passes')
        changed = dict(report, **{f'{network}_chain_accepted': False})
        check(nb.check_report(changed) != [], f'{network}: a chain that the node did not accept passes')
        count += 2
    check(nb.check_report({}) != [], 'an empty report passes')
    print(f'ok reports: a complete report passes, and {count + 1} changed reports fail')


def children():
    token = f'dogelib-node-replay-helper-{os.getpid()}'
    with tempfile.TemporaryDirectory() as directory:
        program = pathlib.Path(directory) / 'program'
        program.write_text(f'#!/bin/sh\n{sys.executable} -c "import time; time.sleep(300)" {token} &\nsleep 300\n')
        program.chmod(0o755)
        started = time.monotonic()
        result = nb.program_reason(str(program), nb.regtest_chain()[:2], b'', time.monotonic() + 1)
        time.sleep(0.2)
        alive = subprocess.run(['pgrep', '-f', token], capture_output=True, text=True).stdout.split()
    check(str(result).startswith('error: TIMEOUT') and not alive and time.monotonic() - started < 10,
          f'a program that does not answer: {result}, and its helper survives: {alive}')
    print('ok children: at the deadline a program and its helper end, and the answer is an error')


def main() -> int:
    children()
    chains()
    candidates()
    table()
    reports()
    print(f'{len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
