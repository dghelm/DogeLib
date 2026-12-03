"""The self-test of scripts/campaign_node_blocks.py and scripts/made_chain.py, without a node.

Usage:
  python3 -I scripts/test_campaign_node_blocks.py

It checks that:

- Both genesis blocks have their pinned hashes, and the regtest chain links, meets its target and is
  the same on each build.
- The committed made mainnet chain passes `made_chain.py --check`. A changed nonce, a changed block, a
  missing height and another genesis block fail it.
- Each chain has the candidates of exit condition 2 and a control, and each candidate names its site.
- The class table has each class of section 5.3 and each site that the record names. A missing class, an
  added class, an empty row, a missing site, a missing chain, an unknown candidate and a reason without a
  citation fail. docs/campaign.md has the table that `--table` prints.
- `program_reason` reads a reason only from a response of the documented form. A null or a string verdict,
  a missing field, a wrong height, a wrong hash, a missing record, an added key, an error object and a
  rejected block below the candidate each give an error.
- A program that starts a helper and waits gives an error at the deadline, and neither survives.
- With a stand-in node whose calls are slow, the replay stops at the deadline. With a stand-in node that
  stalls and ignores SIGTERM, it stops within the deadline and the bounded cleanup. Neither node survives.
- SIGINT to the script, while a program and its helper run, stops the node, the program and the helper,
  and the script exits with a failure.
- A complete report passes `check_report`. Each missing candidate, each missing control, each other reason
  of the node, the harness or the oracle, a missing answer and a chain that the node did not accept fail it.
"""

import copy
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import campaign_node_blocks as nb  # noqa: E402
import campaign_production as cp  # noqa: E402
import made_chain as mc  # noqa: E402
import oracle_block_validate as obv  # noqa: E402

SCRIPT = pathlib.Path(__file__).resolve().parent / 'campaign_node_blocks.py'
failures = []


def check(condition, message):
    if not condition:
        failures.append(message)
        print('FAIL', message)


def alive(token: str) -> list[str]:
    return subprocess.run(['pgrep', '-f', token], capture_output=True, text=True).stdout.split()


# A stand-in dogecoind: a JSON-RPC server on the port of `-rpcport`. It keeps the submitted blocks, accepts
# each proposal, and stops on `stop`. STANDIN_MODE `slow` waits 0.1 seconds on each call. `stall` never
# answers a proposal and ignores SIGTERM, so only SIGKILL ends it.
STANDIN_NODE = r'''
import hashlib, http.server, json, os, signal, sys, time
mode = os.environ.get('STANDIN_MODE', 'normal')
if mode == 'stall':
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
port = int(next(a.split('=', 1)[1] for a in sys.argv if a.startswith('-rpcport=')))
blocks = []

class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_POST(self):
        call = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        method, params = call['method'], call['params']
        if mode == 'slow':
            time.sleep(0.1)
        if method == 'getblocktemplate' and mode == 'stall':
            time.sleep(3600)
        result = None
        if method == 'submitblock':
            blocks.append(bytes.fromhex(params[0]))
        elif method == 'getblockcount':
            result = len(blocks)
        elif method == 'getbestblockhash':
            header = blocks[-1][:80]
            result = hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()
        body = json.dumps(dict(id=call['id'], result=result, error=None)).encode()
        self.send_response(200)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)
        if method == 'stop':
            self.wfile.flush()
            os._exit(0)

http.server.HTTPServer(('127.0.0.1', port), Handler).serve_forever()
'''


def standin(directory: pathlib.Path, name: str, body: str) -> pathlib.Path:
    path = directory / name
    path.write_text(f'#!{sys.executable}\n{body}')
    path.chmod(0o755)
    return path


def valid_ok(blocks: list[bytes], reason: str | None, oracle: bool) -> dict:
    """An `ok` object of the documented form for `blocks` from the empty set: each block below the last is
    accepted, and the last has `reason`."""
    records = []
    for height, raw in enumerate(blocks):
        record = dict(height=height, hash_hex=nb.sha256d(raw[:80]).hex(),
                      hash_display=nb.sha256d(raw[:80])[::-1].hex(), valid=True, reject_reason=None, dos=None,
                      reject_code=None, changes_digest_hex='0' * 64, spent=0, created=1,
                      set_digest_hex='1' * 64 if height % obv.SET_DIGEST_INTERVAL == 0 else None,
                      set_value='8800000000' if height % obv.SET_DIGEST_INTERVAL == 0 else None)
        if oracle:
            record['diagnostic'] = None
        records.append(record)
    if reason is not None:
        records[-1].update(valid=False, reject_reason=reason, dos=100, reject_code=16, changes_digest_hex=None,
                           spent=None, created=None, set_digest_hex=None, set_value=None)
        if oracle:
            records[-1]['diagnostic'] = 'a rejection'
    return dict(blocks=records, out_of_domain_at=None, set_digest_hex='2' * 64, set_coins=1, set_value='8800000000')


def responses():
    chain = nb.regtest_chain()[:3]
    candidate = chain[-1]
    base = chain[:-1]
    blocks = base + [candidate]

    def fault(oracle, change):
        ok = valid_ok(blocks, 'bad-cb-amount', oracle)
        response = dict(id='b2', ok=ok)
        change(response, ok)
        return response

    def drop(record, key):
        del record[key]

    cases = {
        'a null verdict of the candidate': (True, lambda r, ok: ok['blocks'][-1].update(valid=None)),
        'a string verdict below the candidate': (True, lambda r, ok: ok['blocks'][0].update(valid='true')),
        'a missing field': (False, lambda r, ok: drop(ok['blocks'][-1], 'dos')),
        'a wrong height': (False, lambda r, ok: ok['blocks'][1].update(height=5)),
        'a wrong hash': (False, lambda r, ok: ok['blocks'][1].update(hash_display='00' * 32)),
        'a missing record of the harness': (False, lambda r, ok: ok['blocks'].pop(1)),
        'a missing record of the oracle': (True, lambda r, ok: ok['blocks'].pop(1)),
        'an added key': (False, lambda r, ok: r.update(extra=1)),
        'an error object': (True, lambda r, ok: r.update(error=dict(kind='refusal'))),
        'a rejected block below the candidate': (False, lambda r, ok: ok['blocks'][1].update(
            valid=False, reject_reason='bad-cb-amount', dos=100, reject_code=16, changes_digest_hex=None,
            spent=None, created=None)),
        'a harness record with a diagnostic': (False, lambda r, ok: ok['blocks'][-1].update(diagnostic='x')),
        'a score other than the score of Core\'s text': (True, lambda r, ok: ok['blocks'][-1].update(dos=10)),
    }
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        directory = pathlib.Path(directory)
        made = iter(range(1000))

        def program(response):
            """A program that answers each request line with `response`."""
            n = next(made)
            data = directory / f'response-{n}.json'
            data.write_text(json.dumps(response))
            return standin(directory, f'program-{n}',
                           f'import sys\nline = open({str(data)!r}).read()\nfor _ in sys.stdin:\n    print(line)\n')
        for oracle in (False, True):
            good = program(dict(id='b2', ok=valid_ok(blocks, 'bad-cb-amount', oracle)))
            result = nb.program_reason(str(good), base, candidate, time.monotonic() + 30, oracle)
            check(result == 'bad-cb-amount', f'a response of the documented form gives {result!r}')
            accepted = program(dict(id='b2', ok=valid_ok(blocks, None, oracle)))
            result = nb.program_reason(str(accepted), base, candidate, time.monotonic() + 30, oracle)
            check(result is None, f'an accepted candidate gives {result!r}')
        for name, (oracle, change) in cases.items():
            count += 1
            path = program(fault(oracle, change))
            result = nb.program_reason(str(path), base, candidate, time.monotonic() + 30, oracle)
            check(isinstance(result, str) and result.startswith('error:'),
                  f'{name}: program_reason gives {result!r}, not an error')
    print(f'ok responses: a response of the documented form gives its reason, and {count} faults give errors')


def children():
    token = f'dogelib-node-replay-helper-{os.getpid()}'
    with tempfile.TemporaryDirectory() as directory:
        program = pathlib.Path(directory) / 'program'
        program.write_text(f'#!/bin/sh\n{sys.executable} -c "import time; time.sleep(300)" {token} &\nsleep 300\n')
        program.chmod(0o755)
        started = time.monotonic()
        result = nb.program_reason(str(program), nb.regtest_chain()[:2], b'', time.monotonic() + 1, False)
        time.sleep(0.2)
        left = alive(token)
    check(str(result).startswith('error: TIMEOUT') and not left and time.monotonic() - started < 10,
          f'a program that does not answer: {result}, and its helper survives: {left}')
    print('ok children: at the deadline a program and its helper end, and the answer is an error')


def deadlines(chain: list[bytes]):
    """The replay on a slow and on a stalled stand-in node, each with a deadline that the replay cannot meet."""
    for mode, budget in (('slow', 1.0), ('stall', 1.5)):
        token = f'dogelib-standin-node-{mode}-{os.getpid()}'
        with tempfile.TemporaryDirectory() as directory:
            directory = pathlib.Path(directory)
            node = standin(directory, token, STANDIN_NODE)
            os.environ['STANDIN_MODE'] = mode
            started = time.monotonic()
            try:
                nb.replay('regtest', str(node), directory, None, started + budget, chain)
                outcome = 'returned'
            except TimeoutError as error:
                outcome = f'TimeoutError: {error}'
            except OSError as error:
                outcome = f'OSError: {error}'
            finally:
                del os.environ['STANDIN_MODE']
            elapsed = time.monotonic() - started
            time.sleep(0.2)
            left = alive(token)
        check(outcome.startswith(('TimeoutError', 'OSError')) and not left
              and elapsed < budget + cp.Node.STOP_BOUND + 1,
              f'a {mode} node with {budget} s: {outcome} after {elapsed:.2f} s, and survivors {left}')
        print(f'ok deadline: a {mode} node stops the replay after {elapsed:.2f} s of {budget} s, with no survivor')


def interrupt():
    """SIGINT while the harness runs: the node, the harness and its helper end, and the script fails."""
    token = f'dogelib-standin-interrupt-{os.getpid()}'
    with tempfile.TemporaryDirectory() as directory:
        directory = pathlib.Path(directory)
        node = standin(directory, f'node-{token}', STANDIN_NODE)
        ready = directory / 'harness.pid'
        harness = standin(directory, f'harness-{token}', (
            'import os, subprocess, sys, time\n'
            f'subprocess.Popen([sys.executable, "-c", "import time; time.sleep(300)", "helper-{token}"])\n'
            f'open({str(ready)!r}, "w").write(str(os.getpid()))\n'
            'time.sleep(300)\n'))
        oracle = standin(directory, f'oracle-{token}', 'import time\ntime.sleep(300)\n')
        started = time.monotonic()
        script = subprocess.Popen([sys.executable, '-I', str(SCRIPT), '--seconds', '120', '--output',
                                   str(directory / 'report.json'), str(node), str(oracle), str(harness)],
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        while not ready.exists() and time.monotonic() - started < 60 and script.poll() is None:
            time.sleep(0.05)
        reached = ready.exists()
        script.send_signal(signal.SIGINT)
        try:
            output, _ = script.communicate(timeout=cp.Node.STOP_BOUND + 10)
        except subprocess.TimeoutExpired:
            script.kill()
            output, _ = script.communicate()
        time.sleep(0.3)
        left = alive(token)
        report = json.loads((directory / 'report.json').read_text()) if (directory / 'report.json').exists() else {}
    check(reached, 'the harness did not start before the interrupt')
    check(script.returncode == 1 and not left,
          f'SIGINT: the script exits with {script.returncode}, and survivors {left}\n{output[-2000:]}')
    check(any('signal' in f for f in report.get('failures', [])), 'the report does not record the signal')
    print('ok interrupt: SIGINT stops the node, the harness and its helper, and the run fails')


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
    return regtest


def candidates(regtest):
    classes = nb.record_classes()
    for network, required in nb.REQUIRED.items():
        rows = nb.candidates(network, nb.mainnet_chain() if network == 'mainnet' else regtest[:-1])
        check({r['cls']: r['name'] for r in rows if r['required'] and r['cls']} == required,
              f'{network}: the required candidates are not those of exit condition 2')
        check(any(r['name'] == nb.CONTROLS[network] and r['cls'] is None and r['required'] for r in rows),
              f'{network}: no required control')
        check(all(r['site'].startswith(('src/', 'accepted')) for r in rows), f'{network}: a candidate without a site')
        check(all(r['cls'] is None or r['cls'] in classes for r in rows), f'{network}: a class outside section 5.3')
        check(len({r['name'] for r in rows}) == len(rows), f'{network}: two candidates with one name')
    print('ok candidates: the four required classes and a control on each chain, each with its site')


def table(regtest):
    classes = nb.record_classes()
    names = {n: {c['name'] for c in nb.candidates(n, nb.mainnet_chain() if n == 'mainnet' else regtest[:-1])}
             for n in ('mainnet', 'regtest')}
    check(len(classes) == 13 and nb.check_table(classes, nb.CLASS_TABLE, names) == [],
          f'the class table is not the table of section 5.3: {nb.check_table(classes, nb.CLASS_TABLE, names)}')
    header = dict(nb.CLASS_TABLE['Header fields'])
    del header['high-hash']
    no_chain = copy.deepcopy(nb.CLASS_TABLE)
    del no_chain['Sizes']['bad-blk-weight']['regtest']
    unknown = copy.deepcopy(nb.CLASS_TABLE)
    unknown['Witness data']['unexpected-witness']['mainnet'] = ('case', 'no-such-candidate')
    uncited = copy.deepcopy(nb.CLASS_TABLE)
    uncited['BIP30 and BIP34']['bad-cb-height']['regtest'] = ('unavailable', 'BIP34 is not active')
    faults = {
        'a missing class': {k: v for k, v in nb.CLASS_TABLE.items() if k != 'Sizes'},
        'an added class': dict(nb.CLASS_TABLE, Other={'x': nb._both('witness')}),
        'an empty row': dict(nb.CLASS_TABLE, Sizes={}),
        'a missing site': dict(nb.CLASS_TABLE, **{'Header fields': header}),
        'a missing chain': no_chain,
        'an unknown candidate': unknown,
        'a reason without a citation': uncited,
    }
    for name, changed in faults.items():
        check(nb.check_table(classes, changed, names) != [], f'{name} passes the table check')
    markdown = nb.table_markdown()
    check(markdown.count('\n') + 1 == 2 + sum(len(s) for s in nb.CLASS_TABLE.values()),
          'the printed table does not have one row for each site')
    docs = (pathlib.Path(__file__).resolve().parent.parent / 'docs/campaign.md').read_text()
    check(markdown in docs, 'docs/campaign.md does not have the table that --table prints')
    print(f'ok table: the 13 classes of section 5.3, docs/campaign.md has it, and {len(faults)} changed tables fail')


def complete_report(regtest) -> dict:
    report = {'mainnet_chain_accepted': True, 'regtest_chain_accepted': True}
    for network in ('mainnet', 'regtest'):
        chain = nb.mainnet_chain() if network == 'mainnet' else regtest[:-1]
        rows = []
        for c in nb.candidates(network, chain):
            row = {k: v for k, v in c.items() if k != 'raw'}
            row['node'] = c['expected']
            if network == 'mainnet':
                row.update(harness=c['expected'], oracle=c['expected'])
            rows.append(row)
        report[network] = rows
    return report


def reports(regtest):
    report = complete_report(regtest)
    check(nb.check_report(report) == [], f'a complete report fails: {nb.check_report(report)}')
    count = 0
    for network in ('mainnet', 'regtest'):
        named = {v for sites in nb.CLASS_TABLE.values() for e in sites.values() for k, v in [e[network]] if k == 'case'}
        for i, row in enumerate(report[network]):
            if row['required'] or row['name'] in named:
                changed = copy.deepcopy(report)
                changed[network].pop(i)
                check(nb.check_report(changed) != [], f'{network}: a report without {row["name"]!r} passes')
                count += 1
            for program in ('node', 'harness', 'oracle') if network == 'mainnet' else ('node',):
                for value in ('inconclusive-not-best-prevblk', 'bad-blk-length', None if row['expected'] else 'x',
                              'error: TIMEOUT'):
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
        check(nb.check_report(changed) != [], f'{network}: a report without its controls passes')
        changed = dict(report, **{f'{network}_chain_accepted': False})
        check(nb.check_report(changed) != [], f'{network}: a chain that the node did not accept passes')
        count += 2
    check(nb.check_report({}) != [], 'an empty report passes')
    print(f'ok reports: a complete report passes, and {count + 1} changed reports fail')


def main() -> int:
    children()
    responses()
    regtest = chains()
    deadlines(regtest)
    interrupt()
    candidates(regtest)
    table(regtest)
    reports(regtest)
    print(f'{len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
