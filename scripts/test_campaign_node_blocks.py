"""The self-test of scripts/campaign_node_blocks.py and scripts/made_chain.py, without a node.

Usage:
  python3 -I scripts/test_campaign_node_blocks.py

It checks that:

- Both genesis blocks have their pinned hashes, and the regtest chain links, meets its target and is
  the same on each build.
- The committed made mainnet chain passes `made_chain.py --check`. A changed nonce, a changed block, a
  missing height and another genesis block fail it.
- The committed mined cases pass `made_chain.py --check-cases`. A changed nonce, a changed hash, a missing
  case, cases in another order, another expected reason and another chain fail it. So do another chain path,
  and a provenance that is absent, null, empty or not exactly the approved record of the mining run: each
  field, and each script hash, missing or changed.
- Each chain has the candidates of exit condition 2 and a control, and each candidate names its site.
- The inventory holds each reject site of the tables of sections 3.2 and 3.3, 47 as the record declares,
  and they are the sites of scripts/campaign_blocks.py. A record without a row, another declared count and
  campaign_blocks without a site fail. Each class of section 5.3 has a unit.
  The table has exactly one entry for each unit and chain. Each unit removed in turn fails the table check,
  also with its candidates removed from the report. A docs table printed without it fails the docs check.
  An added unit, a missing chain, an unknown candidate, a reason without a citation and a candidate of
  another site fail.
- `program_reason` reads a reason only from a response of the documented form. A null or a string verdict,
  a missing field, a wrong height, a wrong hash, a missing record, an added key, an error object and a
  rejected block below the candidate each give an error.
- A program that starts a helper and waits gives an error at the deadline, and neither survives.
- With a stand-in node whose calls are slow, the replay stops at the deadline. With a stand-in node that
  stalls and ignores SIGTERM, it stops within the deadline and the bounded cleanup. A proposal response
  that arrives byte by byte ends at the deadline, and a stop response that does ends at the cleanup bound.
  So do both when the headers arrive at once and the body byte by byte. No node, worker thread or socket
  of a call survives.
- A call works while no thread may start, and the module has no connection object to cancel. The parser of
  the response gives the body of a complete response, and refuses a truncated, a chunked and a malformed
  one.
- SIGINT to the script, while a program and its helper run, stops the node, the program and the helper,
  and the script exits with a failure.
- scripts/test_children.py checks a first signal at each boundary of a child, also for a stand-in node of
  `campaign_production.Node`.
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
import children  # noqa: E402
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
# answers a proposal and ignores SIGTERM, so only SIGKILL ends it. `drip` sends the response to a proposal
# one byte every 0.04 seconds. `dripstop` sends the response to `stop` one byte every 0.16 seconds, does not
# stop, and ignores SIGTERM. `bodydrip` and `bodydripstop` do the same, but send the headers at once, with
# `Connection: close`, and drip the body alone.
STANDIN_NODE = r'''
import hashlib, http.server, json, os, signal, sys, time
mode = os.environ.get('STANDIN_MODE', 'normal')
if mode in ('stall', 'dripstop', 'bodydripstop'):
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
        body = json.dumps(dict(id=call['id'], result=result, error=None)).encode() + b' ' * 400
        head = b'HTTP/1.0 200 OK\r\nConnection: close\r\nContent-Length: %d\r\n\r\n' % len(body)
        delay = (0.04 if mode in ('drip', 'bodydrip') and method == 'getblocktemplate'
                 else 0.16 if mode in ('dripstop', 'bodydripstop') and method == 'stop' else 0)
        try:
            if delay and mode.startswith('body'):
                self.wfile.write(head)
                drip = body
            else:
                drip = head + body
            if delay:
                for byte in drip:
                    self.wfile.write(bytes([byte]))
                    time.sleep(delay)
            else:
                self.wfile.write(drip)
        except OSError:
            return
        if method == 'stop' and mode not in ('dripstop', 'bodydripstop'):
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


def program_children():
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
    drips()


def sockets() -> int:
    """The number of open sockets of this process."""
    return sum(os.readlink(f'/proc/self/fd/{fd}').startswith('socket:') for fd in os.listdir('/proc/self/fd')
               if os.path.exists(f'/proc/self/fd/{fd}'))


def workers() -> list[str]:
    import threading
    return [t.name for t in threading.enumerate() if t.name.startswith('node-rpc-')]


def drips():
    """A response that arrives byte by byte, before each socket timeout. The call must end at the deadline,
    and the cleanup at its own bound, also when the stop response is still arriving. In `bodydrip` and
    `bodydripstop` the headers arrive at once and HTTPConnection lets the socket go before the body. After
    the call and after the cleanup, no worker thread and no socket of the call remains."""
    for mode in ('drip', 'dripstop', 'bodydrip', 'bodydripstop'):
        token = f'dogelib-standin-node-{mode}-{os.getpid()}'
        with tempfile.TemporaryDirectory() as directory:
            directory = pathlib.Path(directory)
            binary = standin(directory, token, STANDIN_NODE)
            os.environ['STANDIN_MODE'] = mode
            outcome, call, cleanup = 'returned', 0.0, 0.0
            baseline = sockets()
            after_call = after_cleanup = None
            try:
                started = time.monotonic()
                node = cp.Node(str(binary), directory, 0, 30, 'regtest', deadline=started + 30)
                node.__enter__()
                try:
                    if mode in ('drip', 'bodydrip'):
                        node.deadline = time.monotonic() + 0.6
                        began = time.monotonic()
                        try:
                            nb.propose(node, b'\x00' * 81)
                        except TimeoutError as error:
                            outcome = f'TimeoutError: {error}'
                        call = time.monotonic() - began
                        after_call = (workers(), sockets() - baseline)
                finally:
                    began = time.monotonic()
                    node.__exit__(None, None, None)
                    cleanup = time.monotonic() - began
                    after_cleanup = (workers(), sockets() - baseline)
            finally:
                del os.environ['STANDIN_MODE']
            time.sleep(0.2)
            left = alive(token)
        if mode in ('drip', 'bodydrip'):
            check(outcome.startswith('TimeoutError') and call < 0.6 + 0.3,
                  f'{mode}: a proposal response that drips: {outcome} after {call:.2f} s of 0.6 s')
            check(after_call == ([], 0), f'{mode}: after the call, workers and sockets {after_call}')
        check(after_cleanup == ([], 0), f'{mode}: after the cleanup, workers and sockets {after_cleanup}')
        check(cleanup < cp.Node.STOP_BOUND + 0.5 and not left,
              f'{mode}: the cleanup took {cleanup:.2f} s of {cp.Node.STOP_BOUND} s, and survivors {left}')
        print(f'ok drip: a {mode} node, the call {call:.2f} s, the cleanup {cleanup:.2f} s, with no survivor')


def threadless():
    """A call runs on the caller's thread: it works while no thread may start, and the module has no
    connection object to cancel. So no schedule of a worker against a cancel can occur. The parser of
    the response accepts a complete body and refuses a truncated one."""
    import threading
    token = f'dogelib-standin-node-threadless-{os.getpid()}'
    with tempfile.TemporaryDirectory() as directory:
        directory = pathlib.Path(directory)
        binary = standin(directory, token, STANDIN_NODE)
        start = threading.Thread.start

        def refuse(self):
            raise RuntimeError('a thread started during a call')
        with cp.Node(str(binary), directory, 0, 30, 'regtest', deadline=time.monotonic() + 30) as node:
            threading.Thread.start = refuse
            try:
                count, proposal = node.rpc('getblockcount'), nb.propose(node, b'\x00' * 81)
                outcome = (count, proposal)
            except RuntimeError as error:
                outcome = str(error)
            finally:
                threading.Thread.start = start
        time.sleep(0.2)
        left = alive(token)
    check(outcome == (0, None) and not left, f'a call with no thread allowed: {outcome}, and survivors {left}')
    check(not any(hasattr(cp, name) for name in ('_Connection', 'threading')),
          'campaign_production still has a connection object to cancel or a thread')
    head = b'HTTP/1.0 200 OK\r\nContent-Length: 4\r\n\r\n'
    good = {'by length': (head + b'abcd', False, b'abcd'), 'by length, more': (head + b'abcdef', False, b'abcd'),
            'at the close': (b'HTTP/1.1 500 Error\r\n\r\nxyz', True, b'xyz'),
            'incomplete': (head + b'ab', False, None), 'no headers yet': (b'HTTP/1.0 2', False, None),
            'mixed case and optional white space': (b'HTTP/1.0 200 OK\r\ncOnTeNt-LeNgTh: \t4 \t\r\n\r\nabcd', False,
                                                    b'abcd'),
            'two equal lengths': (b'HTTP/1.0 200 OK\r\nContent-Length: 4\r\ncontent-length: 4\r\n\r\nabcd', False,
                                  b'abcd')}
    for name, (data, closed, expected) in good.items():
        check(cp.http_body(data, closed) == expected, f'http_body {name}: {cp.http_body(data, closed)!r}')
    bad = {'a truncated body': (head + b'ab', True), 'truncated headers': (b'HTTP/1.0 200 OK\r\n', True),
           'a chunked body': (b'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\n', False),
           'no status line': (b'hello\r\n\r\n', True),
           'a negative length': (b'HTTP/1.0 200 OK\r\nContent-Length: -1\r\n\r\n{}x', False),
           'a length with a plus sign': (b'HTTP/1.0 200 OK\r\nContent-Length: +2\r\n\r\n{}', False),
           'two different lengths': (b'HTTP/1.0 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\n{}x', False),
           'a header line without a colon': (b'HTTP/1.0 200 OK\r\nContent-Length: 2\r\nbroken\r\n\r\n{}', False),
           'chunked hidden by a later coding': (b'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n'
                                                b'Transfer-Encoding: identity\r\nContent-Length: 2\r\n\r\n{}', False),
           'another transfer coding': (b'HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nContent-Length: 2\r\n\r\n{}',
                                       False),
           'an empty field name': (b'HTTP/1.0 200 OK\r\n: x\r\nContent-Length: 2\r\n\r\n{}', False),
           'white space before the colon': (b'HTTP/1.0 200 OK\r\nContent-Length : 2\r\n\r\n{}', False),
           'a vertical tab before a length': (b'HTTP/1.0 200 OK\r\nContent-Length:\x0b2\r\n\r\n{}', False),
           'a no-break space before a length': (b'HTTP/1.0 200 OK\r\nContent-Length:\xa02\r\n\r\n{}', False)}
    for name, (data, closed) in bad.items():
        try:
            cp.http_body(data, closed)
            check(False, f'http_body accepts {name}')
        except OSError:
            pass
    print(f'ok threadless: a call works with no thread allowed, and http_body gives {len(good)} results and '
          f'refuses {len(bad)} responses')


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
    mined_cases()
    return regtest


def mined_cases():
    """The mined cases of the negative corpus (design record 0013, stage 5, decision 16)."""
    check(mc.check_cases(mc.CASES_DEFAULT) == 0, 'the committed mined cases fail their check')
    data = json.loads(mc.CASES_DEFAULT.read_text())
    faults = {
        'a changed nonce': lambda d: d['cases'][2].update(nonce=d['cases'][2]['nonce'] ^ 1),
        'a changed hash': lambda d: d['cases'][4].update(hash_display='00' * 32),
        'a missing case': lambda d: d['cases'].pop(5),
        'cases in another order': lambda d: d['cases'].insert(0, d['cases'].pop(1)),
        'another expected reason': lambda d: d['cases'][0].update(expected='bad-txns-vin-empty'),
        'another chain': lambda d: d.update(chain_sha256='00' * 32),
        'another chain path': lambda d: d.update(chain='tests/block/made-chain/cases.json'),
        'no chain path': lambda d: d.pop('chain'),
        'no provenance': lambda d: d.pop('provenance'),
        'a null provenance': lambda d: d.update(provenance=None),
        'an empty provenance': lambda d: d.update(provenance={}),
        'an added provenance field': lambda d: d['provenance'].update(note='x'),
        'workers 4.0': lambda d: d['provenance'].update(workers=4.0),
    }
    record = data['provenance']
    check(mc.same_json(record, mc.CASES_RECORD), 'the committed provenance is not the approved record')
    other = {'dogelib_commit': '0' * 40, 'command': record['command'] + ' ', 'workers': 3, 'nice': 0,
             'python': '3.12.12', 'machine': 'aarch64', 'date': '2026-12-05', 'seconds': 757}
    check(set(other) | {'scripts'} == set(record), 'the faults do not cover every field of the provenance')
    for key, value in other.items():
        faults[f'another {key}'] = lambda d, key=key, value=value: d['provenance'].update({key: value})
        faults[f'no {key}'] = lambda d, key=key: d['provenance'].pop(key)
    faults['no scripts'] = lambda d: d['provenance'].pop('scripts')
    for script in record['scripts']:
        faults[f'another hash of {script}'] = lambda d, script=script: d['provenance']['scripts'].update({script: '0' * 64})
        faults[f'no hash of {script}'] = lambda d, script=script: d['provenance']['scripts'].pop(script)
    with tempfile.TemporaryDirectory() as directory:
        for name, fault in faults.items():
            changed = copy.deepcopy(data)
            fault(changed)
            path = pathlib.Path(directory) / 'cases.json'
            path.write_text(json.dumps(changed))
            check(mc.check_cases(path) != 0, f'the check of the mined cases passes with {name}')
    print(f'ok mined cases: {len(data["cases"])} cases with the approved provenance, and their {len(faults)} faults')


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
    """The inventory, the table and the docs. Each unit of the inventory removed in turn fails the table
    check, also when its candidate leaves the report and the docs have the table that --table prints."""
    classes = nb.record_classes()
    units = nb.inventory()
    names = {n: {c['name'] for c in nb.candidates(n, nb.mainnet_chain() if n == 'mainnet' else regtest[:-1])}
             for n in ('mainnet', 'regtest')}
    check(len(classes) == 13 and nb.check_inventory(classes, units) == [],
          f'the inventory does not cover section 5.3: {nb.check_inventory(classes, units)}')
    sites = {**nb.cb.SITES, **nb.cb.OUT_OF_SCOPE_SITES}
    check(len(units) == 55 and all(key in units for key in sites if key not in nb.cb.CONDITIONS),
          f'the inventory does not hold each site of sections 3.2 and 3.3: {len(units)} units')
    check(nb.check_sites() == [], f'the sites differ from the record: {nb.check_sites()}')
    record = nb.RECORD.read_text()
    rows = {'a 3.3 row': '| The rejection without a reason | 2004 |',
            'a 3.2 row': '| | `bad-txns-vout-empty` | 533 | 10 | 16 |'}
    for name, row in rows.items():
        line = next(x for x in record.splitlines() if x.startswith(row))
        check(nb.check_sites(record.replace(line + '\n', '')) != [], f'the record without {name} passes the site check')
    check(nb.check_sites(record.replace('Together they have 47 reject sites', 'Together they have 46 reject sites'))
          != [], 'another declared count passes the site check')
    for key in sites:
        scripted = {k: (s[1], s[2]) for k, s in sites.items() if k != key}
        check(nb.check_sites(None, scripted) != [], f'campaign_blocks without {key} passes the site check')
    for key in ('(empty reason)@1420', 'bad-txns-nonfinal@1958', '(empty reason)@2004'):
        check(key in units, f'the inventory has no unit {key}')
    check(nb.check_table(units, nb.SITE_TABLE, names) == [], f'the table fails: {nb.check_table(units, nb.SITE_TABLE, names)}')
    docs = nb.DOCS.read_text()
    check(nb.check_docs(docs, units) == [], f'docs/campaign.md fails: {nb.check_docs(docs, units)}')
    report = complete_report(regtest)
    count = 0
    for unit in units:
        table = {k: v for k, v in nb.SITE_TABLE.items() if k != unit}
        dropped = {v for k, v in nb.SITE_TABLE[unit].values() if k == 'case'}
        still = {v for e in table.values() for k, v in e.values() if k == 'case'}
        changed = {n: [r for r in report[n] if r['name'] not in dropped - still or r['required']] for n in report
                   if n in ('mainnet', 'regtest')}
        changed.update({k: v for k, v in report.items() if k not in ('mainnet', 'regtest')})
        regenerated = docs.replace(nb.table_markdown(), nb.table_markdown(table))
        reduced = {n: {r['name'] for r in changed[n]} for n in ('mainnet', 'regtest')}
        check(nb.check_table(units, table, reduced) + nb.check_report(changed, table, units) != [],
              f'the table and the report without {unit} and its candidates pass')
        check(nb.check_docs(regenerated, units) != [], f'docs regenerated without {unit} pass')
        count += 1
    for unit in ('bad-blk-sigops@1969', 'bad-txns-vin-empty@531', 'mandatory-script-verify-flag-failed@1512'):
        check(unit in units, f'the inventory has no unit {unit}')
    no_chain = copy.deepcopy(nb.SITE_TABLE)
    del no_chain['bad-blk-weight@3199']['regtest']
    unknown = copy.deepcopy(nb.SITE_TABLE)
    unknown['unexpected-witness@3187']['mainnet'] = ('case', 'no-such-candidate')
    uncited = copy.deepcopy(nb.SITE_TABLE)
    uncited['bad-cb-height@3151: scriptSig shorter than the height push']['regtest'] = ('unavailable', 'not active')
    faults = {
        'an added unit': dict(nb.SITE_TABLE, **{'bad-other@1': nb._both('witness')}),
        'a missing chain': no_chain,
        'an unknown candidate': unknown,
        'a reason without a citation': uncited,
    }
    for name, changed in faults.items():
        check(nb.check_table(units, changed, names) != [], f'{name} passes the table check')
    other = copy.deepcopy(nb.SITE_TABLE)
    other['bad-txns-vin-empty@531'] = nb._both('vout-empty')
    check(nb.check_report(report, other, units) != [], 'a candidate of another site passes the report check')
    for c in classes:
        thin = {k: v for k, v in units.items() if c not in v['classes']}
        check(nb.check_inventory(classes, thin) != [], f'an inventory without the class {c!r} passes')
    sigops = {k: v for k, v in units.items() if v['reason'] != 'bad-blk-sigops'}
    check(nb.check_inventory(classes, sigops) != [], 'an inventory without bad-blk-sigops passes')
    print(f'ok table: {len(units)} units cover the 13 classes of section 5.3, the docs have the table, '
          f'{count} units removed in turn fail the table and the docs, and {len(faults) + 1 + len(classes) + 1} '
          'other faults fail')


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
        named = {e[network][1] for e in nb.SITE_TABLE.values() if e[network][0] == 'case'}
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
    program_children()
    responses()
    regtest = chains()
    deadlines(regtest)
    threadless()
    interrupt()
    candidates(regtest)
    table(regtest)
    reports(regtest)
    print(f'{len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    with children.guard():
        status = main()
    sys.exit(status)
