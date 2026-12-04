#!/usr/bin/env python3
"""Self-test of scripts/children.py: a first signal at each boundary of a child, through each entry point.

Usage:
  python3 -I scripts/test_children.py

For each of SIGTERM, SIGHUP and SIGINT, and for each boundary below, a trace in this process sends
the signal to this process when the boundary is reached:

- before spawn: the call of `children.spawn`, before its check for a recorded signal;
- before Popen: the call of `Popen.__init__` from `spawn`;
- after Popen: the return of `Popen.__init__` to `spawn`;
- before registration: the line of `spawn` that registers the child;
- on entry to cleanup: the call of `children.reap`;
- during reap: the call of `Popen.wait` from `reap`.

Each entry point starts a stand-in program, which starts a descendant in its process group:

- case runner: `case_results.main` on a made group, with a made responder;
- rejection: `campaign.execute` inside `children.guard`, as a batch of `campaign.py run` runs it;
- rejection twins: `campaign.execute` in a worker thread, as the twins of R4 run;
- triage: `campaign_triage_blocks.harness_version` inside `children.guard`;
- production replay: a `campaign_production.Node` of a stand-in node inside `children.guard`.

Each run must end in the stop. The guard raises `Stopped`, or the case runner exits with status 1,
names the signal and writes no results file. The stand-in and its descendant must be gone, and the
stand-in reaped. No child may stay registered, and the previous signal handlers must be back.

The construction also holds:

- No listed module starts a process or sets a signal handler except through `children.py`.
- `spawn` refuses outside `guard`, and `record` returns without raising.
- An input of 2 MB, larger than the pipe buffer, reaches a child that starts to read late.
"""

import ast
import concurrent.futures
import contextlib
import inspect
import io
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import campaign  # noqa: E402
import campaign_production as cp  # noqa: E402
import campaign_triage_blocks as tb  # noqa: E402
import case_results  # noqa: E402
import children  # noqa: E402
import test_campaign_node_blocks as tnb  # noqa: E402
import test_case_corpus as tcc  # noqa: E402

FAILURES = []

# The modules whose children must start through children.py, and only there.
MODULES = ['case_results', 'campaign', 'campaign_blocks', 'campaign_production', 'campaign_node_blocks',
           'campaign_triage_blocks', 'campaign_reduce_blocks', 'campaign_states', 'campaign_headers',
           'derive_states']
# The signals that every entry point must handle. The test states them, so that a module without one fails.
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
BOUNDARIES = ['before spawn', 'before Popen', 'after Popen', 'before registration', 'on entry to cleanup',
              'during reap']

STANDIN = r'''
import json, subprocess, sys
subprocess.Popen(['sleep', '30'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
if sys.argv[1] == 'respond':
    answers = json.loads(sys.argv[2])
    for position, line in enumerate(sys.stdin):
        request = json.loads(line)
        print(json.dumps({'id': request['id'], 'ok': answers[position]}), flush=True)
else:
    sys.stdin.read()
    print(json.dumps({'version': 'stand-in'}), flush=True)
'''


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)


def register_line() -> int:
    lines, first = inspect.getsourcelines(children.spawn)
    return first + next(i for i, line in enumerate(lines) if 'CHILDREN.add(child)' in line)


def tracer(boundary: str, signum: int, seen: dict):
    """A trace that sends `signum` to this process at `boundary`, once, and records each child that
    `Popen.__init__` makes for `spawn`, also one that `spawn` does not return."""
    spawn, reap = children.spawn.__code__, children.reap.__code__
    init, wait = subprocess.Popen.__init__.__code__, subprocess.Popen.wait.__code__
    line = register_line()

    def fire():
        if not seen['fired']:
            seen['fired'] = True
            os.kill(os.getpid(), signum)

    def caller(frame, code) -> bool:
        return frame.f_back is not None and frame.f_back.f_code is code

    def trace(frame, event, arg):
        code = frame.f_code
        if code is spawn:
            if boundary == 'before spawn':
                fire()

            def in_spawn(frame, event, arg):
                if event == 'line' and boundary == 'before registration' and frame.f_lineno == line:
                    fire()
                return in_spawn
            return in_spawn
        if code is init and caller(frame, spawn):
            if boundary == 'before Popen':
                fire()

            def in_init(frame, event, arg):
                if event == 'return':
                    child = frame.f_locals['self']
                    if getattr(child, 'pid', None) is not None:
                        seen['children'].append(child)
                    if boundary == 'after Popen':
                        fire()
                return in_init
            return in_init
        if code is reap and boundary == 'on entry to cleanup':
            fire()
        if code is wait and caller(frame, reap) and boundary == 'during reap':
            fire()
        return None
    return trace


def gone(child: subprocess.Popen) -> str | None:
    """None if the child is reaped and its process group is empty, else what is left. A survivor is
    killed and reaped."""
    try:
        pid, _ = os.waitpid(child.pid, os.WNOHANG)
        left = 'the stand-in is not reaped' if pid == 0 else 'the stand-in was reaped by the test'
    except ChildProcessError:
        left = None
    limit = time.monotonic() + 2
    while time.monotonic() < limit:
        try:
            os.killpg(child.pid, 0)
        except ProcessLookupError:
            break
        time.sleep(0.02)
    else:
        left = (left + '; ' if left else '') + 'its process group is not empty'
    if left:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(child.pid, signal.SIGKILL)
        with contextlib.suppress(ChildProcessError):
            os.waitpid(child.pid, 0)
    return left


def attempt(entry: str, boundary: str, signum: int, call) -> None:
    """Run `call` with the trace of `boundary` and check the end of the stop. `call` returns True when the
    entry point reports the stop, and may raise Stopped from its guard."""
    children.reset()
    before = {s: signal.getsignal(s) for s in SIGNALS}
    seen = {'fired': False, 'children': []}
    name = f'{entry}, {signal.Signals(signum).name} {boundary}'
    stopped, error = False, None
    sys.settrace(tracer(boundary, signum, seen))
    try:
        stopped = call(seen)
    except children.Stopped:
        stopped = True
    except BaseException as failure:
        error = failure
    finally:
        sys.settrace(None)
    check(seen['fired'], f'{name}: the boundary was not reached')
    check(stopped and error is None, f'{name}: the run did not end in the stop ({error!r})')
    check(children.STATE['signum'] == signum, f"{name}: the recorded signal is {children.STATE['signum']}")
    check(not children.CHILDREN, f'{name}: {len(children.CHILDREN)} children stay registered')
    check({s: signal.getsignal(s) for s in SIGNALS} == before, f'{name}: the handlers are not restored')
    for child in seen['children']:
        left = gone(child)
        check(left is None, f'{name}: {left}')
    children.reset()


def case_runner(work: pathlib.Path):
    group = tcc.write_json(work / 'group.json', tcc.BLOCK_GROUP)
    standin = work / 'standin.py'
    standin.write_text(STANDIN)
    output = work / 'results.jsonl'
    program = [sys.executable, '-I', str(standin), 'respond', json.dumps(tcc.answers(tcc.BLOCK_GROUP))]

    def call(seen):
        output.unlink(missing_ok=True)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            status = case_results.main(['--group', str(group), '--output', str(output), '--timeout', '20', *program])
        return status == 1 and not output.exists() and 'signal' in err.getvalue()
    return call


def rejection(work: pathlib.Path):
    standin = work / 'standin.py'
    standin.write_text(f'#!{sys.executable}\n{STANDIN}')
    standin.chmod(0o755)

    def call(seen):
        with children.guard():
            campaign.execute(str(standin), [{'id': 'x'}], 20)
        return False
    return call


def twins(work: pathlib.Path):
    standin = work / 'standin.py'

    def call(seen):
        trace = sys.gettrace()

        def twin():
            sys.settrace(trace)
            try:
                return campaign.execute(str(standin), [{'id': 'x'}], 20)
            finally:
                sys.settrace(None)
        with children.guard():
            with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
                pool.submit(twin).result()
        return False
    return call


def triage(work: pathlib.Path):
    standin = work / 'standin.py'

    def call(seen):
        with children.guard():
            tb.harness_version(str(standin), time.monotonic() + 20)
        return False
    return call


def production(work: pathlib.Path):
    token = f'dogelib-children-node-{os.getpid()}'
    binary = tnb.standin(work, token, tnb.STANDIN_NODE)

    def call(seen):
        directory = pathlib.Path(tempfile.mkdtemp(dir=work))
        with children.guard():
            with cp.Node(str(binary), directory, 0, 30, 'regtest', deadline=time.monotonic() + 30):
                pass
        return False
    return call


ENTRIES = {'case runner': case_runner, 'rejection': rejection, 'rejection twins': twins, 'triage': triage,
           'production replay': production}


def boundaries() -> None:
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        calls = {name: make(work) for name, make in ENTRIES.items()}
        for name, call in calls.items():
            for signum in SIGNALS:
                for boundary in BOUNDARIES:
                    attempt(name, boundary, signum, call)
    print(f'ok boundaries: {len(ENTRIES)} entry points, {len(SIGNALS)} signals and {len(BOUNDARIES)} '
          'boundaries each end in the stop, with no child left')


def construction() -> None:
    """No listed module starts a process or sets a signal handler except through children.py."""
    banned = {('subprocess', name) for name in ('Popen', 'run', 'call', 'check_call', 'check_output', 'getoutput',
                                                'getstatusoutput')}
    banned |= {('os', name) for name in ('system', 'popen', 'fork', 'forkpty', 'execv', 'execvp', 'posix_spawn',
                                         'posix_spawnp', 'spawnv', 'spawnvp')}
    banned |= {('signal', name) for name in ('signal', 'pthread_sigmask', 'setitimer', 'alarm')}
    for module in MODULES:
        path = ROOT / 'scripts' / f'{module}.py'
        tree = ast.parse(path.read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) \
                    and (node.value.id, node.attr) in banned:
                FAILURES.append(f'{module}.py:{node.lineno}: {node.value.id}.{node.attr} outside children.py')
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names] + ([node.module] if isinstance(node, ast.ImportFrom) else [])
                if any(n and n.split('.')[0] in ('multiprocessing', 'asyncio', 'pty') for n in names):
                    FAILURES.append(f'{module}.py:{node.lineno}: imports a module that starts processes')
    children.reset()
    try:
        children.spawn([sys.executable, '-c', 'pass'])
        FAILURES.append('spawn starts a child outside guard')
    except children.NoGuard:
        pass
    check(set(children.HANDLED) == set(SIGNALS), f'children.py handles {children.HANDLED}, not {SIGNALS}')
    try:
        children.record(signal.SIGTERM, None)
    except BaseException as error:
        FAILURES.append(f'record raises {error!r}')
    check(children.stopped() and children.STATE['signum'] == signal.SIGTERM, 'record does not record the signal')
    children.reset()
    with children.guard():
        check(children.guarded(), 'the guard does not install record')
        with children.guard():
            pass
        check(children.guarded(), 'an inner guard restores the handlers')
    check(not children.guarded(), 'the guard leaves record installed')
    print(f'ok construction: {len(MODULES)} modules start children and set handlers only through children.py; '
          'spawn refuses outside guard')


def large_input() -> None:
    """A request larger than the pipe buffer reaches a child that starts to read late, in bytes and in
    text. Before Python 3.13 the slices of `communicate` alone never wrote the rest of it."""
    data = 'x' * 2_000_000 + '\n'
    for text in (False, True):
        children.reset()
        with children.guard():
            child = children.spawn(['sh', '-c', 'sleep 0.3; wc -c'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=text)
            try:
                out, _ = children.communicate(child, data if text else data.encode(), timeout=20)
            except subprocess.TimeoutExpired:
                out = 'timeout'
            finally:
                children.reap(child)
        if isinstance(out, bytes):
            out = out.decode()
        check(out.strip() == '2000001', f'a large input in {"text" if text else "bytes"}: {out!r}')
    print('ok large input: 2 MB reaches a child that reads late, in bytes and in text')


def main() -> int:
    construction()
    large_input()
    boundaries()
    for failure in FAILURES:
        print('FAIL', failure)
    if FAILURES:
        return 1
    print('PASS: children.py')
    return 0


if __name__ == '__main__':
    sys.exit(main())
