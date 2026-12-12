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
- production replay: a `campaign_production.Node` of a stand-in node inside `children.guard`;
- negative corpus: `negative_corpus.in_session` of `case_results.py` on a made group inside
  `children.guard`, as `negative_corpus.py run` runs it. The stand-in is a grandchild in a session of
  its own, and must be gone too.
- coverage search: `campaign_coverage.search` inside `children.guard`, with the stand-in in the place of
  `campaign.py`, as `core_coverage.py --campaign` runs it;
- coverage gcov: `core_coverage.gcov` inside `children.guard`, with the stand-in in the place of gcov.

Each run must end in the stop. The guard raises `Stopped`, or the case runner exits with status 1,
names the signal and writes no results file. The stand-in and its descendant must be gone, and the
stand-in reaped. No child may stay registered, and the previous signal handlers must be back.

The construction also holds:

- No listed module starts a process or sets a signal handler except through `children.py`.
- `spawn` refuses outside `guard`, and `record` returns without raising.
- The body of `record` makes no call. A first signal at each line of `children.sleep` and of a sliced
  `communicate`, and a second signal at each line of `record`, each end in the stop. Each runs in a
  process of its own, so that a deadlock fails the test at a time limit.
- SIGTERM that the kernel gives to a worker thread, while its child has 60 seconds left, stops the
  run within two seconds: the main thread waits for workers only through `children.results`.
- `campaign.run_captured` ends within its bound after a timeout, with the output read so far, when a
  descendant in a session of its own holds the output pipes.
- The matrix requires its evidence: a child observed after each boundary but the first, and the
  stand-in's descendant after a run to the end. With the observations suppressed it fails.
- An input of 2 MB, larger than the pipe buffer, reaches a child that starts to read late.
- A signal while `case_results.py` waits for its program, under `negative_corpus.in_session`, also ends
  the program, which `case_results.py` started in a session of its own.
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
import campaign_coverage as ccov  # noqa: E402
import core_coverage  # noqa: E402
import campaign_production as cp  # noqa: E402
import campaign_triage_blocks as tb  # noqa: E402
import case_results  # noqa: E402
import negative_corpus as nc  # noqa: E402
import children  # noqa: E402
import test_campaign_node_blocks as tnb  # noqa: E402
import test_case_corpus as tcc  # noqa: E402

FAILURES = []

# The modules whose children must start through children.py, and only there.
MODULES = ['case_results', 'campaign', 'campaign_blocks', 'campaign_coverage', 'campaign_production', 'campaign_node_blocks',
           'core_coverage',
           'campaign_triage_blocks', 'campaign_reduce_blocks', 'campaign_states', 'campaign_headers',
           'derive_states', 'negative_corpus', 'request_domain', 'third_program']
# The signals that every entry point must handle. The test states them, so that a module without one fails.
SIGNALS = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
BOUNDARIES = ['before spawn', 'before Popen', 'after Popen', 'before registration', 'on entry to cleanup',
              'during reap']

# The boundaries after which the stand-in has run to its end, so its descendant must have started.
COMPLETED = ('on entry to cleanup', 'during reap')
# What the negative test of the observations suppresses: 'children', 'grandchildren' or both.
SUPPRESS = set()
PIDS_ENV = 'DOGELIB_CHILDREN_PIDS'

STANDIN = r'''
import json, os, subprocess, sys, time
mode = sys.argv[1] if len(sys.argv) > 1 else ''
if mode == 'hold':
    # A descendant in a session of its own keeps the output pipes, and the stand-in stalls.
    holder = subprocess.Popen(['sleep', '30'], start_new_session=True)
    with open(sys.argv[2], 'w') as pids:
        pids.write(str(holder.pid))
    print('partial', flush=True)
    time.sleep(30)
descendant = subprocess.Popen(['sleep', '30'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL)
if os.environ.get('DOGELIB_CHILDREN_PIDS'):
    with open(os.environ['DOGELIB_CHILDREN_PIDS'], 'a') as pids:
        pids.write(f'{os.getpid()} {descendant.pid}\n')
if mode == 'stall':
    time.sleep(60)
if mode == 'respond':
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
            # Python runs the handler in the main thread. A trace in a worker thread waits until the
            # signal is recorded, so that the boundary is the point where the signal is recorded.
            limit = time.monotonic() + 2
            while not children.stopped() and time.monotonic() < limit:
                time.sleep(0.001)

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
                    if getattr(child, 'pid', None) is not None and 'children' not in SUPPRESS:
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


def dead(pid: int) -> bool:
    """True once `pid` has ended within two seconds. A survivor is killed."""
    limit = time.monotonic() + 2
    while time.monotonic() < limit:
        try:
            state = pathlib.Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0]
        except (FileNotFoundError, ProcessLookupError):
            return True
        if state in ('Z', 'X'):
            return True
        time.sleep(0.02)
    with contextlib.suppress(ProcessLookupError):
        os.kill(pid, signal.SIGKILL)
    return False


def attempt(entry: str, boundary: str, signum: int, call, grandchild: bool, pids: pathlib.Path) -> None:
    """Run `call` with the trace of `boundary` and check the end of the stop. `call` returns True when the
    entry point reports the stop, and may raise Stopped from its guard.

    The check requires its evidence. After every boundary but 'before spawn' a child must have been
    observed, and after 'before spawn' none may start. With `grandchild`, a run that reached a boundary
    of COMPLETED must report the stand-in and its descendant in `pids`. Each observed process must be
    gone."""
    children.reset()
    pids.write_text('')
    os.environ[PIDS_ENV] = str(pids)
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
        del os.environ[PIDS_ENV]
    check(seen['fired'], f'{name}: the boundary was not reached')
    check(stopped and error is None, f'{name}: the run did not end in the stop ({error!r})')
    check(children.SIGNUM == signum, f'{name}: the recorded signal is {children.SIGNUM}')
    check(not children.CHILDREN, f'{name}: {len(children.CHILDREN)} children stay registered')
    check({s: signal.getsignal(s) for s in SIGNALS} == before, f'{name}: the handlers are not restored')
    if boundary == 'before spawn':
        check(not seen['children'], f'{name}: a child started after the signal')
    else:
        check(bool(seen['children']), f'{name}: no child was observed')
    descendants = [] if 'grandchildren' in SUPPRESS else [int(p) for p in pids.read_text().split()]
    if grandchild and boundary in COMPLETED:
        check(len(descendants) >= 2, f'{name}: the stand-in reported no descendant ({descendants})')
    checked = 0
    for child in seen['children']:
        left = gone(child)
        checked += 1
        check(left is None, f'{name}: {left}')
    for pid in descendants:
        checked += 1
        check(dead(pid), f'{name}: the process {pid} of a descendant survived')
    seen['checked'] = checked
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
                children.results([pool.submit(twin)])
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


def negative(work: pathlib.Path):
    group = tcc.write_json(work / 'corpus-group.json', tcc.BLOCK_GROUP)
    standin = work / 'standin.py'
    program = [sys.executable, '-I', str(standin), 'respond', json.dumps(tcc.answers(tcc.BLOCK_GROUP))]
    command = [sys.executable, '-I', str(ROOT / 'scripts/case_results.py'), '--group', str(group),
               '--output', str(work / 'corpus-results.jsonl'), '--timeout', '20', *program]

    def call(seen):
        with children.guard():
            nc.in_session(command, 20)
        return False
    return call


def coverage_search(work: pathlib.Path):
    standin = work / 'coverage-standin.py'
    standin.write_text(STANDIN)

    def call(seen):
        saved, ccov.CAMPAIGN = ccov.CAMPAIGN, [sys.executable, '-I', str(standin)]
        try:
            with children.guard():
                ccov.search('oracle', work / 'harness', [], work / 'out', work / 'derived', time.monotonic() + 20)
        finally:
            ccov.CAMPAIGN = saved
        return False
    return call


def coverage_gcov(work: pathlib.Path):
    standin = work / 'coverage-standin.py'
    standin.write_text(STANDIN)
    build = work / 'gcov-build'
    (build / 'coverage').mkdir(parents=True, exist_ok=True)
    (build / 'coverage' / 'core_validation.gcda').write_text('counts')

    def call(seen):
        saved, core_coverage.GCOV = core_coverage.GCOV, [sys.executable, '-I', str(standin)]
        try:
            with children.guard():
                core_coverage.gcov(build, work, 20)
        finally:
            core_coverage.GCOV = saved
        return False
    return call


def grandchild() -> None:
    """A signal while `case_results.py` waits for its program, under `negative_corpus.in_session`: the
    grace SIGTERM to `case_results.py` must make it kill the program, which runs in a session of its own."""
    import threading
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        group = tcc.write_json(work / 'group.json', tcc.BLOCK_GROUP)
        standin = work / 'standin.py'
        standin.write_text(STANDIN)
        pids = work / 'grandchildren'
        pids.write_text('')
        command = [sys.executable, '-I', str(ROOT / 'scripts/case_results.py'), '--group', str(group),
                   '--output', str(work / 'results.jsonl'), '--timeout', '20', sys.executable, '-I', str(standin),
                   'stall']

        def signal_when_started():
            limit = time.monotonic() + 20
            while not pids.read_text().strip() and time.monotonic() < limit:
                time.sleep(0.02)
            os.kill(os.getpid(), signal.SIGTERM)
        children.reset()
        os.environ[PIDS_ENV] = str(pids)
        timer = threading.Thread(target=signal_when_started)
        stopped = False
        started = time.monotonic()
        try:
            with children.guard():
                timer.start()
                nc.in_session(command, 20)
        except children.Stopped:
            stopped = True
        finally:
            del os.environ[PIDS_ENV]
            timer.join()
        elapsed = time.monotonic() - started
        found = [int(p) for p in pids.read_text().split()]
        check(stopped, 'negative corpus: a signal during the program does not end in the stop')
        check(len(found) == 2, f'negative corpus: the program did not start ({found})')
        check(elapsed < 10, f'negative corpus: the stop took {elapsed:.1f} seconds')
        for pid in found:
            check(dead(pid), f'negative corpus: the process {pid} of the program survived the stop')
        children.reset()
    print('ok grandchild: a signal while case_results.py waits ends its program, in a session of its own')


# Each entry point, and whether its stand-in reports a descendant. The stand-in node does not.
ENTRIES = {'case runner': (case_runner, True), 'rejection': (rejection, True), 'rejection twins': (twins, True),
           'triage': (triage, True), 'production replay': (production, False), 'negative corpus': (negative, True),
           'coverage search': (coverage_search, True), 'coverage gcov': (coverage_gcov, True)}


def boundaries() -> None:
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        calls = {name: (make(work), grandchild) for name, (make, grandchild) in ENTRIES.items()}
        for name, (call, grandchild) in calls.items():
            for signum in SIGNALS:
                for boundary in BOUNDARIES:
                    attempt(name, boundary, signum, call, grandchild, work / 'pids')
    print(f'ok boundaries: {len(ENTRIES)} entry points, {len(SIGNALS)} signals and {len(BOUNDARIES)} '
          'boundaries each end in the stop, with each observed child and descendant gone')


def suppressed() -> None:
    """The negative test of the evidence: with the observations of children, of descendants or of both
    suppressed, the matrix of one entry point must fail at each boundary that needs them."""
    saved = list(FAILURES)
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        call = rejection(work)
        for kinds in ({'children'}, {'grandchildren'}, {'children', 'grandchildren'}):
            SUPPRESS.update(kinds)
            try:
                for boundary in BOUNDARIES:
                    del FAILURES[:]
                    attempt('rejection', boundary, signal.SIGTERM, call, True, work / 'pids')
                    needed = ('children' in kinds and boundary != 'before spawn') or \
                        ('grandchildren' in kinds and boundary in COMPLETED)
                    if needed and not FAILURES:
                        saved.append(f'{sorted(kinds)} suppressed, {boundary}: the matrix passes without evidence')
                    if not needed and FAILURES:
                        saved.append(f'{sorted(kinds)} suppressed, {boundary}: {FAILURES}')
            finally:
                SUPPRESS.clear()
    FAILURES[:] = saved
    print('ok suppressed: without the observations of children or of descendants the matrix fails')


def construction() -> None:
    """No listed module starts a process or sets a signal handler except through children.py."""
    banned = {('subprocess', name) for name in ('Popen', 'run', 'call', 'check_call', 'check_output', 'getoutput',
                                                'getstatusoutput')}
    banned |= {('os', name) for name in ('system', 'popen', 'fork', 'forkpty', 'execv', 'execvp', 'posix_spawn',
                                         'posix_spawnp', 'spawnv', 'spawnvp')}
    banned |= {('signal', name) for name in ('signal', 'pthread_sigmask', 'setitimer', 'alarm')}
    # The main thread waits for workers only through children.results.
    waits = {'result', 'as_completed'}
    for module in MODULES:
        path = ROOT / 'scripts' / f'{module}.py'
        tree = ast.parse(path.read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) \
                    and (node.value.id, node.attr) in banned:
                FAILURES.append(f'{module}.py:{node.lineno}: {node.value.id}.{node.attr} outside children.py')
            if isinstance(node, ast.Call) and isinstance(node.func, (ast.Attribute, ast.Name)) \
                    and getattr(node.func, 'attr', getattr(node.func, 'id', None)) in waits:
                FAILURES.append(f'{module}.py:{node.lineno}: a wait for a worker outside children.results')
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
    check(children.stopped() and children.SIGNUM == signal.SIGTERM, 'record does not record the signal')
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


def within(frame, code) -> bool:
    """True if `frame` is a frame of `code` or is called from one."""
    while frame is not None:
        if frame.f_code is code:
            return True
        frame = frame.f_back
    return False


def at_each_line(code, signum: int, run, cap: int, stride: int = 1) -> int:
    """For k = 0, stride, 2 * stride and on, run `run()` with a trace that sends `signum` to this process
    at the k-th line that runs in a frame of `code` or below it. Stop when a run ends before its k-th
    line, or at `cap`. Each run must end, with the signal recorded: in Stopped, or with a return after
    the last checkpoint of `code`, which leaves the stop to the next one. Return the number of runs."""
    runs = 0
    for k in range(0, cap, stride):
        state = {'lines': 0, 'fired': False}

        def local(frame, event, arg):
            if event == 'line' and not state['fired']:
                if state['lines'] == k:
                    state['fired'] = True
                    os.kill(os.getpid(), signum)
                state['lines'] += 1
            return local

        def trace(frame, event, arg):
            return local if within(frame, code) else None
        children.reset()
        sys.settrace(trace)
        stopped = False
        try:
            run()
        except children.Stopped:
            stopped = True
        finally:
            sys.settrace(None)
        if not state['fired']:
            break
        runs += 1
        if not (stopped or children.SIGNUM == signum):
            print(f'FAIL line {k}: the run ended without the stop recorded', flush=True)
            sys.exit(1)
    children.reset()
    return runs


def probe(kind: str) -> int:
    """The probes of `deadlocks`, each in a process of its own, because a deadlock never returns."""
    if kind == 'sleep':
        with children.guard():
            runs = at_each_line(children.sleep.__code__, signal.SIGTERM, lambda: children.sleep(0.3), 1000)
    elif kind == 'handler':
        def nested():
            os.kill(os.getpid(), signal.SIGTERM)
            children.checkpoint()
        with children.guard():
            runs = at_each_line(children.record.__code__, signal.SIGHUP, nested, 1000)
    elif kind == 'communicate':
        def wait():
            child = children.spawn(['sleep', '3'], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
            try:
                children.communicate(child, timeout=5)
            finally:
                children.reap(child)
        with children.guard():
            runs = at_each_line(children.communicate.__code__, signal.SIGTERM, wait, 600, 5)
    elif kind == 'drain':
        return drain_probe()
    elif kind == 'worker':
        return worker_probe()
    print(f'ok {runs}', flush=True)
    return 0 if runs else 1


def drain_probe() -> int:
    """`campaign.run_captured` on a stand-in that stalls while a descendant in a session of its own
    holds the output pipes. The call must report the timeout within its bound, keep the output read
    so far, and reap the stand-in."""
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        standin = work / 'standin.py'
        standin.write_text(f'#!{sys.executable}\n{STANDIN}')
        standin.chmod(0o755)
        holder = work / 'holder'
        capture = {}
        started = time.monotonic()
        try:
            with children.guard():
                try:
                    campaign.run_captured(str(standin), ['hold', str(holder)], '', 1.0, capture)
                    result = 'no error'
                except campaign.RunError as error:
                    result = error.code
            elapsed = time.monotonic() - started
            ok = result == 'TIMEOUT' and elapsed < 1.5 and capture.get('stdout') == 'partial\n' \
                and not children.CHILDREN
            print(f"{'ok' if ok else 'FAIL'} {result} in {elapsed:.2f} s, stdout {capture.get('stdout')!r}, "
                  f'{len(children.CHILDREN)} registered', flush=True)
        finally:
            if holder.exists() and holder.read_text():
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(int(holder.read_text()), signal.SIGKILL)
    return 0 if ok else 1


def worker_probe() -> int:
    """SIGTERM that the kernel gives to a worker thread, while its child has 60 seconds left, as the
    twins of `campaign_blocks` run. The main thread waits through `children.results`, so the handler
    runs within a slice, and the run must end in the stop within two seconds, with the child gone."""
    import threading
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        standin = work / 'standin.py'
        standin.write_text(f'#!{sys.executable}\n{STANDIN}')
        standin.chmod(0o755)
        worker = {}

        def twin():
            worker['ident'] = threading.get_ident()
            return campaign.execute(str(standin), [{'id': 'x'}], 60, ['stall'])
        stopped, started = False, None
        try:
            with children.guard():
                with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
                    future = pool.submit(twin)
                    limit = time.monotonic() + 10
                    while not children.CHILDREN and time.monotonic() < limit:
                        time.sleep(0.01)
                    child = next(iter(children.CHILDREN), None)
                    started = time.monotonic()
                    signal.pthread_kill(worker['ident'], signal.SIGTERM)
                    children.results([future])
        except children.Stopped:
            stopped = True
        elapsed = time.monotonic() - started
        ok = stopped and child is not None and elapsed < 2 and child.returncode is not None
        print(f"{'ok' if ok else 'FAIL'} stopped {stopped} in {elapsed:.2f} s, child "
              f"{'reaped' if child is not None and child.returncode is not None else child}", flush=True)
    return 0 if ok else 1


def deadlocks() -> None:
    """A first signal at each line of `children.sleep` and of a sliced `communicate`, and a second
    signal at each line of the handler, must each end in the stop. A deadlock would never return, so
    each probe runs in a process of its own with a time limit. The drain after a timeout must end in
    its bound while a descendant in another session holds the pipes."""
    for kind in ('sleep', 'handler', 'communicate', 'drain', 'worker'):
        try:
            done = subprocess.run([sys.executable, '-I', str(pathlib.Path(__file__).resolve()), '--probe', kind],
                                  capture_output=True, text=True, timeout=30)
            output = (done.stdout + done.stderr).strip()
            check(done.returncode == 0 and output.startswith('ok'), f'probe {kind}: {output[-400:]}')
            if done.returncode == 0:
                print(f'ok probe {kind}: {output.splitlines()[-1]}')
        except subprocess.TimeoutExpired:
            FAILURES.append(f'probe {kind}: no end within 30 seconds, a deadlock or a stop that waits')


def pure_handler() -> None:
    """The body of `children.record` makes no call, so it takes no lock and cannot raise."""
    tree = ast.parse(inspect.getsource(children.record))
    calls = [node for node in ast.walk(tree.body[0]) if isinstance(node, (ast.Call, ast.With, ast.Await))]
    check(not calls, f'children.record makes {len(calls)} calls: a handler must take no lock')


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == '--probe':
        return probe(sys.argv[2])
    construction()
    pure_handler()
    large_input()
    deadlocks()
    boundaries()
    suppressed()
    grandchild()
    for failure in FAILURES:
        print('FAIL', failure)
    if FAILURES:
        return 1
    print('PASS: children.py')
    return 0


if __name__ == '__main__':
    sys.exit(main())
