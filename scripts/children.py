"""Start, wait for and stop the child processes of the campaign and the negative corpus.

Every script of design record 0013 that starts a program starts it here, and every one of its
entry points runs inside `guard`. The rules hold by construction:

1. SIGTERM, SIGHUP and SIGINT have one handler, `record`. It assigns the first signal to SIGNUM
   and returns. It makes no call, so it takes no lock and never raises. A signal can arrive while
   any code of the main thread holds a lock, even inside `record` itself, and the handler still
   returns. No exception can arrive between two statements of a caller.
2. `spawn` refuses to start a child outside `guard`. Under LOCK it checks for a recorded signal,
   starts the child in a session of its own, and registers it. Nothing between the start and the
   registration can raise.
3. A recorded signal is acted on only at a checkpoint, where `Stopped` is raised from ordinary
   code: in `checkpoint`, in each slice of `communicate`, `wait` and `sleep`, in `spawn`, and at the
   end of `guard`. Every wait polls SIGNUM in slices of SLICE seconds.
4. `reap` kills what is left of a child's process group and waits for the child, and `guard` reaps
   every child that is still registered when it ends. Neither checks for a signal, so a signal
   during the cleanup is recorded and does not interrupt it.

Python runs a signal handler in the main thread, whichever thread the kernel chose. So the rules
hold for the children of worker threads too: a worker sees the recorded signal at its next
checkpoint, and a child that a worker starts after the signal is refused under LOCK. The handler
runs only when the main thread runs Python code. A signal that the kernel gives to a worker does not
wake a main thread that waits without a timeout, so the main thread waits for workers only through
`results`, in slices.
"""

import concurrent.futures
import contextlib
import os
import signal
import subprocess
import threading
import time

HANDLED = (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)
# The longest time between two checkpoints of a wait of this module.
SLICE = 0.05
LOCK = threading.RLock()
CHILDREN = set()
# The first recorded signal, or None. Only `record` and `reset` assign it.
SIGNUM = None
STATE = {'depth': 0, 'previous': None}


class Stopped(BaseException):
    """A recorded signal, raised at a checkpoint. It derives from BaseException, so that a handler
    of `Exception` does not turn a stop into a result."""

    def __init__(self, signum):
        super().__init__(f'signal {signum}')
        self.signum = signum


class NoGuard(RuntimeError):
    """`spawn` outside `guard`."""


def record(signum, frame):
    """The handler of the handled signals: record the first one. It makes no call and takes no lock,
    so it returns even when the signal arrives while a lock is held. test_children.py checks that its
    body makes no call."""
    global SIGNUM
    if SIGNUM is None:
        SIGNUM = signum


def stopped() -> bool:
    return SIGNUM is not None


def checkpoint() -> None:
    """Raise Stopped if a signal was recorded."""
    signum = SIGNUM
    if signum is not None:
        raise Stopped(signum)


def guarded() -> bool:
    return STATE['depth'] > 0 and all(signal.getsignal(s) is record for s in HANDLED)


@contextlib.contextmanager
def guard():
    """Install `record` for the handled signals. On every way out of the outermost guard, reap every
    registered child, restore the previous handlers, and raise Stopped if a signal was recorded and no
    other exception is on its way out. An inner guard does nothing more."""
    outer = STATE['depth'] == 0
    if outer:
        STATE['previous'] = {s: signal.signal(s, record) for s in HANDLED}
    STATE['depth'] += 1
    leaving = None
    try:
        yield
    except BaseException as error:
        leaving = error
        raise
    finally:
        STATE['depth'] -= 1
        if outer:
            try:
                reap_all()
            finally:
                for s, handler in STATE['previous'].items():
                    signal.signal(s, handler)
                STATE['previous'] = None
            if leaving is None:
                checkpoint()


def reset() -> None:
    """Forget a recorded signal, for a test that runs several stops in one process."""
    global SIGNUM
    SIGNUM = None


def spawn(arguments, **options) -> subprocess.Popen:
    """Start `arguments` in a session of its own and register the child. Refuse outside `guard`, and
    raise Stopped after a recorded signal."""
    if not guarded():
        raise NoGuard('a child starts only inside children.guard()')
    with LOCK:
        checkpoint()
        child = subprocess.Popen(arguments, start_new_session=True, **options)
        CHILDREN.add(child)
    return child


def kill(child: subprocess.Popen, signum=signal.SIGKILL) -> None:
    """Send `signum` to the process group of a child, also after the child is reaped: a descendant can
    outlive it in the group. Linux does not give the number of a process group to a new process while
    the group has a member."""
    try:
        os.killpg(child.pid, signum)
    except (ProcessLookupError, PermissionError):
        pass


def reap(child: subprocess.Popen, grace: float = 0.0) -> None:
    """Kill what is left of the child's process group and wait for the child, then deregister it. With
    `grace`, send SIGTERM first and SIGKILL after `grace` seconds. No checkpoint: a signal during the
    cleanup is recorded and does not interrupt it."""
    try:
        if grace > 0:
            kill(child, signal.SIGTERM)
            try:
                child.wait(timeout=grace)
            except subprocess.TimeoutExpired:
                pass
        kill(child)
        child.wait()
    finally:
        with LOCK:
            CHILDREN.discard(child)


def reap_all() -> None:
    """Kill the process group of every registered child and reap each one."""
    with LOCK:
        left = list(CHILDREN)
        for child in left:
            kill(child)
    for child in left:
        reap(child)


def _sliced(call, timeout):
    """Call `call(part)` with parts of at most SLICE seconds until it returns, with a checkpoint before
    each. After `timeout` seconds, raise TimeoutExpired with the output of the last part, which holds
    what `Popen.communicate` read so far."""
    end = None if timeout is None else time.monotonic() + timeout
    last = None
    while True:
        checkpoint()
        part = SLICE if end is None else min(SLICE, end - time.monotonic())
        if part <= 0:
            raise subprocess.TimeoutExpired('child', timeout, output=last and last.output,
                                            stderr=last and last.stderr)
        try:
            return call(part)
        except subprocess.TimeoutExpired as error:
            last = error


def feed(child: subprocess.Popen, data) -> None:
    """Write `data` to the child's standard input from a thread of its own, then close it. The child's
    `stdin` becomes None, so `communicate` only reads. Before Python 3.13, a call of `communicate` that
    times out before it has written all its input never writes the rest on a later call. A child that
    ends early only stops the thread."""
    pipe, child.stdin = child.stdin, None

    def write():
        try:
            pipe.write(data)
        except (OSError, ValueError):
            pass
        finally:
            with contextlib.suppress(OSError, ValueError):
                pipe.close()
    threading.Thread(target=write, daemon=True).start()


def communicate(child: subprocess.Popen, data=None, timeout=None):
    """`child.communicate(data)` in slices of SLICE seconds, with a checkpoint before each. Raise
    TimeoutExpired after `timeout` seconds. The output of the earlier slices is kept. `feed` writes
    `data`."""
    if data is not None and child.stdin is not None:
        feed(child, data)
    return _sliced(lambda part: child.communicate(None, timeout=part), timeout)


def wait(child: subprocess.Popen, timeout=None) -> int:
    """`child.wait()` in slices, with a checkpoint before each."""
    return _sliced(lambda part: child.wait(timeout=part), timeout)


def sleep(seconds: float) -> None:
    """Sleep in slices of SLICE seconds, with a checkpoint before each and at the end."""
    end = time.monotonic() + max(0.0, seconds)
    while True:
        checkpoint()
        part = min(SLICE, end - time.monotonic())
        if part <= 0:
            return
        time.sleep(part)


def results(futures) -> list:
    """The results of `futures`, in order. The main thread waits in slices of SLICE seconds, with a
    checkpoint before each, so that a signal that the kernel gave to a worker runs its handler within a
    slice. If a future raises, wait for the others too, then raise the first error, so that no worker
    still runs when the caller's pool shuts down."""
    values, first = [], None
    for future in futures:
        while not future.done():
            checkpoint()
            concurrent.futures.wait([future], timeout=SLICE)
        try:
            values.append(future.result())
        except Exception as error:
            first = first or error
            values.append(None)
    if first is not None:
        raise first
    return values


def run(arguments, data=None, timeout=None, **options) -> subprocess.CompletedProcess:
    """Run a child to its end, capture its standard output and error, and reap it on every way out."""
    child = spawn(arguments, stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, **options)
    try:
        out, err = communicate(child, data, timeout)
    finally:
        reap(child)
    return subprocess.CompletedProcess(arguments, child.returncode, out, err)
