"""Self-test of the triage of design record 0013, stage 4: the checks B1 and B3 and the labels of section 6.5.

Usage: python3 -I scripts/test_campaign_triage.py <dogelib-oracle> <core-oracle-trap> <core-signer>

`core-oracle-planted-set` must stand beside the trap build: `scripts/build_core_harness.sh --trap-overflow
--planted-set-fault` builds it. Its map that carries the coin set loses the coinbase flag of each entry.

The test checks, without a network:

- Exit condition 1. The search with the planted build finds a candidate on the Core side, the reducer
  reduces it, B1 gives another result with Core's CCoinsViewDB, and the label is `harness-fault`.
- B1 on a record of the unchanged trap build is `carrier-independent`. B1 with another build than the
  failure's is `not-comparable`, a carrier that fails to run gives `error`, and a version-bits state
  against Core's text is a dependence. A missing version-bits report, or one of another height, is an
  error. A request without all three carriers is `not-comparable`, and B1 after the deadline starts no
  child and records nothing. None of them is a pass.
- The version-bits states that B1 expects, and the snapshot that it writes.
- The six labels are those of the record's table, and each label has a case that gives it and a case that
  the tool refuses.
- `git ls-remote` runs in its own process group. At the deadline, git and a helper that it starts end.
- B3: the commit of `git ls-remote` decides the build. The pin build counts only when the commit is the
  pin, a planted build never counts, and B3 needs a failure that reproduces at the pin. A failure on the
  Lean side reproduces at the pin and on the build of the upstream commit.
- Every child stops at the shared deadline of section 9.3 in DOGELIB_REJECTION_DEADLINE.
"""

import argparse
import copy
import json
import os
import pathlib
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import campaign  # noqa: E402
import children  # noqa: E402
import campaign_blocks as cb  # noqa: E402
import campaign_triage_blocks as tb  # noqa: E402
import test_campaign_blocks as tcb  # noqa: E402
from campaign_reduce_blocks import condition, reduce_failure  # noqa: E402

check = tcb.check
PREMATURE = 'bad-txns-premature-spend-of-coinbase@1436'


def command(*arguments) -> tuple[int, dict | None, str]:
    """Run campaign.py, and return its status and its last JSON line, if any. The command gets the deadline of
    this test in DOGELIB_REJECTION_DEADLINE, so each of its children stops there too. At the deadline the
    whole process group of the command is killed, and the test fails."""
    left = tcb.left()
    env = dict(os.environ, **{cb.DEADLINE_ENV: str(time.time() + left)})
    process = subprocess.Popen([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), *arguments], env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = process.communicate(timeout=left)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        check(False, f'the budget of section 9.3 expired in campaign.py {arguments[0]}')
    lines = out.strip().splitlines()
    return process.returncode, json.loads(lines[-1]) if lines else None, err


def record_labels() -> list[str]:
    """The labels of the table of section 6.5 of the design record."""
    text = (ROOT / 'docs/design/0013-rejection-paths.md').read_text()
    section = text[text.index('### 6.5 Triage'):text.index('### 6.6')]
    return re.findall(r'^\| `([a-z-]+)` \|', section, re.M)
SCRATCH = ROOT / 'build/campaign'
SCRATCH.mkdir(parents=True, exist_ok=True)


def stand_in(path: pathlib.Path, harness: str, mode: str) -> str:
    """A program in the place of the harness. `db-fails`: exit 3 on a request with `coins_db`. `vb`: report
    the CSV state `failed` for every version-bits height. `no-vb`: report no version-bits state.
    `vb-height`: report each state at the height 999. Otherwise the harness's responses."""
    script = f'''import json, subprocess, sys
if sys.argv[1:]:
    sys.exit(subprocess.call([{harness!r}, *sys.argv[1:]]))
requests = [json.loads(line) for line in sys.stdin]
if {mode!r} == 'db-fails' and any('coins_db' in r for r in requests):
    sys.exit(3)
run = subprocess.run([{harness!r}], input=''.join(json.dumps(r) + '\\n' for r in requests),
                     capture_output=True, text=True, check=True)
for line in run.stdout.splitlines():
    response = json.loads(line)
    if {mode!r} == 'vb':
        for state in (response.get('ok') or {{}}).get('version_bits_states') or []:
            state['csv'] = 'failed'
    if {mode!r} == 'no-vb':
        (response.get('ok') or {{}}).pop('version_bits_states', None)
    if {mode!r} == 'vb-height':
        for state in (response.get('ok') or {{}}).get('version_bits_states') or []:
            state['height'] = 999
    print(json.dumps(response), flush=True)
'''
    source = path.with_suffix('.py')
    source.write_text(script)
    path.write_text(f'#!/bin/sh\nexec {shlex.join([sys.executable, "-I", str(source)])} "$@"\n')
    path.chmod(0o755)
    return str(path)


def unit_checks():
    """The parts of B1 and B3 that need no program."""
    labels = record_labels()
    check(labels and tuple(labels) == tb.LABELS, f'the labels of section 6.5 are {labels}, the tool has {tb.LABELS}')
    print(f'ok labels: the tool has the {len(labels)} labels of section 6.5, in order')

    def chain(mtp_time, height=20159):
        # The boundary of the next block at 20,160 is the entry at 20,159.
        return [dict(height=h, time=mtp_time, bits=0x1b00ffff) for h in range(height, height - 11, -1)]
    for time_, csv, segwit in ((tb.CSV_START - 1, 'defined', 'defined'), (tb.CSV_START, 'not-checked', 'defined'),
                               (tb.SEGWIT_START, 'not-checked', 'failed'), (tb.CSV_TIMEOUT, 'not-checked', 'failed')):
        got = tb.expected_states(chain(time_))
        check(got == dict(csv=csv, segwit=segwit), f'{time_}: {got}')
    check(tb.expected_states(chain(tb.CSV_START - 1)[:5]) == dict(csv='not-checked', segwit='not-checked'),
          'a chain without the median of its boundary gave a state')
    check(tb.expected_states([dict(height=10, time=1, bits=1)]) == dict(csv='defined', segwit='defined'),
          'the first period is not DEFINED')
    print('ok version bits: DEFINED below each start, FAILED for SegWit from its start, and not-checked for CSV '
          'from its start and for a chain without the median of its boundary')

    coins = [dict(txid_hex='11' * 32, coinbase=False, height=5,
                  outputs=[dict(n=256, value='2', script_hex='51'), dict(n=1, value='1', script_hex='51')]),
             dict(txid_hex='00' * 31 + '01', coinbase=True, height=4, outputs=[dict(n=0, value='3', script_hex='52')])]
    data = tb.coins_file_of(coins)
    points = [data[i + 1:i + 37] for i in (0, 52, 104)]   # 52 bytes for a script of one byte
    check(points == [bytes(31) + b'\x01' + bytes(4), b'\x11' * 32 + (1).to_bytes(4, 'little'),
                     b'\x11' * 32 + (256).to_bytes(4, 'little')], 'the snapshot is not in the order of the set')
    print('ok snapshot: B1 writes the coins of a request in the order of the set, outputs in index order')

    def git(stdout, status=0):
        """A stand-in git that prints `stdout` and exits with `status`."""
        path = pathlib.Path(tempfile.mkdtemp(prefix='git-', dir=SCRATCH)) / 'git'
        path.write_text(f'#!/bin/sh\nprintf %s {shlex.quote(stdout)}\nexit {status}\n')
        path.chmod(0o755)
        return str(path)
    good = tb.ls_remote(None, git(f'{campaign.PIN}\t{tb.UPSTREAM_BRANCH}\n'))
    check(good['commit'] == campaign.PIN and good['remote'] == tb.UPSTREAM_REMOTE and good['read_at'], good)
    for stdout, status in ((f'{campaign.PIN}\t{tb.UPSTREAM_BRANCH}\n', 128), ('', 0),
                           (f'{campaign.PIN}\t{tb.UPSTREAM_BRANCH}\n{"0" * 40}\t{tb.UPSTREAM_BRANCH}\n', 0),
                           (f'{campaign.PIN}\trefs/heads/master\n', 0), (f'xyz\t{tb.UPSTREAM_BRANCH}\n', 0)):
        try:
            tb.ls_remote(None, git(stdout, status))
            check(False, f'ls-remote output {stdout!r} with status {status} gave a commit')
        except tb.Refused:
            pass
    # A stand-in git that starts a helper, as git starts git-remote-https, and waits. At the deadline
    # neither may survive.
    token = f'dogelib-ls-remote-helper-{os.getpid()}'
    path = pathlib.Path(tempfile.mkdtemp(prefix='git-', dir=SCRATCH)) / 'git'
    path.write_text(f'#!/bin/sh\n{shlex.quote(sys.executable)} -c "import time; time.sleep(300)" {token} &\n'
                    'sleep 300\n')
    path.chmod(0o755)
    started = time.monotonic()
    try:
        tb.ls_remote(time.monotonic() + 1, str(path))
        check(False, 'ls-remote gave a commit from a git that did not answer')
    except tb.Refused:
        pass
    time.sleep(0.2)
    alive = subprocess.run(['pgrep', '-f', token], capture_output=True, text=True).stdout.split()
    check(not alive and time.monotonic() - started < 10,
          f'the helper of git survives the deadline of ls-remote: {alive}')
    print('ok ls-remote: one commit of 1.14-maint, or a refusal, and at the deadline git and its helper end')


def record_of(responses: dict, inputs: list, requests: list, kind='verdict', side='core') -> dict:
    return dict(format=campaign.FORMAT, plan_kind='block', plan=dict(mode='rejection', inputs=inputs),
                requests=requests, harness_requests=requests, responses=responses, timeout=60,
                **{'class': kind}, failing_side=side)


def block(valid, reason=None, dos=None, code=None):
    return {'ok': {'blocks': [dict(valid=valid, reject_reason=reason, dos=dos, reject_code=code, height=1)]}}


def label_checks():
    """Each label with a case that gives it and a case that the tool refuses."""
    plan = dict(expected=dict(reason='bad-cb-amount', dos=100, code=16))
    rejected = block(False, 'bad-cb-amount', 100, 16)
    accepted = block(True)

    def rec(lean, core, b1=None, expected=plan, op='block.validate'):
        r = record_of(dict(lean=dict(responses=[lean]), core=dict(responses=[core])), [expected], [dict(op=op)])
        if b1:
            r['triage'] = dict(replays=[dict(level='B1', outcome=b1)], label=None)
        return r

    def derivation(label, expected, **extra):
        return dict(label=label, author='self-test', citations=['src/validation.cpp:2001'],
                    expected={k: v for k, v in expected['ok']['blocks'][0].items() if k in tb.VERDICT_FIELDS},
                    **extra)
    cases = {
        'harness-fault': (rec(rejected, accepted, 'carrier-dependent'), None,
                          rec(rejected, accepted, 'carrier-independent'), None),
        'generator-fault': (rec(accepted, accepted, 'carrier-independent'), derivation('generator-fault', accepted),
                            rec(accepted, accepted, 'carrier-independent', dict(expected=None)),
                            derivation('generator-fault', accepted)),
        'dogelib-model': (rec(accepted, rejected, 'carrier-independent'), derivation('dogelib-model', rejected),
                          rec(accepted, rejected, 'error'), derivation('dogelib-model', rejected)),
        'dogelib-adapter': (rec(accepted, rejected, 'not-comparable', op='block.check'),
                            derivation('dogelib-adapter', rejected),
                            rec(accepted, rejected, 'not-comparable'), derivation('dogelib-adapter', rejected)),
        'core-candidate': (rec(rejected, accepted, 'carrier-independent'), derivation('core-candidate', rejected),
                           rec(rejected, accepted), derivation('core-candidate', rejected)),
        'core-outside-model': (rec(rejected, accepted, 'carrier-independent'),
                               derivation('core-outside-model', rejected, known_behaviour='validation.cpp:1877, '
                                          'the BIP30 exception'),
                               rec(rejected, accepted, 'carrier-independent'),
                               derivation('core-outside-model', rejected)),
    }
    check(set(cases) == set(tb.LABELS), 'a label of section 6.5 has no case')
    for name, (good, d_good, bad, d_bad) in cases.items():
        got = tb.label(good, d_good)
        check(got['label'] == name, f'{name}: {got}')
        try:
            got = tb.label(bad, d_bad)
            check(got['label'] == 'undetermined', f'{name}: the refused case gave {got}')
        except tb.Refused:
            pass
    # A harness fault from a derivation needs a cited line of the harness.
    hf = rec(rejected, accepted, 'carrier-independent')
    d = derivation('harness-fault', rejected)
    for derived, ok in ((d, False), (dict(d, citations=['harness/core/core_block_validate.inc:74']), True)):
        try:
            check(tb.label(hf, derived)['label'] == 'harness-fault' and ok, 'a harness fault without a harness line')
        except tb.Refused:
            check(not ok, 'a harness fault with a harness line was refused')
    for broken in (dict(d, citations=[]), dict(d, citations=['validation.cpp:1']), dict(d, author=''),
                   dict(d, label='unknown'), dict(d, expected={'valid': True}), dict(d, block='last')):
        try:
            tb.label(hf, broken)
            check(False, f'a derivation without its parts gave a label: {broken}')
        except tb.Refused:
            pass
    check(tb.label(hf)['label'] == 'undetermined', 'a label without evidence or derivation')
    print('ok labels: each of the six has a case that gives it and one that the tool refuses; a derivation '
          'without citations, author, label or expected fields is refused, and no evidence gives undetermined')


def b3_checks(tmp: pathlib.Path, oracle: str, harness: str, planted: str, planted_record: dict):
    """The build of B3 follows the commit of ls-remote, and a Lean failure reproduces at the pin and upstream."""
    pin_commit = dict(remote=tb.UPSTREAM_REMOTE, branch=tb.UPSTREAM_BRANCH, commit=campaign.PIN, read_at='now')
    moved = dict(pin_commit, commit='0' * 40)
    deadline = time.monotonic() + tcb.left()
    identity = tb.upstream_build(harness, pin_commit, deadline)
    check(identity['pin_build_reused'] is True and identity['revision'] == campaign.PIN, identity)
    for build, upstream, why in ((harness, moved, 'a pin build for another upstream commit'),
                                 (planted, pin_commit, 'a planted build')):
        try:
            tb.upstream_build(build, upstream, deadline)
            check(False, f'{why} counted as the upstream build')
        except tb.Refused:
            pass
    try:
        tb.b3(planted_record, oracle, harness, pin_commit, deadline)
        check(False, 'B3 ran on a failure without a pin reproduction')
    except tb.Refused:
        pass
    print('ok B3 build: the pin build counts only for the commit of the pin, and a planted build never')
    # K2 of section 10 on the Lean side: the oracle accepts a coinbase coin at depth 239 from height 145,000.
    lean = tcb.wrapper(tmp / 'K2-lean', 'K2', oracle)
    cases = [dict(case_index=0, plan=copy.deepcopy(planted_record['plan']['inputs'][0]),
                  requests=copy.deepcopy(planted_record['requests']))]
    check(any(tcb.trigger_k2(r) for r in cases[0]['requests']), 'the depth-239 case does not trigger K2')
    summary = cb.run(tcb.options(tmp / 'K2', lean, harness, 1), cases)
    check(summary['counts']['verdict'] == 1 and len(summary['saved']) == 1, summary['counts'])
    path = summary['saved'][0]
    check(json.loads(pathlib.Path(path).read_text())['failing_side'] == 'lean', 'K2 is not on the Lean side')
    status, out, err = command('replay', '--level', 'B3', path, lean, harness)
    check(status == 2 and out is None, f'B3 before the pin replay: {status} {out} {err}')
    status, out, err = command('replay', '--level', 'pin', path, lean, planted)
    check(status == 2 and out is None, f'a pin replay with the planted build: {status} {out} {err}')
    status, out, err = command('replay', '--level', 'pin', path, lean, harness)
    check(status == 0 and out['outcome'] == 'reproduced', f'pin: {status} {out} {err}')
    record = json.loads(pathlib.Path(path).read_text())
    entry = tb.b3(record, lean, harness, pin_commit, time.monotonic() + tcb.left())
    check(entry['outcome'] == 'reproduced' and entry['harness']['pin_build_reused'] and
          entry['upstream']['commit'] == campaign.PIN, entry['outcome'])
    try:
        tb.b3(record, lean, harness, moved, time.monotonic() + tcb.left())
        check(False, 'B3 used the pin build for a moved upstream commit')
    except tb.Refused:
        pass
    print(f'ok B3: a Lean failure reproduces at the pin and on the build of upstream {campaign.PIN[:7]}, which '
          'is the pin build; a moved commit needs its own build')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('oracle')
    parser.add_argument('harness')
    parser.add_argument('signer')
    args = parser.parse_args()
    oracle = str(pathlib.Path(args.oracle).resolve())
    harness = str(pathlib.Path(args.harness).resolve())
    tcb.SIGNER = str(pathlib.Path(args.signer).resolve())
    planted = str(pathlib.Path(harness).with_name('core-oracle-planted-set'))
    started = time.monotonic()
    tcb.left()
    check(pathlib.Path(planted).is_file(), f'{planted} is absent: build with --trap-overflow --planted-set-fault')
    deadline = time.monotonic() + tcb.left()
    check(tb.harness_version(planted, deadline).get('planted') == 'set-fault', 'the planted build does not name its fault')
    check('planted' not in tb.harness_version(harness, deadline), 'the trap build names a planted fault')
    unit_checks()
    label_checks()
    base = ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='triage-selftest-', dir=base) as tmp:
        tmp = pathlib.Path(tmp)
        # Exit condition 1: the search with the planted build on the directed cases of the CI seed.
        summary = cb.run(tcb.options(tmp / 'search', oracle, planted))
        saved = [(p, json.loads(pathlib.Path(p).read_text())) for p in summary['saved']]
        found = [(p, r) for p, r in saved if (r['class'], r['failing_side']) == ('verdict', 'core')
                 and r['plan']['inputs'][0]['expected'] and r['plan']['inputs'][0]['expected']['site'] == PREMATURE]
        check(found, f"the planted set fault was not found: {summary['counts']}")
        path, record = min(found, key=lambda item: item[1]['case_index'])
        clean = tcb.replay(path, oracle, harness)
        check(clean['reproduced'] is False, 'the planted candidate reproduces with the trap build')
        target, reduced = reduce_failure(path, oracle, planted, tcb.SIGNER, deadline=time.monotonic() + tcb.left())
        check(condition(reduced) == condition(record), 'the reduction changed the failure condition')
        again = tcb.replay(target, oracle, planted)
        check(again['reproduced'] is True, 'the reduced failure does not replay with the planted build')
        print(f"ok search: the planted set fault at case {record['case_index']}, {len(found)} candidates at "
              f"{PREMATURE}, reduced with label {reduced['reduction']['label']}, and the reduced failure replays "
              'with the planted build and not with the trap build')
        b1_copy = tmp / 'b1.json'
        b1_copy.write_text(target.read_text())
        status, out, err = command('replay', '--level', 'B1', str(target), oracle, planted)
        check(status == 0 and out['outcome'] == 'carrier-dependent', f'B1: {status} {out} {err}')
        agrees = out['requests'][0]['agrees_with_oracle']
        check(agrees.get('db') is True and agrees.get('map-inline') is False and agrees.get('map-file') is False,
              f'B1 carriers: {agrees}')
        status, out, err = command('triage', str(target))
        check(status == 0 and out['label'] == 'harness-fault', f'triage: {status} {out} {err}')
        stored = json.loads(target.read_text())['triage']
        check(stored['label']['label'] == 'harness-fault' and stored['replays'][-1]['level'] == 'B1', stored)
        print('ok B1: with CCoinsViewDB the planted candidate agrees with the oracle, the map with the coins in '
              'the request or in a file does not, and the label is harness-fault')
        # Not a pass: another build, a carrier that fails, and a state against Core's text.
        status, out, err = command('replay', '--level', 'B1', str(b1_copy), oracle, harness)
        check(status == 3 and out['outcome'] == 'not-comparable', f'B1 on another build: {status} {out} {err}')
        status, out, err = command('replay', '--level', 'B1', str(b1_copy), oracle,
                                   stand_in(tmp / 'db-fails', planted, 'db-fails'))
        check(status == 3 and out['outcome'] == 'error', f'B1 with a failing carrier: {status} {out} {err}')
        status, out, err = command('triage', str(b1_copy))
        check(status == 1 and out['label'] == 'undetermined', f'a label after B1 errors: {status} {out} {err}')
        # The same requests with the trap build's own responses: no candidate, and every carrier agrees.
        plain = json.loads(b1_copy.read_text())
        plain.pop('triage', None)
        run = campaign.execute(harness, plain['harness_requests'], tcb.left())
        check('error' not in run, 'the trap build failed on the reduced requests')
        plain['responses']['core'] = run
        plain_path = tmp / 'plain.json'
        plain_path.write_text(json.dumps(plain))
        status, out, err = command('replay', '--level', 'B1', str(plain_path), oracle, harness)
        check(status == 1 and out['outcome'] == 'carrier-independent' and out['requests'][0]['agree'],
              f'B1 on the trap build: {status} {out} {err}')
        check(out['requests'][0]['version_bits'] == dict(csv='agrees', segwit='agrees'), out['requests'][0])
        status, out, err = command('replay', '--level', 'B1', str(plain_path), oracle,
                                   stand_in(tmp / 'vb', harness, 'vb'))
        check(status == 0 and out['outcome'] == 'carrier-dependent' and
              out['requests'][0]['version_bits']['csv'] == 'differs', f'B1 version bits: {status} {out} {err}')
        status, out, err = command('replay', '--level', 'B1', str(plain_path), oracle,
                                   stand_in(tmp / 'no-vb', harness, 'no-vb'))
        check(status == 3 and out['outcome'] == 'error', f'B1 without a version-bits report: {status} {out} {err}')
        status, out, err = command('replay', '--level', 'B1', str(plain_path), oracle,
                                   stand_in(tmp / 'vb-height', harness, 'vb-height'))
        check(status == 3 and out['outcome'] == 'error',
              f'B1 with a version-bits state of another height: {status} {out} {err}')
        build = tb.variants
        try:
            tb.variants = lambda *a: {k: v for k, v in build(*a).items() if k != 'map-file'}
            entry = tb.b1(json.loads(plain_path.read_text()), oracle, harness, time.monotonic() + tcb.left())
        finally:
            tb.variants = build
        check(entry['outcome'] == 'not-comparable' and 'map-file' in entry['reason'],
              f'B1 without the map with a file: {entry.get("outcome")} {entry.get("reason")}')
        before = plain_path.read_text()
        try:
            tb.b1(json.loads(before), oracle, harness, time.monotonic() - 1)
            check(False, 'B1 ran after its deadline')
        except cb.DeadlineExpired:
            pass
        env = dict(os.environ, **{cb.DEADLINE_ENV: str(time.time() - 1)})
        late = subprocess.run([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'replay', '--level', 'B1',
                               str(plain_path), oracle, harness], env=env, capture_output=True, text=True,
                              timeout=tcb.left())
        check(late.returncode == 3 and not late.stdout.strip() and plain_path.read_text() == before,
              f'B1 after the deadline: {late.returncode} {late.stdout} {late.stderr}')
        header = dict(plain, plan_kind='header', harness_requests=[dict(op='block.header_sequence', id='h')])
        check(tb.b1(header, oracle, harness, time.monotonic() + tcb.left())['outcome'] == 'not-comparable',
              'B1 on a header request')
        print('ok B1 negatives: another build is not-comparable, a failing carrier is an error with no label, the '
              'trap build is carrier-independent with the expected version-bits states, a CSV state against '
              "Core's text is a dependence, a missing state or one of another height is an error, a missing carrier "
              'is not-comparable, B1 after the deadline starts no child and records nothing, and a header request '
              'is not-comparable')
        depth239 = [r for _, r in saved if r['plan']['inputs'][0]['mutations'][0]['value'] == 239
                    and r['plan']['inputs'][0]['seed'].get('height', 0) >= 145000]
        check(depth239, 'the search gave no candidate of a coinbase coin at depth 239 from height 145,000')
        b3_checks(tmp, oracle, harness, planted, depth239[0])
    print(f'0 failures ({time.monotonic() - started:.1f} s)')
    return 0


if __name__ == '__main__':
    with children.guard():
        status = main()
    sys.exit(status)
