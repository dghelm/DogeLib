#!/usr/bin/env python3
"""Self-test of scripts/negative_corpus.py without a program under test or a network.

Usage:
  python3 -I scripts/test_negative_corpus.py

It checks that:

- The committed `tests/conformance/cases.json` passes `negative_corpus.py check` against the committed
  expected results and their `SHA256SUMS`. Each planted fault of a copy fails it: another format, a
  malformed tag, a missing group, an added group, groups out of order, a group on E1, another
  `sha256`, another number of cases, an asset above 2 MB, assets above 25 MB, and a changed
  expected-results file. So do an asset name with the revision 1 or a leading zero, and the asset
  name of another group.
- `groups` drops a case whose request repeats an earlier one, and refuses a repeated request with
  another expectation.
- `pack` keeps the asset name of a group whose asset bytes are those of the assets file, and gives
  a changed group the next revision: `negative-<group>-2.json.xz`, then `-3`.
- The coverage of a set of groups lacks nothing when every site and condition has a case, and names
  each one that is missing, and a site outside the corpus.
- `fetch` restores a made group from a local assets directory, and fails on an asset with another
  SHA-256.
- `run` runs a made responder on a made group, and the checker passes. A responder that stalls ends
  at the deadline of `--seconds`, and SIGTERM to the command kills the responder. In both cases no
  responder remains.
- A program that starts a descendant with its own output, and then fails at once or stalls, leaves no
  descendant behind, through `scripts/case_results.py` alone and through `run`.
- `record` refuses a comparison that ran on a tree with uncommitted changes.
- The coverage does not count a case that the group no longer holds, even when its expectation stays.
- SIGTERM at the first line of `in_session` after the child starts, sent from a trace, raises `Stopped`
  through the command's own handler, and the child is dead and reaped.
"""

import copy
import hashlib
import json
import lzma
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import negative_corpus as nc  # noqa: E402
import test_case_corpus as tcc  # noqa: E402

FAILURES = []


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)


def quiet(function, *args, **kwargs):
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        return function(*args, **kwargs)


def committed() -> None:
    check(nc.check() == 0, 'the committed cases.json fails its check')
    release = json.loads(nc.ASSETS_FILE.read_text())
    big = nc.GROUP_XZ_MAX + 1
    faults = {
        'another format': lambda r: r.update(format='dogelib-corpus-assets/1'),
        'a malformed tag': lambda r: r.update(tag='a tag'),
        'a missing group': lambda r: r['groups'].pop(1),
        'an added group': lambda r: r['groups'].append(dict(r['groups'][-1], name='zz', asset='negative-zz.json.xz')),
        'groups out of order': lambda r: r['groups'].insert(0, r['groups'].pop(1)),
        'a group on E1': lambda r: r['groups'].insert(len([g for g in r['groups'] if g['name'] < 'E1-1']), dict(
            r['groups'][0], name='E1-1198521', asset='negative-E1-1198521.json.xz')),
        'another sha256': lambda r: r['groups'][0].update(sha256='00' * 32),
        'another number of cases': lambda r: r['groups'][0].update(cases=r['groups'][0]['cases'] + 1),
        'an asset above 2 MB': lambda r: r['groups'][0].update(asset_bytes=big),
        'an asset name with the revision 1': lambda r: r['groups'][0].update(
            asset=f"negative-{r['groups'][0]['name']}-1.json.xz"),
        'an asset name with a leading zero': lambda r: r['groups'][0].update(
            asset=f"negative-{r['groups'][0]['name']}-02.json.xz"),
        'the asset of another group': lambda r: r['groups'][0].update(asset=r['groups'][1]['asset']),
        'assets above 25 MB': lambda r: [g.update(asset_bytes=nc.GROUP_XZ_MAX) for g in r['groups']],
    }
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / 'cases.json'
        for name, fault in faults.items():
            if name == 'assets above 25 MB' and len(release['groups']) * nc.GROUP_XZ_MAX <= nc.TOTAL_XZ_MAX:
                continue
            changed = copy.deepcopy(release)
            fault(changed)
            path.write_text(json.dumps(changed))
            try:
                status = quiet(nc.check, None, path)
            except nc.CorpusError:
                status = 1
            check(status != 0, f'the check of cases.json passes with {name}')
        cases = pathlib.Path(directory) / 'cases'
        subprocess.run(['cp', '-r', str(nc.CASES_DIR), str(cases)], check=True)
        first = sorted(cases.glob('*/expected.jsonl'))[0]
        first.write_text(first.read_text().replace('\n', ' \n', 1))
        check(quiet(nc.check, None, nc.ASSETS_FILE, cases) != 0, 'the check passes with a changed expected-results file')
    print('ok cases.json: the committed file and its planted faults')


def repeats() -> None:
    """`distinct` drops a case whose request repeats an earlier one, and refuses one request with two
    expectations."""
    control = ({'rule': 'control'}, {'op': 'block.validate', 'blocks_hex': ['00']}, None)
    other = ({'rule': 'other'}, {'op': 'block.validate', 'blocks_hex': ['01']}, {'site': 's'})
    again = ({'rule': 'again'}, dict(control[1]), None)
    import contextlib
    import io
    with contextlib.redirect_stderr(io.StringIO()):
        check(nc.distinct('g', [control, other, again]) == [control, other], 'a repeated request stays')
        check(nc.distinct('g', [control, other]) == [control, other], 'distinct drops a case of its own request')
        try:
            nc.distinct('g', [control, (again[0], again[1], {'site': 's'})])
            check(False, 'one request with two expectations passes')
        except nc.CorpusError:
            pass
    print('ok repeats: a repeated request is dropped, and one with another expectation is refused')


def asset_names() -> None:
    """`pack` keeps the name of an asset whose bytes are published, and gives a changed group the next
    revision. `check` accepts a revision of 2 or more."""
    def group(name: str, cls: str) -> dict:
        return {'format': 'dogelib-block-cases/1', 'group': name,
                'seed': {'source': name, 'height': 1, 'hash_display': None},
                'request': {'op': 'block.validate', 'mode': 'allow_witness', 'check_pow': False,
                            'check_merkle_root': True, 'adjusted_time': 1, 'chain': [],
                            'bip34_ancestor_hex': None, 'coins': []},
                'cases': [{'case': 'control', 'class': 'Control', 'site': None, 'replace': {}, 'blocks_hex': ['00']},
                          {'case': 'x', 'class': cls, 'site': None, 'replace': {}, 'blocks_hex': ['01']}]}

    with tempfile.TemporaryDirectory() as directory:
        d = pathlib.Path(directory)
        (d / 'work' / 'groups').mkdir(parents=True)
        (d / 'cases').mkdir()
        (d / 'cases' / 'SHA256SUMS').write_text('')
        old = (nc.ASSETS_FILE, nc.CASES_DIR)
        nc.ASSETS_FILE, nc.CASES_DIR = d / 'cases.json', d / 'cases'
        args = type('Args', (), {'work': str(d / 'work'), 'assets': str(d / 'assets'), 'tag': 't'})()
        try:
            def pack() -> dict:
                for name in 'abc':
                    (d / 'work' / 'groups' / f'{name}.json').write_text(json.dumps(groups[name]))
                quiet(nc.pack, args)
                return {e['name']: e['asset'] for e in json.loads(nc.ASSETS_FILE.read_text())['groups']}

            groups = {name: group(name, 'One') for name in 'abc'}
            check(pack() == {n: f'negative-{n}.json.xz' for n in 'abc'}, 'new groups do not get the revision 1')
            groups['b'] = group('b', 'Two')
            release = json.loads(nc.ASSETS_FILE.read_text())
            release['groups'][2]['asset'] = 'negative-c-2.json.xz'
            nc.ASSETS_FILE.write_text(json.dumps(release))
            groups['c'] = group('c', 'Two')
            names = pack()
            check(names == {'a': 'negative-a.json.xz', 'b': 'negative-b-2.json.xz', 'c': 'negative-c-3.json.xz'},
                  f'pack gives the names {names}')
            check(sorted(p.name for p in (d / 'assets').iterdir()) == sorted(
                ['negative-a.json.xz', 'negative-b.json.xz', 'negative-b-2.json.xz', 'negative-c.json.xz',
                 'negative-c-3.json.xz']), 'pack writes other assets')
            check(nc.load_assets()['groups'][1]['asset'] == 'negative-b-2.json.xz', 'the revision 2 does not load')
        finally:
            nc.ASSETS_FILE, nc.CASES_DIR = old
    print('ok asset names: a published asset keeps its name, a changed group gets the next revision')


def coverage() -> None:
    with tempfile.TemporaryDirectory() as directory:
        work = pathlib.Path(directory)
        (work / 'groups').mkdir()
        (work / 'expect').mkdir()

        def write(name, op, entries, cases=None):
            names = [str(i) for i in range(len(entries))]
            (work / 'groups' / f'{name}.json').write_text(json.dumps(
                {'request': {'op': op}, 'cases': [{'case': c} for c in (names if cases is None else cases)]}))
            (work / 'expect' / f'{name}.json').write_text(json.dumps(
                {c: {'expected': e} for c, e in zip(names, entries)}))

        def entry(site, condition=None):
            return {'site': site, 'condition': condition}

        conditions = {s for s, _ in nc.BLOCK_CONDITIONS}
        block = [entry(s) for s in nc.BLOCK_SITES if s not in conditions] + [entry(s, c) for s, c in nc.BLOCK_CONDITIONS]
        write('blocks', 'block.validate', block + [None])
        write('headers', 'block.header_sequence', [entry(s) for s in nc.HEADER_SITES])
        check(nc.cover(work) == [], f'the coverage of complete groups lacks {nc.cover(work)}')
        write('blocks', 'block.validate', block[1:])
        check(nc.cover(work) == [f'the block site {block[0]["site"]}'], 'a missing block site is not named')
        write('blocks', 'block.validate', block[:-1])
        check(any('the condition' in m for m in nc.cover(work)), 'a missing condition is not named')
        write('blocks', 'block.validate', block + [entry('bad-blk-weight@3199')])
        check(nc.cover(work) == ['a site outside the corpus, bad-blk-weight@3199'], 'a site outside the corpus passes')
        kept = [str(i) for i, e in enumerate(block) if e['site'] != block[0]['site']]
        write('blocks', 'block.validate', block, cases=kept)
        found = nc.cover(work)
        check('the expectations of blocks are not those of its cases' in found
              and f'the block site {block[0]["site"]}' in found,
              'a removed case still counts for its site through its expectation')
        write('blocks', 'block.validate', block)
        write('headers', 'block.header_sequence', [entry(s) for s in nc.HEADER_SITES[1:]])
        check(nc.cover(work) == [f'the header site {nc.HEADER_SITES[0]}'], 'a missing header site is not named')
    print('ok coverage: complete groups, and each missing site and condition')


def alive(pattern: str) -> bool:
    return subprocess.run(['pgrep', '-f', pattern], capture_output=True).returncode == 0


def fetch_and_run() -> None:
    with tempfile.TemporaryDirectory() as directory:
        d = pathlib.Path(directory)
        group = tcc.write_json(d / 'made-test.json', tcc.BLOCK_GROUP)
        content = group.read_bytes()
        data = lzma.compress(content, format=lzma.FORMAT_XZ)
        (d / 'assets').mkdir()
        (d / 'assets' / 'negative-made-test.json.xz').write_bytes(data)
        entry = {'name': 'made-test', 'cases': 3, 'asset': 'negative-made-test.json.xz', 'asset_bytes': len(data),
                 'asset_sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(content),
                 'sha256': hashlib.sha256(content).hexdigest()}
        release = {'format': nc.ASSETS_FORMAT, 'repository': 'example/example', 'tag': 'test', 'groups': [entry]}
        cases = d / 'cases' / 'made-test'
        cases.mkdir(parents=True)
        tcc.write_lines(cases / 'expected.jsonl', [tcc.head(group, 'made-test')] + tcc.block_cases())
        responder = d / 'responder.py'
        responder.write_text(tcc.RESPONDER)
        answers = json.dumps(tcc.answers(tcc.BLOCK_GROUP))
        old = (nc.ASSETS_FILE, nc.CASES_DIR)
        nc.ASSETS_FILE, nc.CASES_DIR = d / 'cases.json', d / 'cases'
        try:
            nc.ASSETS_FILE.write_text(json.dumps(release))
            out = d / 'out'
            status = quiet(nc.main, ['fetch', '--assets', str(d / 'assets'), '--output', str(out)])
            check(status == 0 and (out / 'made-test.json').read_bytes() == content, 'fetch does not restore the group')
            status = quiet(nc.main, ['run', '--output', str(out), sys.executable, '-I', str(responder), 'none', answers])
            check(status == 0, 'run fails on a responder that gives the expected results')
            began = time.monotonic()
            status = quiet(nc.main, ['run', '--seconds', '3', '--output', str(out), sys.executable, '-I',
                                     str(responder), 'sleep', answers])
            check(status != 0 and time.monotonic() - began < 15, 'run does not stop a stalled responder at its deadline')
            time.sleep(0.5)
            check(not alive(f'{responder} sleep'), 'a stalled responder outlives the deadline')
            command = [sys.executable, '-I', str(ROOT / 'scripts/negative_corpus.py'), 'run', '--seconds', '60',
                       '--output', str(out), sys.executable, '-I', str(responder), 'sleep', answers]
            child = subprocess.Popen(command, env=dict(os.environ), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            for _ in range(100):
                if alive(f'{responder} sleep'):
                    break
                time.sleep(0.1)
            child.send_signal(signal.SIGTERM)
            check(child.wait(timeout=20) != 0, 'run passes after SIGTERM')
            time.sleep(0.5)
            check(not alive(f'{responder} sleep'), 'a responder outlives SIGTERM to run')
            (d / 'assets' / 'negative-made-test.json.xz').write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
            (out / 'made-test.json').unlink()
            status = quiet(nc.main, ['fetch', '--assets', str(d / 'assets'), '--output', str(out)])
            check(status != 0, 'fetch passes with a changed asset')
        finally:
            nc.ASSETS_FILE, nc.CASES_DIR = old
    print('ok fetch and run: a made group, a stalled responder, SIGTERM and a changed asset')


SPAWNER = """
import subprocess, sys, time
subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(300)', sys.argv[1]],
                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
if sys.argv[2] == 'stall':
    time.sleep(300)
sys.exit(1)
"""


def descendants() -> None:
    """A program that starts a descendant with its own output, then fails at once or stalls. Neither
    case_results.py nor negative_corpus.py run may leave the descendant alive."""
    with tempfile.TemporaryDirectory() as directory:
        d = pathlib.Path(directory)
        group = tcc.write_json(d / 'made-test.json', tcc.BLOCK_GROUP)
        spawner = d / 'spawner.py'
        spawner.write_text(SPAWNER)
        for way in ('exit', 'stall'):
            marker = f'descendant-{way}-{os.getpid()}'
            done = subprocess.run([sys.executable, '-I', str(ROOT / 'scripts/case_results.py'), '--group', str(group),
                                   '--output', str(d / 'out.jsonl'), '--timeout', '3', sys.executable, '-I',
                                   str(spawner), marker, way], capture_output=True, timeout=60)
            time.sleep(0.5)
            check(done.returncode != 0, f'case_results.py passes on a program that does not answer ({way})')
            check(not alive(marker), f'a descendant outlives case_results.py ({way})')
            subprocess.run(['pkill', '-f', marker])
        content = group.read_bytes()
        entry = {'name': 'made-test', 'cases': 3, 'asset': 'negative-made-test.json.xz', 'asset_bytes': 1,
                 'asset_sha256': '00' * 32, 'bytes': len(content), 'sha256': hashlib.sha256(content).hexdigest()}
        old = (nc.ASSETS_FILE, nc.CASES_DIR)
        nc.ASSETS_FILE, nc.CASES_DIR = d / 'cases.json', d / 'cases'
        try:
            nc.ASSETS_FILE.write_text(json.dumps({'format': nc.ASSETS_FORMAT, 'repository': 'example/example',
                                                  'tag': 'test', 'groups': [entry]}))
            (d / 'out').mkdir()
            (d / 'out' / 'made-test.json').write_bytes(content)
            for way, seconds in (('exit', '60'), ('stall', '3')):
                marker = f'descendant-run-{way}-{os.getpid()}'
                status = quiet(nc.main, ['run', '--seconds', seconds, '--output', str(d / 'out'), sys.executable, '-I',
                                         str(spawner), marker, way])
                time.sleep(0.5)
                check(status != 0, f'run passes on a program that does not answer ({way})')
                check(not alive(marker), f'a descendant outlives negative_corpus.py run ({way})')
                subprocess.run(['pkill', '-f', marker])
        finally:
            nc.ASSETS_FILE, nc.CASES_DIR = old
    print('ok descendants: a program that fails or stalls leaves no descendant behind')


def dirty_record() -> None:
    """`record` refuses a comparison that ran on a tree with uncommitted changes, before it writes."""
    import argparse
    with tempfile.TemporaryDirectory() as directory:
        d = pathlib.Path(directory)
        (d / 'core.stamp').write_text('pin ' + '0' * 40 + '\n')
        (d / 'compare.json').write_text(json.dumps({'run': {'commit': '1' * 40, 'scripts_commit': '1' * 40,
                                                            'clean': False}, 'groups': {}}))
        try:
            quiet(nc.record, argparse.Namespace(work=str(d), harness_build=str(d)))
            refused = False
        except nc.CorpusError:
            refused = True
        check(refused, 'record accepts a comparison on a tree with uncommitted changes')
        check(nc.CASES_DIR.is_dir(), 'record removed the committed expected results before it refused')
    print('ok record: a comparison on a changed tree is refused')


def signal_at_start() -> None:
    saved = {signum: signal.getsignal(signum) for signum in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT)}
    nc.stop_on_signals()
    seen = {}

    def trace(frame, event, arg):
        if frame.f_code is nc.in_session.__code__:
            def local(frame, event, arg):
                if event == 'line' and 'child' in frame.f_locals and 'pid' not in seen:
                    seen['pid'] = frame.f_locals['child'].pid
                    os.kill(os.getpid(), signal.SIGTERM)
                return local
            return local
        return None

    stopped = False
    sys.settrace(trace)
    try:
        nc.in_session([sys.executable, '-I', '-c', 'import time; time.sleep(30)'], 20)
    except nc.Stopped:
        stopped = True
    finally:
        sys.settrace(None)
        for signum, handler in saved.items():
            signal.signal(signum, handler)
    pid = seen.get('pid')
    check(pid is not None and stopped, f'in_session: SIGTERM at the start gives no Stopped ({pid}, {stopped})')
    if pid is not None:
        try:
            os.kill(pid, 0)
            os.kill(pid, signal.SIGKILL)
            check(False, 'in_session: the child survived SIGTERM at the start')
        except ProcessLookupError:
            pass
    print('ok signal at the start: in_session raises Stopped, and its child is dead')


def main() -> int:
    signal_at_start()
    committed()
    dirty_record()
    asset_names()
    repeats()
    coverage()
    fetch_and_run()
    descendants()
    for failure in FAILURES:
        print('FAIL', failure)
    if FAILURES:
        return 1
    print('PASS: the tools of the negative corpus')
    return 0


if __name__ == '__main__':
    sys.exit(main())
