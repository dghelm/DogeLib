"""Self-test of the third-program mode of the campaigns (docs/core-harness.md, "Campaigns").

Usage: python3 -I scripts/test_third_campaigns.py ORACLE HARNESS_DIR

HARNESS_DIR is a build of scripts/build_core_harness.sh --trap-overflow, with core-oracle,
core-oracle-trap and core-signer. A stand-in third program forwards each request to the oracle or
to the harness and plants one fault, so the test checks the comparison, not an implementation.
The test runs `campaign.py run` for the existing requests, and the generated and rejection
campaigns in this process on a small selection of their cases:

- a correct stand-in passes, the undeclared operations are counted and never sent, and a stand-in
  with the oracle's preimages activates the preimage relation;
- a changed digest of a stream request or of the signing preflight, a changed preimage, a changed
  reason, a changed rejected position of a header and a changed twin each fail and name the pair;
- a spend verdict that all three programs change in the same way fails the generated property of
  the third program;
- a stand-in that declines its signing requests or its `block.validate` requests gives
  `unsupported_capability` counts, no failure and the status `partial`, and each property that
  needs a declined answer is unavailable;
- a third response with `ok: null` or `blocks: null` fails its property, and the references still
  complete every case and save their candidates;
- the reason of a failed property and the printed table hold no value of a response;
- a third program that exits or stalls fails, and no stand-in remains;
- `--third` with `--campaign proposal` is an invalid invocation.
"""

import argparse
import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import children  # noqa: E402
import third_program  # noqa: E402

LABEL = 'dogelib-oracle/1-stand-in'

# The stand-in third program: TARGET MODE LABEL LOG [ARGS...]. It forwards every request but
# oracle.version to TARGET in one run, appends the operation of each request that it gets to LOG and
# changes the responses by MODE. With LABEL `-` it forwards --version and oracle.version too, as a
# wrapper of a reference does.
STAND_IN = r'''
import json, subprocess, sys, time
target, mode, label, log = sys.argv[1:5]
rest = sys.argv[5:]
if mode == 'exit':
    sys.exit(3)
if rest == ['--version'] and label != '-':
    print(json.dumps({'format': label}))
    sys.exit(0)
if rest == ['--version']:
    sys.exit(subprocess.run([target, *rest]).returncode)
requests = [json.loads(line) for line in sys.stdin.read().splitlines() if line.strip()]
with open(log, 'a') as out:
    for r in requests:
        out.write(r.get('op', '?') + '\n')
if mode == 'stall':
    time.sleep(3600)
forward = [r for r in requests if label == '-' or r.get('op') != 'oracle.version']
done = subprocess.run([target, *rest], input=''.join(json.dumps(r) + '\n' for r in forward), text=True,
                      stdout=subprocess.PIPE)
answers = iter(done.stdout.splitlines())

def flip(text):
    return text[:-1] + ('0' if text[-1] != '0' else '1')

def change(r, resp):
    op, rid = r.get('op'), str(r.get('id'))
    # A third program narrower than the references declines a request with an unsupported answer.
    if ((mode == 'decline-sighash' and op == 'sighash.legacy' and '-sign-' not in rid) or
            (mode == 'decline-validate' and op == 'block.validate')):
        return {'id': r['id'], 'ok': {'result': 'unsupported', 'reason': 'outside the stand-in'}}
    ok = resp.get('ok')
    if not isinstance(ok, dict):
        return resp
    if mode == 'digest' and op == 'sighash.legacy' and '-sign-' not in rid and 'digest_hex' in ok:
        ok['digest_hex'] = flip(ok['digest_hex'])
    if mode == 'signer' and op == 'sighash.legacy' and '-sign-' in rid:
        ok['digest_hex'] = flip(ok['digest_hex'])
    if mode == 'preimage' and op == 'sighash.legacy' and 'preimage_hex' in ok:
        ok['preimage_hex'] = flip(ok['preimage_hex'])
    if mode == 'spend' and op == 'script.verify_legacy' and ok.get('result') in ('accepted', 'rejected'):
        accepted = ok['result'] == 'accepted'
        ok.update(result='rejected' if accepted else 'accepted', script_error='EVAL_FALSE' if accepted else 'OK')
    if mode == 'reason' and op == 'block.validate' and not rid.endswith(('-r3', '-r4')):
        for record in ok.get('blocks', []):
            if record.get('valid') is False:
                record['reject_reason'] = 'bad-third-reason'
    if mode == 'position' and op == 'block.header_sequence' and isinstance(ok.get('failed_at'), int):
        ok['failed_at'] += 1
    if mode == 'twin' and op == 'block.validate' and rid.endswith('-r4') and ok.get('blocks'):
        ok['blocks'][0]['changes_digest_hex'] = '00' * 32
    if mode == 'null-ok' and op == 'script.verify_legacy':
        resp['ok'] = None
    if mode == 'null-blocks' and op == 'block.validate' and not rid.endswith(('-r3', '-r4')):
        ok['blocks'] = None
    return resp

for r in requests:
    if r.get('op') == 'oracle.version' and label != '-':
        resp = {'id': r['id'], 'ok': {'format': label}}
    else:
        resp = change(r, json.loads(next(answers)))
    print(json.dumps(resp), flush=True)
'''

FAILURES = []


def check(condition, message):
    if condition:
        print(f'ok {message}')
    else:
        print(f'FAIL {message}')
        FAILURES.append(message)


def stand_in(tmp: pathlib.Path, name: str, target: str, mode: str, label: str = LABEL) -> tuple[str, pathlib.Path]:
    """An executable stand-in and the file of the operations that it got."""
    script = tmp / 'stand_in.py'
    if not script.exists():
        script.write_text(STAND_IN)
    log = tmp / f'{name}.ops'
    log.write_text('')
    path = tmp / name
    path.write_text(f'#!/bin/sh\nexec {sys.executable} -I {script} {target} {mode} {label} {log} "$@"\n')
    path.chmod(0o755)
    return str(path), log


def alive(tmp: pathlib.Path) -> list[str]:
    """The processes whose command line runs a stand-in of this test."""
    found = []
    for entry in pathlib.Path('/proc').iterdir():
        try:
            words = (entry / 'cmdline').read_bytes().split(b'\0')
        except OSError:
            continue
        if any(str(tmp).encode() in word and word.endswith(b'stand_in.py') for word in words[:3]):
            found.append(entry.name)
    return found


# ---------------------------------------------------------------------------
# The existing requests, through campaign.py run


def run_existing(tmp, name, third, ops, oracle, harness, extra=(), campaign='existing', timeout=60):
    """One `campaign.py run` with a third program. Returns the exit status, the output and the summary."""
    # The summary of a campaign stays private with its saved candidates, under build/campaign/.
    output = ROOT / 'build/campaign/third-self-test' / name
    output.mkdir(parents=True, exist_ok=True)
    summary = output / 'third-summary.json'
    summary.unlink(missing_ok=True)
    command = [sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'run', '--campaign', campaign,
               '--seed', '20261108', '--cases', '40', '--seconds', '300', '--timeout', str(timeout),
               '--batch-size', '64', '--inputs', 'signed-digests', 'signed-spends', '--output', str(output),
               '--third', third, '--third-format', LABEL, '--third-ops', ops, '--third-summary', str(summary), *extra,
               oracle, harness]
    done = subprocess.run(command, capture_output=True, text=True, timeout=900)
    document = json.loads(summary.read_text()) if summary.exists() else None
    return done.returncode, done.stdout + done.stderr, document


def existing_checks(tmp, oracle, harness):
    both = 'sighash.legacy,script.verify_legacy'
    third, log = stand_in(tmp, 'existing-correct', harness, 'correct')
    status, out, doc = run_existing(tmp, 'existing-correct', third, both, oracle, harness)
    rows = doc['operations'] if doc else {}
    check(status == 0 and doc and doc['status'] == 'complete' and doc['failed'] == 0 and
          all(rows[op]['compared'] > 0 for op in both.split(',')),
          f'existing: a correct stand-in passes with complete coverage (exit {status})')
    check(doc and rows['sighash.legacy']['pairs']['core_third']['compared'] == rows['sighash.legacy']['compared'],
          'existing: each compared digest has the pair core_third')

    third, log = stand_in(tmp, 'existing-subset', harness, 'correct')
    status, out, doc = run_existing(tmp, 'existing-subset', third, 'sighash.legacy', oracle, harness)
    got = set(log.read_text().split())
    verify = doc['operations'].get('script.verify_legacy', {}) if doc else {}
    check(status == 0 and doc['status'] == 'partial' and verify.get('unsupported_operation', 0) > 0 and
          verify['unsupported_operation'] == verify['available'] and got == {'oracle.version', 'sighash.legacy'},
          f'existing: an undeclared operation is counted, never sent, and the run is partial (got {sorted(got)})')

    third, _ = stand_in(tmp, 'existing-digest', harness, 'digest')
    status, out, doc = run_existing(tmp, 'existing-digest', third, both, oracle, harness)
    messages = [f['message'] for f in doc['failures']] if doc else []
    check(status == 1 and doc['status'] == 'failed' and any('lean_third' in m for m in messages),
          f'existing: a changed digest fails and names the pair (exit {status})')
    check('digest_hex' not in out and 'tx_hex' not in out,
          'existing: the public output of a failure holds no request or response')

    third, _ = stand_in(tmp, 'existing-preimages', oracle, 'correct')
    status, out, doc = run_existing(tmp, 'existing-preimages', third, both, oracle, harness)
    preimages = doc['operations']['sighash.legacy'].get('metadata', {}).get('preimages', 0) if doc else 0
    check(status == 0 and preimages > 0, f'existing: supplied preimages are checked and pass ({preimages})')

    third, _ = stand_in(tmp, 'existing-preimage', oracle, 'preimage')
    status, out, doc = run_existing(tmp, 'existing-preimage', third, both, oracle, harness)
    check(status == 1 and doc and any(f['code'] == 'THIRD_PROJECTION' for f in doc['failures']),
          f'existing: a changed preimage fails (exit {status})')

    third, _ = stand_in(tmp, 'existing-exit', harness, 'exit')
    status, out, doc = run_existing(tmp, 'existing-exit', third, both, oracle, harness)
    check(status == 1 and doc and doc['status'] == 'failed' and any(f['code'] == 'EXIT' for f in doc['failures']),
          f'existing: a third program that exits with status 3 fails (exit {status})')

    third, _ = stand_in(tmp, 'existing-stall', harness, 'stall')
    started = time.monotonic()
    status, out, doc = run_existing(tmp, 'existing-stall', third, both, oracle, harness, timeout=5)
    check(status == 1 and doc and any(f['code'] == 'TIMEOUT' for f in doc['failures']) and
          time.monotonic() - started < 120, f'existing: a third program that stalls fails at the time limit (exit {status})')
    check(not alive(tmp), 'existing: no stand-in remains')

    third, _ = stand_in(tmp, 'outside', harness, 'correct')
    status, out, doc = run_existing(tmp, 'outside', third, both, oracle, harness,
                                    extra=['--third-summary', str(tmp / 'outside.json')])
    check(status == 2 and not (tmp / 'outside.json').exists(),
          f'existing: a summary outside build/campaign/ is an invalid invocation (exit {status})')

    third, _ = stand_in(tmp, 'proposal', harness, 'correct')
    status, out, doc = run_existing(tmp, 'proposal', third, both, oracle, harness, campaign='proposal')
    check(status == 2 and doc is None, f'proposal: --third is an invalid invocation (exit {status})')


# ---------------------------------------------------------------------------
# The generated campaign, in this process


def generated_run(tmp, name, oracle, harness, signer, third_target, mode, ops, cases):
    """`campaign.run_campaign` on generated plans with a third program. Returns the summary and the Third."""
    import campaign
    third_path, log = stand_in(tmp, f'generated-{name}', third_target, mode)
    third = third_program.Third(third_path, LABEL, ops.split(','), tmp / f'generated-{name}.json', driver='campaign')
    third.private = True
    args = argparse.Namespace(campaign='generated', seed=20261108, cases=len(cases), seconds=600, timeout=60,
                              batch_size=64, inputs=None, output=str(tmp / 'runs' / name), oracle=oracle,
                              harness=harness, signer=signer)
    with children.guard():
        third.handshake(60)
        summary = campaign.run_campaign(args, cases=copy.deepcopy(cases), revisions=dict(versions={}), third=third)
    return summary, third, log


def properties(third) -> dict:
    found = {}
    for entry in third.coverage.properties:
        found.setdefault(entry['name'], {}).setdefault(entry['state'], 0)
        found[entry['name']][entry['state']] += entry['count']
    return found


def generated_checks(tmp, oracle, harness, signer):
    from campaign import GENERATED_PROPERTY, PREIMAGE_PROPERTY
    from campaign_generator import plans
    cases = [dict(plan=p) for p in plans(20261108, 40)]
    both = 'sighash.legacy,script.verify_legacy'
    summary, third, _ = generated_run(tmp, 'correct', oracle, harness, signer, harness, 'correct', both, cases)
    found = properties(third)
    rows = third.coverage.rows
    check(summary['failures'] == 0 and third.failure_count == 0 and found[GENERATED_PROPERTY].get('passed', 0) > 0 and
          set(found[GENERATED_PROPERTY]) == {'passed'} and rows['sighash.legacy']['signer_digest']['compared'] > 0,
          f'generated: a correct stand-in passes the generated property and the signing preflight ({found})')
    check(set(found.get(PREIMAGE_PROPERTY, {})) == {'unavailable'},
          'generated: without preimages the preimage relation is unavailable and the digest checks stay')

    summary, third, _ = generated_run(tmp, 'preimages', oracle, harness, signer, oracle, 'correct', both, cases)
    found = properties(third)
    check(third.failure_count == 0 and found.get(PREIMAGE_PROPERTY, {}).get('passed', 0) > 0,
          f'generated: supplied preimages activate the preimage relation ({found.get(PREIMAGE_PROPERTY)})')

    summary, third, log = generated_run(tmp, 'subset', oracle, harness, signer, harness, 'correct', 'sighash.legacy', cases)
    found = properties(third)
    check(third.failure_count == 0 and set(found[GENERATED_PROPERTY]) == {'unavailable'} and
          'script.verify_legacy' not in log.read_text().split() and third.status(0) == 'partial',
          'generated: without script.verify_legacy the generated property is unavailable')

    summary, third, _ = generated_run(tmp, 'signer', oracle, harness, signer, harness, 'signer', both, cases)
    check(third.failure_count > 0 and rows_failed(third, 'sighash.legacy', 'signer_digest') > 0 and
          rows_failed(third, 'sighash.legacy', 'stream') == 0,
          'generated: a changed digest of the signing preflight fails in its phase')

    summary, third, _ = generated_run(tmp, 'digest', oracle, harness, signer, harness, 'digest', both, cases)
    check(rows_failed(third, 'sighash.legacy', 'stream') > 0 and properties(third)[GENERATED_PROPERTY].get('failed', 0) > 0,
          'generated: a changed digest of a spend fails the stream and the generated property')

    # The same wrong spend verdict in all three programs: the comparisons pass, the property fails.
    lean, _ = stand_in(tmp, 'generated-lean-spend', oracle, 'spend', '-')
    core, _ = stand_in(tmp, 'generated-core-spend', harness, 'spend', '-')
    summary, third, _ = generated_run(tmp, 'spend', lean, core, signer, harness, 'spend', both, cases)
    check(summary['counts']['verdict'] > 0 and third.coverage.properties and
          properties(third)[GENERATED_PROPERTY].get('failed', 0) > 0 and
          rows_failed(third, 'script.verify_legacy', 'stream') == 0,
          'generated: a verdict shared with both references fails the independent property')
    saved = summary['saved']

    # Declined signing requests: no pair is compared, and the generated property, which reads every
    # digest, is unavailable. The signing preflight stays compared.
    summary, third, _ = generated_run(tmp, 'decline', oracle, harness, signer, harness, 'decline-sighash', both, cases)
    found, row = properties(third), third.coverage.rows['sighash.legacy']['stream']
    check(third.failure_count == 0 and set(found[GENERATED_PROPERTY]) == {'unavailable'} and
          row['unsupported_capability'] > 0 and row['compared'] == 0 and
          third.coverage.rows['sighash.legacy']['signer_digest']['compared'] > 0 and third.status(0) == 'partial',
          f'generated: declined signing requests make the generated property unavailable ({found}, {row})')

    # A third response with `ok: null` fails the comparison and the property. The references still
    # complete every case and save each of their candidates.
    summary, third, _ = generated_run(tmp, 'null-ok', lean, core, signer, harness, 'null-ok', both, cases)
    found = properties(third)
    check(summary['completed'] == len(cases) and len(summary['saved']) == len(saved) > 0 and
          (pathlib.Path(summary['output']) / 'summary.json').exists() and
          found[GENERATED_PROPERTY].get('failed', 0) > 0 and any(f['code'] == 'MALFORMED' for f in third.failures),
          f"generated: ok null of the third program fails its property and keeps the references' "
          f"{len(summary['saved'])} saved candidates")


def rows_failed(third, op, phase) -> int:
    return third.coverage.rows.get(op, {}).get(phase, {}).get('failed', 0)


# ---------------------------------------------------------------------------
# The rejection search, in this process


def rejection_cases() -> list[dict]:
    """Directed cases of the CI seed that need neither the signer nor a derived state: the header cases,
    and the first cases of each other operation."""
    import campaign_blocks as cb
    cases, taken = [], {}
    for p in cb.directed_plans():
        if p['seed'] and p['seed'].get('kind') == 'derived':
            continue
        limit = 40 if p['op'] in ('block.header_sequence', 'block.validate') else 6
        if taken.get(p['op'], 0) >= limit:
            continue
        try:
            requests = cb.build(p)
        except cb.NeedSignatures:
            continue
        cb.check_plan(p, requests)
        taken[p['op']] = taken.get(p['op'], 0) + 1
        cases.append({'plan': p, 'requests': requests})
    for i, case in enumerate(cases):
        case['case_index'] = i
        for j, r in enumerate(case['requests']):
            r['id'] = f'rejection-{i}-{j}'
    return cases


REJECTION_OPS = ('tx.check,block.check,block.contextual_check,block.contextual_check_body,'
                 'block.validate,block.header_sequence')


def rejection_run(tmp, name, oracle, harness, target, mode, cases, ops=REJECTION_OPS):
    import campaign_blocks as cb
    third_path, log = stand_in(tmp, f'rejection-{name}', target, mode)
    third = third_program.Third(third_path, LABEL, ops.split(','), tmp / f'rejection-{name}.json', driver='campaign')
    third.private = True
    args = argparse.Namespace(campaign='rejection', seed=20261130, cases=len(cases), seconds=900, timeout=120,
                              batch_size=64, output=str(tmp / 'runs' / name), oracle=oracle, harness=harness,
                              signer=None, twins=True, jobs=4)
    with children.guard():
        third.handshake(60)
        summary = cb.run(args, copy.deepcopy(cases), revisions=dict(versions={}), third=third)
    return summary, third, log


def rejection_checks(tmp, oracle, harness):
    from campaign_blocks import THIRD_PROPERTIES as P
    cases = rejection_cases()
    trap = harness
    summary, third, _ = rejection_run(tmp, 'correct', oracle, trap, trap, 'correct', cases)
    found = properties(third)
    rows = third.coverage.rows
    check(summary['failures'] == 0 and third.failure_count == 0 and third.coverage.compared() > 0 and
          all(set(found.get(P[k], {})) == {'passed'} for k in ('R2', 'TEXT', 'R4')) and
          rows['block.validate']['twin']['compared'] > 0,
          f'rejection: a correct stand-in passes R2, the table of sites and R4 on {len(cases)} cases ({found})')

    summary, third, _ = rejection_run(tmp, 'diagnostics', oracle, trap, oracle, 'correct', cases)
    paths = third.workload.get('diagnostic_paths', {})
    check(third.failure_count == 0 and paths.get('inventory_reached', 0) > 0,
          f"rejection: the oracle's diagnostics map to {paths.get('inventory_reached')} paths of the inventory, "
          'reported apart from the references')

    summary, third, _ = rejection_run(tmp, 'reason', oracle, trap, trap, 'reason', cases)
    messages = [f['message'] for f in third.failures]
    check(properties(third)[P['R2']].get('failed', 0) > 0 and any('lean_third' in m for m in messages) and
          summary['failures'] == 0, 'rejection: a changed reason fails R2 and names the pair, and the references pass')

    summary, third, _ = rejection_run(tmp, 'position', oracle, trap, trap, 'position', cases)
    check(properties(third)[P['R2']].get('failed', 0) > 0 and rows_failed(third, 'block.header_sequence', 'stream') > 0,
          'rejection: a changed rejected position of a header fails')
    reasons = {e['reason'] for e in third.coverage.properties if e['state'] == 'failed'}
    lines = [line for line in third.coverage.table(reasons=not third.private) if line.strip().startswith('property ')]
    check(reasons == {'the third response breaks the property'} and lines and
          all(line.endswith((' passed', ' failed', ' unavailable')) for line in lines),
          f'rejection: the reason of a failed property and the printed table hold no response value ({reasons})')

    summary, third, _ = rejection_run(tmp, 'null-blocks', oracle, trap, trap, 'null-blocks', cases)
    found = properties(third)
    check(summary['completed'] == len(cases) and summary['failures'] == 0 and
          (pathlib.Path(summary['output']) / 'summary.json').exists() and
          found[P['R2']].get('failed', 0) > 0 and any(f['code'] == 'MALFORMED' for f in third.failures),
          'rejection: blocks null of the third program fails R2, and the references complete every case')

    summary, third, _ = rejection_run(tmp, 'twin', oracle, trap, trap, 'twin', cases)
    check(properties(third)[P['R4']].get('failed', 0) > 0 and rows_failed(third, 'block.validate', 'twin') > 0 and
          rows_failed(third, 'block.validate', 'stream') == 0, 'rejection: a changed twin fails R4 in the phase twin')

    # Declined block.validate requests: R2 and R4 of those cases are unavailable, and nothing fails.
    summary, third, _ = rejection_run(tmp, 'decline', oracle, trap, trap, 'decline-validate', cases)
    found = properties(third)
    row = third.coverage.rows['block.validate']['stream']
    check(third.failure_count == 0 and summary['failures'] == 0 and row['unsupported_capability'] > 0 and
          row['compared'] == 0 and found[P['R2']].get('unavailable', 0) > 0 and
          set(found.get(P['R4'], {})) == {'unavailable'} and set(found[P['TEXT']]) == {'passed'} and
          third.status(0) == 'partial',
          f'rejection: declined block.validate requests make R2 and R4 of their cases unavailable ({found}, {row})')

    summary, third, log = rejection_run(tmp, 'subset', oracle, trap, trap, 'correct', cases,
                                        ops='block.header_sequence')
    found = properties(third)
    check(third.failure_count == 0 and set(found[P['R4']]) == {'unavailable'} and
          'block.validate' not in log.read_text().split() and third.status(0) == 'partial',
          'rejection: without block.validate, R2 and R4 of its cases are unavailable and nothing is sent')


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('oracle')
    parser.add_argument('harness_dir')
    args = parser.parse_args()
    oracle = str(pathlib.Path(args.oracle).resolve())
    build = pathlib.Path(args.harness_dir).resolve()
    harness, trap, signer = (str(build / name) for name in ('core-oracle', 'core-oracle-trap', 'core-signer'))
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='third-campaigns-') as name:
        tmp = pathlib.Path(name)
        existing_checks(tmp, oracle, harness)
        generated_checks(tmp, oracle, harness, signer)
        rejection_checks(tmp, oracle, trap)
        check(not alive(tmp), 'no stand-in remains')
    print(f'{len(FAILURES)} failures in {time.monotonic() - started:.0f} seconds')
    return 1 if FAILURES else 0


if __name__ == '__main__':
    sys.exit(main())
