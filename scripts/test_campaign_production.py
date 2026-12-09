"""Stage 4 of design record 0009: production replay of a planted harness fault.

Usage: python3 -I scripts/test_campaign_production.py <dogelib-oracle> <core-oracle>
           [--signer PATH] [--node DIR] [--upstream-harness PATH] [--keep DIR]

The campaign searches with the planted harness fault M3 of section 8.2, reduces
the first detection, and replays it at L1 with the unchanged harness at the pin.
--node adds the L3 replay on regtest, which must classify the candidate as a
harness fault, and five L3 spends with known node verdicts.
--upstream-harness adds the L1 replay against a harness build of another
commit, and compares its responses with the pin harness on generated cases.
--keep copies the first detection and its reduced output to DIR under
build/campaign/, which the self-test otherwise deletes.
"""

import argparse
import copy
import hashlib
import json
import pathlib
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import campaign
import children
import campaign_production
from campaign_generator import expectation, mutated, plans
from campaign_reduce import condition, reduce_failure


def command(*arguments):
    """Run campaign.py and return its status and its single JSON line, if any."""
    run = subprocess.run([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), *arguments],
                         capture_output=True, text=True)
    output = json.loads(run.stdout) if run.stdout.strip() else None
    return run.returncode, output, run.stderr


def spend_plan(branch, lock_time=0, sequence=0xffffffff, signature_mutation='none'):
    """A one-input, one-output plan of the 2-of-3 template with standard flags."""
    plan = dict(mode='preserve', branch=branch, n=0, flags=543, signature_mutation=signature_mutation,
                mutations=[], key_ids=[1, 2] if branch == 'ordinary' else [4],
                hash_types=[1, 1] if branch == 'ordinary' else [1],
                selector='01' if branch == 'ordinary' else '',
                tx=dict(version=1, lock_time=lock_time,
                        inputs=[dict(outpoint='00' * 36, sequence=sequence, script_sig='')],
                        outputs=[dict(value=100000000, script='51')]))
    return plan, expectation(plan, mutated(plan))


def l3_positives(args, check, signer, node):
    """Five spends with known production verdicts, and the comparison that reports a reproduction."""
    programs = dict(lean=args.oracle, core=args.harness, signer=signer,
                    node=str(pathlib.Path(node) / 'core/src/dogecoind'))
    checks = 0
    ordinary, expected = spend_plan('ordinary')
    check(expected['property'] == 'Q1' and expected['verdict'] == 'accepted', expected)
    evidence = campaign_production.run_l3(ordinary, expected, programs, 60)
    check(evidence['mempool']['result'] == 'accepted' and evidence['block']['result'] == 'accepted', evidence['mempool'])
    check(evidence['outcome'] == 'not-reproduced' and not evidence['property_failures'], evidence['outcome'])
    print(f"ok L3 Q1: the node accepts an ordinary 2-of-3 spend in its mempool and in block "
          f"{evidence['chain']['height']} ({evidence['seconds']} s)")
    checks += 1
    # Lock time 1,000 is a height below the operand 1,000,000, and the chain is past it, so the spend is final.
    early, expected = spend_plan('recovery', lock_time=1000, sequence=0xfffffffe)
    check(expected['property'] == 'Q3' and expected['script_error'] == 'UNSATISFIED_LOCKTIME', expected)
    evidence = campaign_production.run_l3(early, expected, programs, 60)
    for side in ('mempool', 'block'):
        check(evidence[side]['result'] == 'rejected' and evidence[side]['script_error'] == 'UNSATISFIED_LOCKTIME',
              evidence[side])
    check(evidence['outcome'] == 'not-reproduced', evidence['outcome'])
    print(f"ok L3 Q3: the node rejects an early recovery spend in its mempool and in a block: "
          f"{evidence['block']['reason']} ({evidence['seconds']} s)")
    checks += 1
    # The comparison must report a reproduction when the node contradicts the saved expectation.
    contradicted = dict(expected, verdict='accepted')
    check(campaign_production.outcome(evidence['mempool'], contradicted, contradicted) == 'reproduced',
          'a node verdict against the expectation was not a reproduction')
    check(campaign_production.outcome(evidence['mempool'], contradicted, expected) == 'not-comparable',
          'a rebuilt case with another expectation was comparable')
    print('ok L3 comparison: a contradicting node verdict reproduces, and a changed case is not comparable')
    checks += 1
    # Commitment mode: Core signs version 1, and the spend has version 3, which ALL commits to.
    committed, _ = spend_plan('ordinary')
    committed.update(mode='commitment', mutations=[dict(field='version', value=2)])
    expected = expectation(committed, mutated(committed))
    check(expected['property'] == 'Q4' and expected['verdict'] == 'rejected', expected)
    evidence = campaign_production.run_l3(committed, expected, programs, 60)
    for side in ('mempool', 'block'):
        check(evidence[side]['result'] == 'rejected' and not evidence[side]['nonmandatory'], evidence[side])
    check(evidence['outcome'] == 'not-reproduced', evidence['outcome'])
    print(f"ok L3 Q4: a commitment-mode spend with a changed version fails in the mempool and in a block: "
          f"{evidence['block']['reason']} ({evidence['seconds']} s)")
    checks += 1
    # hash_byte flips bit 0x20 of the hash-type byte of one signature and clears STRICTENC in the spend request.
    flipped, expected = spend_plan('ordinary', signature_mutation='hash_byte')
    evidence = campaign_production.run_l3(flipped, expected, programs, 60)
    check(evidence['mempool_flags'] == 543 & ~2 == evidence['requests'][-1]['flags'],
          f"the node and the harness used different flags: {evidence['mempool_flags']}")
    check(evidence['mempool']['result'] == 'rejected' and evidence['outcome'] == 'not-reproduced', evidence['mempool'])
    print(f"ok L3 flags: a hash_byte spend runs with flags {evidence['mempool_flags']} in the node and the "
          f"harness, without STRICTENC: {evidence['mempool']['reason']} ({evidence['seconds']} s)")
    checks += 1
    high_s, expected = spend_plan('ordinary', signature_mutation='high_s')
    check(expected['script_error'] == 'SIG_HIGH_S', expected)
    evidence = campaign_production.run_l3(high_s, expected, programs, 60)
    check(evidence['mempool']['result'] == 'rejected' and evidence['mempool']['script_error'] == 'SIG_HIGH_S',
          evidence['mempool'])
    check(evidence['block']['result'] == 'accepted' and evidence['policy_only'], evidence['block'])
    check(evidence['outcome'] == 'not-reproduced', evidence['outcome'])
    print(f"ok L3 policy: LOW_S rejects a high-S spend in the mempool, and block flags "
          f"{campaign_production.BLOCK_FLAGS} accept it, so the replay reports policy_only "
          f"({evidence['seconds']} s)")
    checks += 1
    return checks


def upstream_sample(args, check, upstream, signer, count=500):
    """Send the requests of generated cases to both harness builds and count differing responses."""
    options = argparse.Namespace(signer=signer, oracle=args.oracle, harness=args.harness)
    batch = [dict(plan=p, case_index=i) for i, p in enumerate(plans(20261108, count))]
    built, _, _ = campaign.prepare_generated(options, batch, 60)
    check(built is not None, 'the generated sample failed its signing preflight')
    requests = [r for case in built for r in case['requests']]
    pin = campaign.execute(args.harness, requests, 120)
    other = campaign.execute(upstream, requests, 120)
    check('error' not in pin and 'error' not in other, 'a harness build failed on the generated sample')
    differing = [r['id'] for r, a, b in zip(requests, pin['responses'], other['responses']) if a != b]
    return len(requests), differing


def stamped(directory, script, harness):
    """A stand-in harness build: an executable script beside a copy of the real build's stamp.

    It stands for a harness build whose own code around the production
    functions is faulty, or whose runs fail.
    """
    directory.mkdir()
    shutil.copy(pathlib.Path(harness).with_name('core.stamp'), directory / 'core.stamp')
    program = directory / 'core-oracle'
    program.write_text(script)
    program.chmod(0o755)
    return str(program)


def check_candidate_digest(check, tmp, target, args, planted):
    """L1 compares the harness with the SHA-256 that the run recorded, not with the file at its path now."""
    def digest(path):
        return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()

    saved = json.loads(target.read_text())
    check(saved['revisions']['core_sha256'] == digest(planted), 'the run did not record the SHA-256 of its harness')
    check(saved['production']['replays'][-1]['distinct_from_candidate'] is True,
          'L1 with the unchanged harness counts as the harness that found the candidate')
    # The path of the record's replay command now holds a copy of the unchanged harness, as after a rebuild.
    rebuilt = tmp / 'rebuilt-build'
    rebuilt.mkdir()
    shutil.copy(args.harness, rebuilt / 'core-oracle')
    shutil.copy(pathlib.Path(args.harness).with_name('core.stamp'), rebuilt / 'core.stamp')
    outcomes = {}
    for name, recorded in (('recorded', True), ('unrecorded', False)):
        record = json.loads(target.read_text())
        words = shlex.split(record['replay'])
        words[6] = str(rebuilt / 'core-oracle')
        record['replay'] = shlex.join(words)
        record.pop('production', None)
        if not recorded:
            del record['revisions']['core_sha256']
        path = tmp / f'rebuilt-{name}.json'
        path.write_text(json.dumps(record, indent=2) + '\n')
        status, output, error = command('replay', '--level', 'L1', str(path), args.oracle, args.harness)
        check(status == 1 and output['outcome'] == 'not-reproduced', f'L1 {name}: {status} {output} {error}')
        outcomes[name] = json.loads(path.read_text())['production']['replays'][-1]
    check(outcomes['recorded']['distinct_from_candidate'] is True
          and outcomes['recorded']['candidate_harness']['sha256'] == digest(planted),
          f"a rebuilt path hid the harness that found the candidate: {outcomes['recorded']['candidate_harness']}")
    check(outcomes['unrecorded']['distinct_from_candidate'] is False
          and outcomes['unrecorded']['candidate_harness'] is None,
          f"a record without the SHA-256 used the file at its path: {outcomes['unrecorded']['candidate_harness']}")
    print('ok candidate digest: L1 compares with the SHA-256 that the run recorded, and a rebuilt path does not '
          'change it. Without the value the harness that found the candidate is unknown')
    return 1


def check_labels(check):
    """The classification table of campaign_production.label, on stated outcomes."""
    verdict = dict(failing_side='core', **{'class': 'verdict'})
    digest = dict(failing_side='core', **{'class': 'digest'})
    lean = dict(failing_side='lean', **{'class': 'verdict'})
    for record, outcomes, expected in (
            (verdict, dict(L1='reproduced', L3='not-reproduced'), 'harness-fault'),
            (verdict, dict(L1='not-reproduced', L3='not-reproduced'), 'harness-fault'),
            (verdict, dict(L1='reproduced', L3='reproduced'), 'reproduced'),
            (verdict, dict(L1='reproduced', L3='not-comparable'), 'reproduced-at-l1'),
            (verdict, dict(L1='reproduced'), 'reproduced-at-l1'),
            (verdict, dict(L1='error', L3='not-reproduced'), 'undetermined'),
            (verdict, dict(L1='not-reproduced'), 'undetermined'),
            (digest, dict(L1='error'), 'undetermined'),
            (digest, dict(L1='not-reproduced', L1_distinct=True), 'harness-fault'),
            (digest, dict(L1='not-reproduced', L1_distinct=False), 'undetermined'),
            (digest, dict(L1='reproduced'), 'reproduced'),
            (lean, dict(L1='not-reproduced', L3='not-reproduced'), 'undetermined'),
            (lean, dict(L1='reproduced'), 'reproduced')):
        got = campaign_production.label(record, outcomes)
        check(got == expected, f'{record} {outcomes}: {got}, not {expected}')
    print('ok labels: an L1 error never counts as not reproduced, L3 overrides an L1 reproduction, '
          'and L1 alone blames only a different harness')


def stage4(args, check, wrapper, node=None, upstream=None, keep=None):
    """Find, reduce and replay the planted harness fault M3 of section 8.2."""
    signer = str(pathlib.Path(args.signer or pathlib.Path(args.harness).with_name('core-signer')).resolve())
    base = campaign.ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    checks = 0
    with tempfile.TemporaryDirectory(prefix='stage4-', dir=base) as tmp:
        tmp = pathlib.Path(tmp)
        planted = wrapper(tmp / 'M3-wrapper', 'M3', args.harness)
        options = argparse.Namespace(campaign='generated', signer=signer, seed=20261108, cases=3000,
                                     seconds=120, timeout=3, batch_size=16, inputs=['generated'],
                                     oracle=args.oracle, harness=planted, output=str(tmp / 'search'),
                                     stop_after_failure=True)
        started = time.monotonic()
        summary = campaign.run_campaign(options)
        found = [(json.loads(pathlib.Path(p).read_text()), p) for p in summary['saved']]
        found = [(r, p) for r, p in found if (r['class'], r['failing_side']) == ('verdict', 'core')]
        check(found, f"the planted fault M3 survived: {summary['counts']}")
        record, path = min(found, key=lambda item: item[0]['case_index'])
        target, reduced = reduce_failure(path, args.oracle, planted, signer)
        check(condition(reduced) == condition(record), 'the reduction changed the failure condition')
        searched = time.monotonic() - started
        status, output, error = command('replay', str(target), args.oracle, planted)
        check(status == 0 and output['reproduced'], f'the reduced failure does not replay: {error}')
        print(f"ok search: M3 found at case {record['case_index']} as {reduced['property']} "
              f"{reduced['class']} on the Core side, reduced with label {reduced['reduction']['label']}, "
              f"replay reproduced ({searched:.1f} s)")
        checks += 1

        before = target.read_text()
        for arguments, reason in (
                (['--level', 'L1', str(target), args.oracle, planted], 'a wrapper without a build stamp'),
                (['--level', 'L1', '--revision', '0' * 40, str(target), args.oracle, args.harness],
                 'a --revision that the build does not name'),
                (['--level', 'L3', str(target), args.oracle, args.harness], 'L3 without --node and --signer')):
            status, output, error = command('replay', *arguments)
            check(status == 2 and output is None, f'{reason} became evidence: {status} {output} {error}')
            check(target.read_text() == before, f'{reason} changed the saved failure')
        print('ok refusals: a wrapper, a wrong revision and an incomplete L3 call record nothing')
        checks += 1

        status, output, error = command('replay', '--level', 'L1', str(target), args.oracle, args.harness)
        check(status == 1 and output['outcome'] == 'not-reproduced', f'L1: {status} {output} {error}')
        check(output['revision'] == campaign.PIN and output['target'] == 'pin', output)
        check(output['classification'] == 'undetermined', 'L1 alone classified a verdict candidate')
        saved = json.loads(target.read_text())
        check(saved['format'] == campaign.FORMAT and len(saved['production']['replays']) == 1, saved.keys())
        check(saved['production']['replays'][0]['core_spend']['result'] == reduced['expected']['verdict'],
              'the unchanged harness does not give the expected verdict')
        print(f"ok L1 pin: the unchanged harness at {campaign.PIN[:7]} does not reproduce the candidate")
        checks += 1
        checks += check_candidate_digest(check, tmp, target, args, planted)

        check_labels(check)
        checks += 1
        # Finding: a run that fails decides nothing. A stamped build that exits with status 3.
        failing = stamped(tmp / 'failing-build', '#!/bin/sh\n[ "$1" = --version ] && exec ' +
                          shlex.quote(args.harness) + ' --version\nexit 3\n', args.harness)
        errored = tmp / 'errored.json'
        shutil.copy(target, errored)
        status, output, error = command('replay', '--level', 'L1', str(errored), args.oracle, failing)
        check(status == 3 and output['outcome'] == 'error', f'L1 error: {status} {output} {error}')
        check(output['classification'] == 'undetermined', output)
        print('ok L1 error: a harness that exits with status 3 gives the outcome error and exit status 3')
        checks += 1
        # A stamped build with the planted fault stands for a fault in the harness's own adapter code.
        adapter = stamped(tmp / 'adapter-build', pathlib.Path(planted).read_text(), args.harness)
        contradicted = tmp / 'contradicted.json'
        shutil.copy(target, contradicted)
        status, output, error = command('replay', '--level', 'L1', str(contradicted), args.oracle, adapter)
        check(status == 0 and output['outcome'] == 'reproduced', f'L1 adapter: {status} {output} {error}')
        check(output['classification'] == 'reproduced-at-l1', output)
        print('ok L1 adapter fault: a stamped faulty build reproduces at L1, and the label waits for L3')
        checks += 1

        if upstream:
            started = time.monotonic()
            status, output, error = command('replay', '--level', 'L1', '--target', 'upstream',
                                            str(target), args.oracle, upstream)
            check(status == 1 and output['outcome'] == 'not-reproduced', f'L1 upstream: {status} {output} {error}')
            requests, differing = upstream_sample(args, check, upstream, signer)
            print(f"ok L1 upstream {output['revision']}: the candidate does not reproduce; "
                  f"{len(differing)} of {requests} responses to 500 generated cases differ from the pin harness "
                  f"({time.monotonic() - started:.1f} s)")
            checks += 1

        if node:
            started = time.monotonic()
            status, output, error = command('replay', '--level', 'L3', '--signer', signer, '--node', node,
                                            str(target), args.oracle, args.harness)
            saved = json.loads(target.read_text())
            evidence = saved['production']['replays'][-1] if 'production' in saved else {}
            check(status == 1 and output['outcome'] == 'not-reproduced',
                  f"L3: {status} {output} {error} {evidence.get('mempool')} {evidence.get('block')} "
                  f"{evidence.get('plan')}")
            check(output['classification'] == 'harness-fault', output)
            check(evidence['mempool']['result'] == reduced['expected']['verdict'], evidence['mempool'])
            # The planted harness still contradicts the node on the re-signed bytes.
            wrapped = campaign.execute(planted, evidence['requests'], 60)
            check(wrapped['responses'][-1]['ok']['result'] != evidence['mempool']['result'],
                  'the re-signed spend no longer triggers the planted fault')
            print(f"ok L3 pin: the node gives {evidence['mempool'].get('reason', 'acceptance')} in its mempool and "
                  f"{evidence['block'].get('reason', 'acceptance')} in a block, the planted harness answers "
                  f"{wrapped['responses'][-1]['ok']['result']} on the same bytes, and the candidate is a "
                  f"harness fault ({time.monotonic() - started:.1f} s)")
            checks += 1
            node_revision = (pathlib.Path(node) / 'node.revision').read_text().strip()
            if upstream and (pathlib.Path(upstream).parent / 'core.revision').read_text().strip() == node_revision:
                status, output, error = command('replay', '--level', 'L3', '--target', 'upstream', '--signer',
                                                str(pathlib.Path(upstream).with_name('core-signer')), '--node', node,
                                                str(target), args.oracle, upstream)
                check(status == 1 and output['outcome'] == 'not-reproduced', f'L3 upstream: {status} {output} {error}')
                check(output['classification'] == 'harness-fault', output)
                print(f"ok L3 upstream {output['revision']}: the node does not reproduce the candidate")
                checks += 1
            elif upstream:
                print('skip L3 upstream: the node build and the upstream harness name different commits')
            # L1 reproduced and L3 not: the fault is in the harness's code, not on the production path.
            status, output, error = command('replay', '--level', 'L3', '--signer', signer, '--node', node,
                                            str(contradicted), args.oracle, adapter)
            check(status == 1 and output['outcome'] == 'not-reproduced', f'L3 adapter: {status} {output} {error}')
            check(output['classification'] == 'harness-fault', output)
            print('ok L3 adapter fault: L1 reproduces, the node does not, and the label is harness-fault')
            checks += 1
            # The unchanged harness does not fail on the rebuilt bytes, so the trigger is lost.
            lost = tmp / 'lost.json'
            shutil.copy(target, lost)
            status, output, error = command('replay', '--level', 'L3', '--signer', signer, '--node', node,
                                            '--candidate-harness', args.harness, str(lost), args.oracle, args.harness)
            check(status == 3 and output['outcome'] == 'not-comparable', f'L3 lost trigger: {status} {output} {error}')
            check(json.loads(lost.read_text())['production']['replays'][-1]['trigger']['kept'] is False, 'trigger')
            print('ok L3 lost trigger: a rebuilt case that no longer fails is not comparable, exit status 3')
            checks += 1
            checks += l3_positives(args, check, signer, node)
        if keep:
            # The first detection and its reduced output, with the replay evidence that this run appended.
            keep.mkdir(parents=True, exist_ok=True)
            shutil.copy(path, keep / 'detected.json')
            shutil.copy(target, keep / 'reduced.json')
            print(f'kept the detection and its reduction in {keep}')
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('oracle')
    parser.add_argument('harness')
    parser.add_argument('--signer', help='defaults to core-signer beside the harness')
    parser.add_argument('--node', help='a scripts/build_core_node.sh build directory at the pin')
    parser.add_argument('--upstream-harness', help='a scripts/build_core_harness.sh --revision build')
    parser.add_argument('--keep', help='a directory under build/campaign/ for the detection and its reduction')
    args = parser.parse_args()
    args.oracle = str(pathlib.Path(args.oracle).resolve())
    args.harness = str(pathlib.Path(args.harness).resolve())
    upstream = str(pathlib.Path(args.upstream_harness).resolve()) if args.upstream_harness else None
    keep = pathlib.Path(args.keep).resolve() if args.keep else None
    if keep and not keep.is_relative_to(campaign.ROOT / 'build/campaign'):
        parser.error('--keep must name a directory under build/campaign/, which is not committed')
    from test_campaign import check, wrapper
    started = time.monotonic()
    checks = stage4(args, check, wrapper, args.node and str(pathlib.Path(args.node).resolve()), upstream, keep)
    print(f'{checks} cases, 0 failures ({time.monotonic() - started:.1f} s)')
    return 0


if __name__ == '__main__':
    with children.guard():
        status = main()
    sys.exit(status)
