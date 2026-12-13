"""Run fixed-input agreement campaigns and replay complete saved failures."""

import argparse
import copy
import hashlib
import http.client
import json
import itertools
import math
import os
import pathlib
import platform
import random
import shlex
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import children  # noqa: E402
import third_program  # noqa: E402
from compare_core import RunError, compare, compare_refused
from oracle_pubkey import signature_spends
from oracle_script import harness_refused, locktime_sets

PIN = 'e0a1c157791544e818c901bd9341896965afbf9d'
CLASSES = ('verdict', 'digest', 'crash', 'timeout', 'unsupported', 'refusal')
INPUTS = ('signed-spends', 'cltv', 'csv', 'signed-digests')
FORMAT = 'dogelib-campaign-failure/1'


def canonical(value):
    """Encode canonical request text for the saved file's SHA-256 name."""
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def selected_cases(names, seed):
    """Shuffle existing requests with the run seed, without constructing mutations."""
    timelocks = locktime_sets()
    groups = {'signed-spends': signature_spends(), 'cltv': timelocks[0][1], 'csv': timelocks[1][1]}
    records = [json.loads(line) for line in (ROOT / 'tests/script/signed-spends/recovery.jsonl').read_text().splitlines()]
    groups['signed-digests'] = [dict(op='sighash.legacy', tx_hex=r['tx_hex'],
                                    input_index=r['input_index'], script_code_hex=r['redeem_script_hex'],
                                    hash_type=r['hash_type']) for r in records]
    cases = [(name, i, request) for name in names for i, request in enumerate(groups[name])]
    random.Random(seed).shuffle(cases)
    return [dict(input=name, source_index=i, request={**request, 'id': f'campaign-{j}'})
            for j, (name, i, request) in enumerate(cases)]


# After a timeout, the output is read for at most DRAIN seconds, and at most DRAIN_SHARE of the timeout.
DRAIN = 1.0
DRAIN_SHARE = 0.1


def run_captured(program, args, data, timeout, capture):
    """Capture bytes losslessly, including invalid UTF-8 and output before a timeout. The child starts
    and ends through `children` (scripts/children.py): a recorded signal raises `children.Stopped`
    before the start or at a slice of the wait, and the child's process group is killed and reaped on
    every way out. The twins of R4 run this in worker threads under the same rules.

    The program gets `timeout` less a drain budget. After a timeout its group is killed, and the
    output is read for at most that budget. A descendant in a session of its own can hold the pipes
    open past the drain: the call then closes them and keeps the output read so far. The call reports
    the timeout at `timeout` seconds, neither earlier nor later, so that a caller whose `timeout` is
    the time left before its deadline sees the deadline passed."""
    drain = min(DRAIN, timeout * DRAIN_SHARE)
    end = time.monotonic() + timeout
    proc = children.spawn([program, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)
    timed_out = False
    try:
        try:
            out, err = children.communicate(proc, data.encode(), timeout - drain)
        except subprocess.TimeoutExpired:
            timed_out = True
            children.kill(proc)
            try:
                out, err = children.communicate(proc, timeout=drain)
            except subprocess.TimeoutExpired as error:
                # A descendant in a session of its own holds the pipes open. Keep what was read.
                out, err = error.output or b'', error.stderr or b''
                for pipe in (proc.stdout, proc.stderr):
                    pipe.close()
    finally:
        children.reap(proc)
    if timed_out:
        # A caller tells a timeout at its deadline by the clock, so the call ends at its timeout.
        children.sleep(end - time.monotonic())
    capture.update(stdout=out.decode('utf-8', errors='surrogateescape'),
                   stderr=err.decode('utf-8', errors='surrogateescape'), returncode=proc.returncode)
    try:
        out.decode('utf-8')
        err.decode('utf-8')
    except UnicodeDecodeError:
        raise RunError('MALFORMED', f'{program}: non-UTF-8 process output', capture)
    if timed_out:
        raise RunError('TIMEOUT', f'{program} did not finish within {timeout} seconds', capture)
    if proc.returncode:
        raise RunError('EXIT', f'{program} exited with status {proc.returncode}', capture)
    return capture['stdout']


def execute(program, requests, timeout, arguments=()):
    """Retain raw output and status, including responses before a stream failure."""
    capture = {}
    try:
        data = ''.join(canonical(request) + '\n' for request in requests)
        lines = run_captured(program, arguments, data, timeout, capture).splitlines()
        if len(lines) != len(requests):
            raise RunError('COUNT', f'{program}: {len(lines)} responses to {len(requests)} requests', capture)
        responses = []
        for request, line in zip(requests, lines):
            try:
                response = json.loads(line)
            except json.JSONDecodeError:
                raise RunError('MALFORMED', f'{program}: response is not JSON', capture)
            if not isinstance(response, dict):
                raise RunError('MALFORMED', f'{program}: response is not an object', capture)
            if response.get('id') != request['id']:
                raise RunError('ID', f'{program}: response identifier differs', capture)
            responses.append(response)
        return dict(responses=responses, timeout=timeout, **capture)
    except RunError as error:
        return dict(error=dict(code=error.code, message=str(error)), timeout=timeout, **error.capture)


def classify(request, ours, core):
    """Apply Q6 and distinguish excluded outcomes from compatibility disagreements."""
    try:
        if harness_refused(request):
            failure = compare_refused(request, ours, core)
            if failure is None:
                return 'refusal', 'core', 'Core assertion-domain guard', None
        else:
            failure = compare(request, ours, core)
            if failure is None:
                if ours.get('ok', {}).get('result') == 'unsupported':
                    # compare validates both Script result shapes before this exemption.
                    return 'unsupported', 'lean', ours['ok']['reason'], None
                return None
        return ('digest' if request['op'] == 'sighash.legacy' else 'verdict',
                'undetermined', failure[1], failure[0])
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        return 'crash', 'undetermined', f'malformed response: {error}', 'MALFORMED'


def assess(requests, runs):
    """Classify stream errors before assessing the complete response pairs."""
    errors = [(side, run['error']) for side, run in runs.items() if 'error' in run]
    if errors:
        # An exit or malformed output takes priority over another side's timeout.
        kind = 'crash' if any(e['code'] != 'TIMEOUT' for _, e in errors) else 'timeout'
        side = errors[0][0] if len(errors) == 1 else 'both'
        return [(None, (kind, side, '; '.join(e['message'] for _, e in errors), errors[0][1]['code']))]
    return [(i, result) for i, request in enumerate(requests)
            if (result := classify(request, runs['lean']['responses'][i], runs['core']['responses'][i]))]


def metadata(oracle, harness, timeout, deadline=None):
    """Record the tree, declared program versions, the adjacent harness build stamp and the SHA-256 of the
    harness file when the run starts, or None without a file. With `deadline`,
    a time of `time.monotonic`, each child gets at most the time left, and none starts after it: the
    call raises TimeoutError."""
    def limit(most=None):
        if deadline is None:
            return most
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError('the deadline passed before a metadata child started')
        return remaining if most is None else min(most, remaining)

    def git(*args):
        done = children.run(['git', *args], timeout=limit(), cwd=ROOT, text=True)
        if done.returncode:
            raise subprocess.CalledProcessError(done.returncode, ['git', *args], done.stdout, done.stderr)
        return done.stdout.strip()

    versions = {}
    for side, program in (('lean', oracle), ('core', harness)):
        capture = {}
        try:
            run_captured(program, ['--version'], '', limit(timeout), capture)
        except RunError as error:
            capture = dict(error=error.code, **error.capture)
        versions[side] = capture
    program = pathlib.Path(harness).resolve()
    stamp = program.parent / 'core.stamp'
    return dict(dogelib=git('rev-parse', 'HEAD'), dirty=bool(git('status', '--porcelain')),
                core_pin=PIN, core_stamp=stamp.read_text() if stamp.exists() else None,
                core_sha256=hashlib.sha256(program.read_bytes()).hexdigest() if program.is_file() else None,
                versions=versions, CORE_SIGNER_BLOB=None)


# ---------------------------------------------------------------------------
# The third program (docs/core-harness.md, "The third program")

# The property groups of a generated case for the third program, in the summary.
GENERATED_PROPERTY = 'generated property'
PREIMAGE_PROPERTY = 'preimage relation'
# The errors of a property check on a third response of the wrong shape, such as `ok: null`. A failed
# comparison already counts such a response; the property then fails too, and the run goes on.
MALFORMED = (KeyError, TypeError, ValueError, AttributeError, IndexError)


def count_requests(third, requests, phase, outcome):
    """Count each request with `outcome`, or as `unsupported_operation` when its operation is not declared."""
    for request in requests:
        third.coverage.count(request['op'], phase, outcome if third.supports(request['op']) else 'unsupported_operation')


def third_unavailable(third, cases, reason):
    """Mark the property groups of the generated cases of `cases` unavailable."""
    for case in cases:
        if 'expected' in case and case.get('input') != 'proposal':
            third.coverage.property(GENERATED_PROPERTY, 'unavailable', reason)
            third.coverage.property(PREIMAGE_PROPERTY, 'unavailable', reason)


def third_stream(third, requests, runs, phase, context, timeout):
    """Compare the third program with both references on `requests`, which both references answered.

    A request that the harness refuses by its assertion-domain guard counts as `reference_excluded`.
    Returns the judgements of `Third.compare_requests` by request index."""
    lean, core = runs['lean']['responses'], runs['core']['responses']
    failed = {i for i, _ in assess(requests, runs)}
    for i, request in enumerate(requests):
        third.coverage.baseline(request['op'], phase, i not in failed)
    return third.compare_requests(requests, lean, core, phase, context, timeout, excluded=harness_refused)


def third_property(third, case, judged, offset):
    """The property groups of one generated case on the third program's responses.

    The generated property checks the signing digests and the spend's verdict. The relation of the
    preimages applies only when the third program supplied every preimage of the case. A group is
    unavailable when an operation of the case is not declared or a request has no compared result."""
    from campaign_generator import preimage_fault, property_result
    requests = case_requests(case)
    missing = sorted({r['op'] for r in requests if not third.supports(r['op'])})
    if missing:
        third_unavailable(third, [case], f"{', '.join(missing)} not declared")
        return
    entries = [judged.get(offset + j) for j in range(len(requests))]
    if any(entry is None or entry[0].outcome not in ('compared', 'unsupported_capability') for entry in entries):
        third_unavailable(third, [case], 'a request of the case has no compared third result')
        return
    # The property reads every signing digest. Only an unsupported Script verdict of the spend keeps
    # the group, as it does for the references: the verdict is then not checked.
    if any(entry[0].outcome == 'unsupported_capability' and r['op'] not in third_program.SCRIPT_OPERATIONS
           for r, entry in zip(requests, entries)):
        third_unavailable(third, [case], f'{third.name} declined a request of the case')
        return
    raw = [entry[1] for entry in entries]
    context = f"generated case {case['case_index']}"
    try:
        projected = [third_program.project(r, x)[0] for r, x in zip(requests, raw)]
        violation = property_result(case, {'third': {'responses': projected}})
    except MALFORMED as error:
        third.fail('MALFORMED', context, f'{third.name}: the generated property cannot read a response: {error!r}')
        third.coverage.property(GENERATED_PROPERTY, 'failed', 'malformed third response')
        violation = None
    else:
        if violation:
            third.fail('PROPERTY', context, f"{third.name}: {violation[2]}")
            third.coverage.property(GENERATED_PROPERTY, 'failed', violation[3])
        else:
            third.coverage.property(GENERATED_PROPERTY, 'passed')
    if case['expected']['relation'] not in ('equal', 'changed'):
        return
    signing = [x for r, x in zip(requests, raw) if r['op'] == 'sighash.legacy']
    if not all(isinstance(x.get('ok'), dict) and 'preimage_hex' in x['ok'] for x in signing):
        third.coverage.property(PREIMAGE_PROPERTY, 'unavailable', f'{third.name} supplied no preimage_hex')
        return
    try:
        broken = preimage_fault(case, raw)
    except MALFORMED as error:
        third.fail('MALFORMED', context, f'{third.name}: the preimage relation cannot read a response: {error!r}')
        third.coverage.property(PREIMAGE_PROPERTY, 'failed', 'malformed third response')
        return
    if broken:
        third.fail('PROPERTY', context, f"{third.name}: the preimages break the relation {case['expected']['relation']}")
        third.coverage.property(PREIMAGE_PROPERTY, 'failed', case['expected']['property'])
    else:
        third.coverage.property(PREIMAGE_PROPERTY, 'passed')


def third_batch(third, batch, requests, runs, timeout):
    """The third program on one completed batch of the existing or generated campaign."""
    if any('responses' not in run for run in runs.values()):
        count_requests(third, requests, 'stream', 'reference_excluded')
        third_unavailable(third, batch, 'a reference did not answer')
        return
    judged = third_stream(third, requests, runs, 'stream', f"campaign case {batch[0]['case_index']}", timeout)
    offset = 0
    for case in batch:
        if 'expected' in case and case.get('input') != 'proposal':
            third_property(third, case, judged, offset)
        offset += len(case_requests(case))


def case_requests(case):
    """Keep stage-1 single requests and generated request groups in send order."""
    return case.get('requests', [case['request']] if 'request' in case else [])


def assess_cases(cases, runs):
    """Apply Q6 to requests, then the independently stated generated property."""
    if cases and cases[0].get('input') == 'proposal':
        from campaign_proposal import assess as assess_proposal
        return assess_proposal(cases, runs)
    requests = [r for case in cases for r in case_requests(case)]
    results = [(i, (*result, 'Q6')) for i, result in assess(requests, runs)]
    if results and results[0][0] is None:
        return results
    grouped, offset = [], 0
    for index, case in enumerate(cases):
        size = len(case_requests(case))
        local = {side: dict(run, responses=run['responses'][offset:offset + size]) for side, run in runs.items()}
        q6 = [result for i, result in results if offset <= i < offset + size]
        prop = None
        if 'expected' in case:
            from campaign_generator import property_result
            prop = property_result(case, local)
        if prop or q6:
            grouped.append((index, prop or q6[0]))
        offset += size
    return grouped


def execute_signer(program, requests, timeout):
    """Validate signer response shapes before using signatures or replaying failures."""
    signed = execute(program, requests, timeout, ['--sign'])
    if 'error' not in signed:
        try:
            for request, response in zip(requests, signed['responses']):
                if 'error' in response:
                    if (set(response) != {'id', 'error'} or response['error'].get('kind') != 'refusal' or
                            not isinstance(response['error'].get('reason'), str)):
                        raise ValueError('invalid signer refusal')
                    continue
                ok = response['ok']
                digest = ok['digest_hex']
                sigs = ok['signatures_hex']
                if (set(response) != {'id', 'ok'} or not isinstance(digest, str) or len(digest) != 64 or
                        bytes.fromhex(digest).hex() != digest or not isinstance(sigs, list) or
                        len(sigs) != len(request['key_ids']) or
                        any(not isinstance(s, str) or not 9 <= len(bytes.fromhex(s)) <= 73 or
                            bytes.fromhex(s)[-1] != request['hash_type'] for s in sigs) or
                        any(not isinstance(ok[k], str) for k in ('CORE_SIGNER_BLOB', 'request_source_blob'))):
                    raise ValueError('invalid signer result')
        except (KeyError, TypeError, ValueError, AttributeError) as error:
            signed['error'] = dict(code='MALFORMED', message=f'malformed signer response: {error}')
    return signed


def prepare_generated(args, plans, timeout, third=None):
    """Sign a batch and check every signing digest before constructing spends. With `third`, the third
    program also answers the signing digests that both references and the signer agree on."""
    from campaign_generator import signing_requests, materialize
    signing = [signing_requests(case['plan'], f"generated-{case['case_index']}") for case in plans]
    flat = [r for group in signing for r in group]
    signed = execute_signer(args.signer, flat, timeout)
    if 'error' in signed:
        entries = [dict(request=r, process=signed) for r in flat]
    else:
        entries = [dict(request=r, response=s) for r, s in zip(flat, signed['responses'])]
    checks = [dict({k: v for k, v in r.items() if k != 'key_ids'}, op='sighash.legacy') for r in flat]
    # A structured signer refusal has no digest and never reaches either oracle.
    if 'error' in signed or any('error' in e['response'] for e in entries):
        return None, entries, signed
    runs = {side: execute(program, checks, timeout) for side, program in (('lean', args.oracle), ('core', args.harness))}
    if assess(checks, runs):
        return None, entries, dict(preflight_requests=checks, oracle_runs=runs)
    if any(run['responses'][i].get('ok', {}).get('digest_hex') != e['response']['ok']['digest_hex']
           for run in runs.values() for i, e in enumerate(entries)):
        return None, entries, dict(preflight_requests=checks, oracle_runs=runs, signer_digest=True)
    if third:
        third_stream(third, checks, runs, 'signer_digest', 'signing digest preflight', args.timeout)
    offset, cases = 0, []
    for case, requests in zip(plans, signing):
        size = len(requests)
        built = materialize(case['plan'], f"generated-{case['case_index']}", entries[offset:offset + size])
        built['case_index'] = case['case_index']
        cases.append(built)
        offset += size
    return cases, entries, runs


def run_campaign(args, cases=None, revisions=None, third=None):
    """Run bounded batches, isolate stream failures and save complete evidence locally.

    The reducer passes the revisions that it probed once, so that each candidate skips the version probes.
    With `third`, a `third_program.Third`, the third program answers each completed batch after both
    references, within the program time limit and not the campaign budget.
    """
    started = time.monotonic()
    deadline = started + args.seconds
    generated = args.campaign == 'generated'
    proposal = args.campaign == 'proposal'
    if proposal and cases is None and getattr(args, 'script', None):
        from campaign_proposal import parse_script, script_case, script_plan
        cases = [script_case(script_plan(parse_script(args.script), args.lock_time, args.sequence), 0)]
    elif proposal and cases is None:
        from campaign_proposal import cases as proposal_cases
        cases = itertools.islice(proposal_cases(), args.cases)
    if cases is None and generated:
        from campaign_generator import plans
        seeds = selected_cases(['signed-spends', 'cltv'], args.seed)
        cases = seeds + [dict(plan=p) for p in plans(args.seed, max(0, args.cases - len(seeds)))]
    cases = selected_cases(args.inputs, args.seed) if cases is None else cases
    cases = cases if proposal else cases[:args.cases]
    # Probe the programs first, so that an invocation error leaves no empty run directory.
    proposal_arguments = ['ExampleFaultyLocktime', getattr(args, 'variant', 'faulty'), '--active']
    probed = revisions is None
    revisions = metadata(args.oracle, args.harness, 0.25) if probed else copy.deepcopy(revisions)
    if generated and probed:
        capture = {}
        try:
            raw = run_captured(args.signer, ['--version'], '', 0.25, capture)
            version = json.loads(raw)
            revisions['CORE_SIGNER_BLOB'] = version['CORE_SIGNER_BLOB']
            revisions['signer_request_blob'] = version['request_source_blob']
        except (RunError, ValueError, KeyError):
            pass
        revisions['versions']['signer'] = capture
    output = pathlib.Path(args.output) / f'run-{args.seed}-{time.time_ns()}'
    output.mkdir(parents=True, exist_ok=False)
    (output / 'failures').mkdir()
    build = dict(lean_toolchain=(ROOT / 'lean-toolchain').read_text().strip(),
                 python=sys.version, machine=platform.uname()._asdict())
    counts = dict.fromkeys(CLASSES, 0)
    counts.update(pass_count=0, known=0)
    batch_counts = dict(crash=0, timeout=0)
    saved, completed, attempts = [], 0, 0
    coverage = {key: {} for key in ('branches', 'hash_types', 'errors', 'mutations', 'properties', 'modes',
                                   'input_positions', 'input_counts', 'output_counts', 'selectors', 'flags',
                                   'flag_bits', 'lock_times', 'own_sequences', 'other_sequences', 'signer_pairs', 'known', 'position_moves', 'single_other_outputs')}
    q6_requests = 0

    def reach(key, value):
        name = str(value)
        coverage[key][name] = coverage[key].get(name, 0) + 1

    def save(batch, result, runs, history):
        kind, side, message, code = result[:4]
        property_name = result[4] if len(result) > 4 else 'Q6'
        requests = [r for case in batch for r in case_requests(case)]
        signer = [entry for case in batch for entry in case.get('signer', [])]
        text = canonical(requests[0]) if len(requests) == 1 else canonical(requests or signer)
        digest = hashlib.sha256(text.encode()).hexdigest()
        path = output / 'failures' / f'{digest}.json'
        replay = shlex.join([sys.executable, '-I', str(ROOT / 'scripts/campaign.py'), 'replay',
                             str(path.resolve()), args.oracle, args.harness])
        if side == 'signer':
            replay += ' --signer ' + shlex.quote(args.signer)
        record = dict(format=FORMAT, campaign=args.campaign, seed=args.seed,
                      case_index=batch[0]['case_index'], budget=dict(cases=args.cases, seconds=args.seconds),
                      property=property_name, **{'class': kind}, failing_side=side,
                      plan=dict(mode='proposal' if proposal else 'generated' if generated else 'existing', inputs=[{k: v for k, v in case.items()
                                                                                       if k not in ('request', 'requests', 'signer')} for case in batch]),
                      requests=requests, signer=signer, responses=runs,
                      expected=(dict(relation='compare_core.compare agreement',
                                     text='Design record 0009, section 11, Q6. No independent verdict is asserted.')
                                if property_name == 'Q6' else batch[0]['expected']),
                      revisions=revisions, build=build, replay=replay, reduced_from=None,
                      detail=dict(message=message, code=code), timeout=args.timeout,
                      batch_failures=history, program_arguments={'core': proposal_arguments} if proposal else {})
        path.write_text(json.dumps(record, indent=2) + '\n')
        saved.append(str(path))

    def visit(batch, history):
        nonlocal completed, attempts, q6_requests
        if time.monotonic() >= deadline:
            return False
        pending = [case for case in batch if 'plan' in case and 'requests' not in case]
        if generated and pending:
            if len(pending) != len(batch):
                return visit([case for case in batch if case not in pending], history) and visit(pending, history)
            # Without a third program the call keeps its three arguments, which test doubles replace.
            built, entries, evidence = prepare_generated(args, batch, min(args.timeout, max(0.001, deadline - time.monotonic())),
                                                         *([third] if third else []))
            if time.monotonic() >= deadline:
                return False
            if built is None:
                if len(batch) > 1:
                    middle = len(batch) // 2
                    return visit(batch[:middle], history) and visit(batch[middle:], history)
                batch[0]['signer'] = entries
                result = ('digest', 'signer', 'signing digest preflight failed', 'SIGNER_DIGEST')
                if 'oracle_runs' in evidence:
                    batch[0]['requests'] = evidence['preflight_requests']
                    if not evidence.get('signer_digest'):
                        result = assess(batch[0]['requests'], evidence['oracle_runs'])[0][1]
                    evidence = evidence['oracle_runs']
                elif 'error' in evidence:
                    result = ('timeout' if evidence['error']['code'] == 'TIMEOUT' else 'crash', 'signer',
                              'signer process failed', evidence['error']['code'])
                elif any('error' in e.get('response', {}) for e in entries):
                    result = ('refusal', 'signer', 'signer refused request', 'SIGNER_REFUSAL')
                counts[result[0]] += 1
                completed += 1
                save(batch, result, evidence, history)
                if third:
                    signing = [dict({k: v for k, v in e['request'].items() if k != 'key_ids'}, op='sighash.legacy')
                               for e in entries]
                    count_requests(third, signing, 'signer_digest', 'reference_excluded')
                    third_unavailable(third, batch, 'the signing preflight failed')
                return True
            batch = built
            for entry in entries:
                revisions['CORE_SIGNER_BLOB'] = entry['response']['ok']['CORE_SIGNER_BLOB']
                revisions['signer_request_blob'] = entry['response']['ok']['request_source_blob']
        requests = [r for case in batch for r in case_requests(case)]
        runs = {}
        for side, program in (('lean', args.oracle), ('core', args.harness)):
            # Do not impose an artificial timeout after the campaign budget expires.
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                if any('error' in run for run in runs.values()):
                    runs[side] = dict(not_run='campaign time budget expired')
                    break
                return False
            # In a proposal run, the harness slot runs proposal-replay with its proposal arguments.
            extra = [proposal_arguments] if proposal and side == 'core' else []
            runs[side] = execute(program, requests, min(args.timeout, remaining), *extra)
            if remaining < args.timeout and runs[side].get('error', {}).get('code') == 'TIMEOUT':
                # The campaign deadline does not establish a program timeout.
                if any('error' in run for name, run in runs.items() if name != side):
                    runs[side] = dict(not_run='campaign time budget expired')
                    break
                return False
        attempts += 1
        results = assess_cases(batch, runs)
        if results and results[0][0] is None and len(batch) > 1:
            evidence = history + [dict(requests=requests, responses=runs)]
            middle = len(batch) // 2
            before = counts['crash'] + counts['timeout'] + sum(batch_counts.values())
            left = visit(batch[:middle], evidence)
            right = visit(batch[middle:], evidence)
            attributed = counts['crash'] + counts['timeout'] + sum(batch_counts.values()) != before
            if left and right and not attributed:
                # A batch-only failure must retain the original stream for replay.
                batch_counts[results[0][1][0]] += 1
                save(batch, results[0][1], runs, history)
            elif not (left and right) and not attributed:
                save(batch, results[0][1], runs, history)
                batch_counts[results[0][1][0]] += 1
            return left and right
        if third:
            third.contain(f"campaign case {batch[0]['case_index']}", third_batch, third, batch, requests, runs,
                          args.timeout)
        completed += len(batch)
        q6_requests += len(requests)
        counts['pass_count'] += len(batch) - len(results)
        failed = {index for index, _ in results}
        offset = 0
        for index, case in enumerate(batch):
            size = len(case_requests(case))
            if 'expected' in case and case.get('input') != 'proposal':
                p = case['plan']
                for key, value in (('branches', p['branch']), ('modes', p['mode']),
                                   ('properties', case['expected']['property']), ('input_positions', p['n']),
                                   ('input_counts', len(p['tx']['inputs'])), ('output_counts', len(p['tx']['outputs'])),
                                   ('selectors', p['selector']), ('flags', p['flags']),
                                   ('lock_times', p['tx']['lock_time']), ('own_sequences', p['tx']['inputs'][p['n']]['sequence']),
                                   ('signer_pairs', p['key_ids'])):
                    reach(key, value)
                for bit in (1, 2, 4, 8, 16, 512, 1024):
                    reach('flag_bits', f'{bit}:{bool(p["flags"] & bit)}')
                for j, item in enumerate(p['tx']['inputs']):
                    if j != p['n']:
                        reach('other_sequences', item['sequence'])
                for h in p['hash_types']:
                    reach('hash_types', h)
                for m in p['mutations']:
                    reach('mutations', m['field'])
                    if m['field'] == 'position':
                        reach('position_moves', f"{p['n']}->{m['new_value']}")
                    if m['field'] == 'other_output':
                        target = m.get('index', 0 if p['n'] else 1)
                        direction = 'before' if target < p['n'] else 'after'
                        for h in set(p['hash_types']):
                            if h & 31 == 3:
                                reach('single_other_outputs', f"{h}:{p['mode']}:{direction}")
                reach('mutations', p['signature_mutation'])
                if 'error' not in runs['core']:
                    reach('errors', runs['core']['responses'][offset + size - 1].get('ok', {}).get('script_error', 'OK'))
                if index not in failed and case['expected'].get('known'):
                    counts['pass_count'] -= 1
                    counts['known'] += 1
                    reach('known', case['expected']['known'])
            offset += size
        for index, result in results:
            counts[result[0]] += 1
            selected = batch if index is None else [batch[index]]
            if index is None:
                evidence = runs
            else:
                start = sum(len(case_requests(c)) for c in batch[:index])
                end = start + len(case_requests(batch[index]))
                evidence = {side: dict(run, responses=run['responses'][start:end], stdout_requests=requests)
                            for side, run in runs.items()}
            save(selected, result, evidence, history)
        return True

    if proposal and not isinstance(cases, list):
        from campaign_proposal import SPACE_SIZE
        selected = min(args.cases, SPACE_SIZE)
    else:
        selected = len(cases)
        for index, case in enumerate(cases):
            case['case_index'] = index
    stream = iter(cases)
    while batch := list(itertools.islice(stream, args.batch_size)):
        if not visit(batch, []):
            break
        if getattr(args, 'stop_after_failure', False) and any(counts[k] for k in ('verdict', 'digest', 'crash', 'timeout')):
            break
    failures = sum(counts[k] for k in ('verdict', 'digest', 'crash', 'timeout')) + sum(batch_counts.values())
    summary = dict(output=str(output), campaign=args.campaign, seed=args.seed, budget=dict(cases=args.cases, seconds=args.seconds),
                   inputs=args.inputs, selection=[] if proposal else [{k: v for k, v in case.items() if k != 'request'} for case in cases],
                   coverage=coverage, q6_requests=q6_requests,
                   selected=selected, completed=completed,
                   exhausted=completed < selected, counts=counts, batch_counts=batch_counts, failures=failures,
                   saved=saved, revisions=revisions, batch_size=args.batch_size,
                   timeout=args.timeout, batches_executed=attempts, elapsed_seconds=time.monotonic() - started)
    (output / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    if third:
        third.workload.update(selected=selected, completed=completed, output=str(output))
        if completed < selected:
            third.coverage.property('campaign workload', 'unavailable',
                                    f'{selected - completed} cases did not complete within the budget')
    return summary


def replay(args):
    """Resend saved requests unchanged and compare their class and failing side."""
    if getattr(args, 'level', None) in ('pin', 'B1', 'B3'):
        return triage_replay(args)
    if getattr(args, 'level', None):
        from campaign_production import replay as production_replay
        return production_replay(args)
    record = json.loads(pathlib.Path(args.failure).read_text())
    if record['format'] != FORMAT:
        raise ValueError('unsupported saved-failure format')
    if record.get('plan_kind') in ('block', 'header'):
        # Design record 0013: the harness gets each request without a block outside the int64_t range.
        from campaign_blocks import replay as replay_blocks
        reproduced, _ = replay_blocks(record, args.oracle, args.harness)
        print(json.dumps(dict(reproduced=reproduced, **{'class': record['class']},
                              failing_side=record['failing_side'])))
        return 0 if reproduced else 1
    if record['signer'] and record['failing_side'] == 'signer':
        if not getattr(args, 'signer', None):
            raise ValueError('signer failures require replay --signer PATH')
        entries = record['signer']
        rerun = execute_signer(args.signer, [e['request'] for e in entries], record['timeout'])
        if 'process' in entries[0]:
            stored = entries[0]['process']
            reproduced = (rerun.get('error', {}).get('code') == stored.get('error', {}).get('code') and
                          rerun.get('returncode') == stored.get('returncode') and
                          rerun.get('stdout') == stored.get('stdout') and rerun.get('stderr') == stored.get('stderr'))
        else:
            reproduced = rerun.get('responses') == [e['response'] for e in entries]
            if record['class'] == 'digest' and reproduced:
                checks = [dict({k: v for k, v in e['request'].items() if k != 'key_ids'}, op='sighash.legacy') for e in entries]
                probes = [execute(p, checks, record['timeout']) for p in (args.oracle, args.harness)]
                reproduced = any('error' not in run and
                                 any(s.get('ok', {}).get('digest_hex') != e['response']['ok']['digest_hex']
                                     for s, e in zip(run['responses'], entries)) for run in probes)
        print(json.dumps(dict(reproduced=reproduced, **{'class': record['class']}, failing_side='signer')))
        return 0 if reproduced else 1
    runs, results = resend(record, args.oracle, args.harness)
    reproduced = any(result[0] == record['class'] and result[1] == record['failing_side']
                     for _, result in results)
    print(json.dumps(dict(reproduced=reproduced, **{'class': record['class']},
                          failing_side=record['failing_side'])))
    return 0 if reproduced else 1


def block_failure(path):
    """A saved failure of a block or header plan of design record 0013, or ValueError."""
    record = json.loads(pathlib.Path(path).read_text())
    if record.get('format') != FORMAT or record.get('plan_kind') not in ('block', 'header'):
        raise ValueError('the checks of design record 0013, section 6.5, need a saved failure of a block or header plan')
    return record


def triage_replay(args):
    """`replay --level pin|B1|B3` of a block failure: record the evidence in the saved failure, and print the
    outcome without requests. A refusal records nothing and exits with status 2."""
    import campaign_triage_blocks as tb
    from campaign_blocks import DeadlineExpired, shared_remaining
    path = pathlib.Path(args.failure)
    record = block_failure(path)
    shared = shared_remaining()
    deadline = None if shared is None else time.monotonic() + shared
    try:
        if args.level == 'B1':
            entry = tb.b1(record, args.oracle, args.harness, deadline)
            status = tb.B1_EXIT[entry['outcome']]
        elif args.level == 'pin':
            entry = tb.pin(record, args.oracle, args.harness, deadline)
            status = tb.B3_EXIT[entry['outcome']]
        else:
            entry = tb.b3(record, args.oracle, args.harness, tb.ls_remote(deadline), deadline)
            status = tb.B3_EXIT[entry['outcome']]
    except tb.Refused as error:
        print(f'campaign: {error}', file=sys.stderr)
        return 2
    except DeadlineExpired as error:
        print(f'campaign: {error}', file=sys.stderr)
        return 3
    tb.store(path, record, entry)
    print(json.dumps(tb.summary(entry)))
    return status


def triage_label(args):
    """`triage`: give a block failure its label of section 6.5 from its evidence and a derivation."""
    import campaign_triage_blocks as tb
    path = pathlib.Path(args.failure)
    record = block_failure(path)
    derivation = json.loads(pathlib.Path(args.derivation).read_text()) if args.derivation else None
    try:
        labelled = tb.label(record, derivation)
    except tb.Refused as error:
        print(f'campaign: {error}', file=sys.stderr)
        return 2
    tb.store(path, record, labelled=labelled)
    print(json.dumps({k: labelled[k] for k in ('label', 'basis')}))
    return 0 if labelled['label'] != 'undetermined' else 1


def resend(record, oracle, harness):
    """Send the stored requests unchanged to both programs and classify their responses again."""
    requests = record['requests']
    runs = {side: execute(program, requests, record['timeout'], record.get('program_arguments', {}).get(side, ()))
            for side, program in (('lean', oracle), ('core', harness))}
    if record.get('plan', {}).get('mode') == 'proposal':
        from campaign_proposal import assess as assess_proposal
        results = assess_proposal([dict(item, requests=[request]) for item, request in
                                   zip(record['plan']['inputs'], requests)], runs)
    elif record.get('plan', {}).get('mode') == 'generated' and record.get('property') != 'Q6':
        cases, offset, signer_offset = [], 0, 0
        for item in record['plan']['inputs']:
            size = 2 * len(item['plan']['key_ids']) + 1
            nsign = len(item['plan']['key_ids'])
            cases.append(dict(item, requests=requests[offset:offset + size],
                              signer=record['signer'][signer_offset:signer_offset + nsign]))
            offset += size
            signer_offset += nsign
        results = assess_cases(cases, runs)
    else:
        results = assess(requests, runs)
    return runs, results


def positive(text):
    """Accept a finite positive duration."""
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError('must be finite and positive')
    return value


def count(text):
    """Accept a count that may be zero."""
    value = int(text)
    if value < 0:
        raise argparse.ArgumentTypeError('must not be negative')
    return value


def positive_int(text):
    """Accept a positive count."""
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError('must be positive')
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    run = commands.add_parser('run')
    run.add_argument('--campaign', choices=('existing', 'generated', 'proposal', 'rejection'), default='existing',
                     help='rejection: the block mutations of design record 0013 against core-oracle-trap')
    run.add_argument('--variant', choices=('faulty', 'corrected'), default='faulty',
                     help='variant of ExampleFaultyLocktime for --campaign proposal')
    run.add_argument('--script', help='with --campaign proposal: run this one script instead of the enumeration')
    run.add_argument('--lock-time', type=int, default=2, help='lock time of --script')
    run.add_argument('--sequence', type=lambda s: int(s, 0), default=0xfffffffe, help='sequence of --script')
    run.add_argument('--signer', help='core-signer executable, required for --campaign generated and rejection')
    run.add_argument('--seed', type=int, required=True)
    run.add_argument('--cases', type=positive_int, default=10000)
    run.add_argument('--seconds', type=positive, default=600)
    run.add_argument('--timeout', type=positive, default=60)
    run.add_argument('--batch-size', type=positive_int, default=2000)
    run.add_argument('--ranges', nargs='+', choices=('short', 'A', 'B', 'C', 'D', 'E1', 'E2', 'F', 'H'),
                     help='rejection: the corpus ranges whose derived states seed the class Supplied state (stage 2)')
    run.add_argument('--corpus', default=str(ROOT / 'build/conformance'),
                     help='rejection: the ranges of scripts/conformance.py fetch')
    run.add_argument('--derived', default=str(ROOT / 'build/derived'),
                     help='rejection: the directory of the derived states that the harness writes')
    run.add_argument('--jobs', type=positive_int, default=4,
                     help='rejection: the whole-set twins of R4 that run at once')
    run.add_argument('--free-derived', type=count, default=8,
                     help='rejection: the free plans on the derived seeds of the first range of --ranges, each with a '
                          'whole-set twin')
    run.add_argument('--free-headers', type=count, default=16,
                     help='rejection: the free header plans, within --cases after the directed plans')
    run.add_argument('--inputs', nargs='+', choices=INPUTS, default=list(INPUTS[:3]))
    run.add_argument('--output', required=True, help='parent directory for fresh runs under build/campaign/')
    third_program.add_arguments(run)
    again = commands.add_parser('replay')
    again.add_argument('--signer', help='replay signing requests for a signer failure, or re-sign at L3')
    again.add_argument('--level', choices=('L1', 'L3', 'pin', 'B1', 'B3'),
                       help='L1 and L3: the production path of design record 0009, section 9.1. pin, B1 and B3: '
                            'the checks of design record 0013, section 6.5, for a block failure. Each is recorded')
    again.add_argument('--target', choices=('pin', 'upstream'), default='pin',
                       help='with --level: label the Core revision as the pin or as current upstream')
    again.add_argument('--revision', help='with --level: the full Core commit that the builds must name')
    again.add_argument('--node', help='with --level L3: a scripts/build_core_node.sh build directory')
    again.add_argument('--candidate-harness',
                       help="with --level L3: the harness that found the candidate (default: the record's replay command)")
    again.add_argument('failure')
    sort = commands.add_parser('triage', help='the label of design record 0013, section 6.5, of a block failure')
    sort.add_argument('--derivation', help='a JSON file: the label, the expected verdict and the cited lines')
    sort.add_argument('failure')
    shrink = commands.add_parser('reduce')
    shrink.add_argument('--max-candidates', type=positive_int, default=2000)
    shrink.add_argument('failure')
    for command in (run, again, shrink):
        command.add_argument('oracle')
        command.add_argument('harness')
    shrink.add_argument('signer', nargs='?', help='core-signer executable, required for a generated failure')
    args = parser.parse_args()
    try:
        with children.guard():
            return dispatch(parser, args)
    except children.Stopped as error:
        print(f'campaign: stopped by {error}; every child was killed and reaped', file=sys.stderr)
        return 128 + (error.signum or signal.SIGTERM)


def dispatch(parser, args):
    """Run one command of `main`, inside its `children.guard`."""
    if args.command == 'triage':
        try:
            return triage_label(args)
        except (OSError, ValueError, KeyError) as error:
            print(f'campaign: {error}', file=sys.stderr)
            return 2
    args.oracle = str(pathlib.Path(args.oracle).resolve())
    args.harness = str(pathlib.Path(args.harness).resolve())
    if args.signer:
        args.signer = str(pathlib.Path(args.signer).resolve())
    try:
        if args.command == 'run' and args.script and args.campaign != 'proposal':
            parser.error('--script requires --campaign proposal')
        if args.command == 'run' and args.campaign in ('generated', 'rejection') and not args.signer:
            parser.error(f'--campaign {args.campaign} requires --signer')
        if args.command == 'run' and args.campaign != 'rejection' and (
                args.free_derived != 8 or args.free_headers != 16):
            parser.error('--free-derived and --free-headers are options of --campaign rejection')
        if args.command == 'replay' and not args.level and (args.revision or args.node or args.candidate_harness or
                                                          args.target != 'pin'):
            parser.error('--target, --revision, --node and --candidate-harness require --level')
        if args.command == 'replay' and args.level in ('pin', 'B1', 'B3') and (
                args.revision or args.node or args.candidate_harness or args.target != 'pin' or args.signer):
            parser.error('--target, --revision, --node, --candidate-harness and --signer are options of L1 and L3')
        for program in (args.oracle, args.harness, *([args.signer] if args.signer else [])):
            if not pathlib.Path(program).is_file() or not os.access(program, os.X_OK):
                raise OSError(f'program is absent or not executable: {program}')
        if args.command == 'replay':
            return replay(args)
        if args.command == 'reduce':
            if json.loads(pathlib.Path(args.failure).read_text()).get('plan_kind') in ('block', 'header'):
                from campaign_reduce_blocks import reduce_command as reduce_blocks
                return reduce_blocks(args)
            from campaign_reduce import reduce_command
            return reduce_command(args)
        output = pathlib.Path(args.output).resolve()
        if not output.is_relative_to(ROOT / 'build/campaign'):
            parser.error('--output must be under this worktree\'s build/campaign/')
        workload = dict(campaign=args.campaign, seed=args.seed, cases=args.cases, seconds=args.seconds,
                        inputs=args.inputs if args.campaign == 'existing' else None,
                        ranges=args.ranges if args.campaign == 'rejection' else None)
        third = third_program.from_arguments(parser, args, 'campaign', workload)
        if third and not third.summary_path.resolve().is_relative_to(ROOT / 'build/campaign'):
            # The summary holds the messages of the third program's failures, which stay private.
            parser.error('--third-summary must be under this worktree\'s build/campaign/')
        if third is None:
            return run_command(args)
        if args.campaign == 'proposal':
            parser.error('--third is not an option of --campaign proposal, whose harness slot runs proposal-replay')
        third.references = {'lean': {'program': args.oracle}, 'core': {'program': args.harness}}
        # Public logs hold counts, never candidate requests or responses.
        third.private = True
        if args.signer:
            third.references['signer'] = {'program': args.signer}
        return third_program.guarded(third, lambda: run_command(args, third))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError, http.client.HTTPException) as error:
        print(f'campaign: {error}', file=sys.stderr)
        return 2


def run_command(args, third=None):
    """The command `run`: 1 after a failure of the references or an exhausted budget, else 0."""
    if third:
        third.handshake(min(args.timeout, 120))
    if args.campaign == 'rejection':
        from campaign_blocks import DeadlineExpired, run as run_blocks
        try:
            summary = run_blocks(args, third=third)
        except DeadlineExpired as error:
            print(f'campaign: {error}', file=sys.stderr)
            return 1
        report = summary['report']
        # Public logs hold counts and the exit conditions, never candidate requests or responses.
        print(json.dumps({**{k: summary[k] for k in ('output', 'completed', 'counts', 'batch_counts', 'failures',
                                                      'exhausted', 'elapsed_seconds')},
                          'payload_changed': report['payload_changed'], 'exit': report['exit']}))
        return 1 if summary['failures'] or summary['exhausted'] or not report['exit']['pass'] else 0
    summary = run_campaign(args, third=third)
    # Public logs contain counts, never candidate requests or responses.
    print(json.dumps({k: summary[k] for k in ('output', 'completed', 'counts', 'batch_counts', 'failures', 'exhausted')}))
    # Flags 0 make every case of the section 8.1 space supported, so an unsupported result means that the search checked nothing.
    unchecked = args.campaign == 'proposal' and summary['counts']['unsupported']
    return 1 if summary['failures'] or summary['exhausted'] or unchecked else 0


if __name__ == '__main__':
    sys.exit(main())
