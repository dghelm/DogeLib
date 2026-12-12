#!/usr/bin/env python3
"""Build, compare, record, pack, fetch and run the groups of the negative corpus.

Usage:
  python3 -I scripts/negative_corpus.py groups --signer SIGNER [--ranges R ...] [--corpus DIR] [--derived DIR]
      [--work DIR] HARNESS
  python3 -I scripts/negative_corpus.py compare [--work DIR]
      [--third PATH --third-format LABEL --third-ops OP[,OP...] --third-summary FILE] ORACLE HARNESS
  python3 -I scripts/negative_corpus.py record [--work DIR] HARNESS_BUILD
  python3 -I scripts/negative_corpus.py pack --tag TAG [--work DIR] [--assets DIR]
  python3 -I scripts/negative_corpus.py check
  python3 -I scripts/negative_corpus.py fetch [--assets DIR] [--output DIR] [GROUP ...]
  python3 -I scripts/negative_corpus.py run [--output DIR] PROGRAM

Design record 0013, stage 5, and docs/conformance.md define the corpus. A group is one file of the
format `dogelib-block-cases/1`, on one state of the chain and the coins.

`groups` takes the directed cases of the rejection search (scripts/campaign_blocks.py,
scripts/campaign_headers.py and scripts/campaign_states.py), as `campaign.py run --campaign
rejection` builds them, and the mined cases of `tests/block/made-chain/cases.json`. A free case has
no site until a person derives one, so no free case enters a group (section 8.4, step 1). It keeps
a block.validate case that aims at a site that block.validate reaches, or that Core accepts. It
keeps a block.header_sequence case only when its index has no failure flag and its failed list is
empty (section 8.6). Each group gets the seed's control, a case that Core accepts with no
mutation. HARNESS derives the states of the ranges, and SIGNER signs the made spends. The ranges
are those of the conformance corpus, without E1 and E2 (section 8.5).

`compare` runs ORACLE and HARNESS on each group with `scripts/case_results.py`. Each pair of
responses must agree under the agreement functions of `scripts/compare_core.py` (section 6.1).
Each case that aims at a site must give, in the harness, the reason, the score and the code of that
site in the table of section 3.2, at its block (property R2). A control must be accepted. The
checker must pass on the oracle's results against the harness's results, in both modes. Every
site and every condition that block.validate reaches, and the nine sites of the header cases, must
have a case (section 8.4).

With --third PATH, --third-format LABEL, --third-ops OP[,OP...] and --third-summary FILE, a third
program also runs each group whose operation it declares (docs/core-harness.md, "The third
program"). It gets the requests of the group in one process, after both references, and each
response must agree with both. Each case that aims at a site must give the site's reason, score and
code in the third program too, and the checker must pass in both modes on its results against the
harness's results. The summary lists each group whose operation the third program does not
declare. The groups, their expectations, `compare.json` and the expected results stay those of the
references.

`record` copies the harness's results to `tests/conformance/cases/<group>/expected.jsonl`, writes
their `SHA256SUMS`, and writes the tables of the groups in `tests/generators.toml`. `pack` compresses
each group with xz, checks the budget of section 8.5, and writes `tests/conformance/cases.json` in
the format `dogelib-case-assets/1`. A group whose published asset had other bytes gets the next
name, such as `negative-<group>-2.json.xz`, so that the bytes of a published name never change.
`check` checks that file against the committed expected
results. `fetch` restores the groups from the release, and `run` runs a dogelib-oracle/1 program on
every group and runs the checker on its results in both modes. All groups share one deadline,
`--seconds`, and each program gets only the time that is left.

The citations refer to src/validation.cpp of Dogecoin Core at e0a1c157791544e818c901bd9341896965afbf9d.
"""

import argparse
import hashlib
import json
import lzma
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))

import campaign_blocks as cb  # noqa: E402
import case_results  # noqa: E402
import children  # noqa: E402
import check_case_results as ccr  # noqa: E402
import fetch_release_blocks as frb  # noqa: E402
import made_chain as mc  # noqa: E402
import third_program  # noqa: E402

ASSETS_FORMAT = 'dogelib-case-assets/1'
CASES_DIR = ROOT / 'tests/conformance/cases'
ASSETS_FILE = ROOT / 'tests/conformance/cases.json'
GENERATORS = ROOT / 'tests/generators.toml'
DEFAULT_WORK = ROOT / 'build/negative-work'
DEFAULT_ASSETS = ROOT / 'build/negative-assets'
DEFAULT_OUTPUT = ROOT / 'build/negative'
REPOSITORY = 'dghelm/DogeLib'
RANGES = ('short', 'A', 'B', 'C', 'D', 'F', 'H')
EXCLUDED_RANGES = ('E1', 'E2')                   # section 8.5: no group on a seed of E1 or E2
GROUP_XZ_MAX = 2_000_000                         # section 8.5: each group asset after xz
TOTAL_XZ_MAX = 25_000_000                        # all group assets together
EXPECTED_MAX = 2_000_000                         # all committed expected results together
MINED_ADJUSTED_TIME = 4102444800                 # 2100-01-01, as the range requests have it

# The sites that block.validate does not reach (section 3.2, its notes, and section 9.2): the oversize
# transaction (line 2972 first), the checkpoint (checkpoints disabled), the weight (a target of
# block.contextual_check_body alone) and the four of AcceptBlockHeader.
NOT_IN_VALIDATE = ('bad-txns-oversize@536', 'bad-fork-prior-to-checkpoint@3099', 'bad-blk-weight@3199',
                   'duplicate@3220', 'bad-prevblk@3231', 'bad-prevblk@3234', 'bad-prevblk@3253')
BLOCK_SITES = tuple(key for key in cb.SITES if key not in NOT_IN_VALIDATE)
assert len(BLOCK_SITES) == 33
# Section 8.6: high-hash, the unknown predecessor and the seven sites of ContextualCheckBlockHeader.
HEADER_SITES = ('high-hash@2934', 'bad-prevblk@3231') + tuple(
    key for key, site in cb.SITES.items() if site[0] == 'ContextualCheckBlockHeader')
assert len(HEADER_SITES) == 9
BLOCK_CONDITIONS = tuple((site, condition) for site, conditions in cb.CONDITIONS.items() if site in BLOCK_SITES
                         for condition in conditions)
# The site of each mined case (scripts/made_chain.py, MINED), from the table of docs/campaign.md, B2.
MINED_SITES = {
    'inputs-duplicate': ('bad-txns-inputs-duplicate@557', None),
    'time-too-old': ('time-too-old@3104', None),
    'cb-multiple': ('bad-cb-multiple@2980', None),
    'size-1000001': ('bad-blk-length@2973', 'base size above 1,000,000 bytes'),
    'sigops-p2sh': ('bad-blk-sigops@1969', None),
    'nonfinal-height-coinbase': ('bad-txns-nonfinal@3141', None),
    'witness': ('unexpected-witness@3187', None),
    'bip30': ('bad-txns-BIP30@1886', None),
    'premature-spend': ('bad-txns-premature-spend-of-coinbase@1436', None),
    'cb-amount': ('bad-cb-amount@2001', None),
    'script-op-return': ('mandatory-script-verify-flag-failed@1512', None),
    'mature-spend': None,
}
assert set(MINED_SITES) == set(mc.MINED.values())


class CorpusError(Exception):
    """A case, a group or a file that breaks a rule of the corpus."""


def git(*arguments: str) -> str:
    done = children.run(['git', '-C', str(ROOT), *arguments], timeout=60, text=True)
    if done.returncode != 0:
        raise subprocess.CalledProcessError(done.returncode, done.args, done.stdout, done.stderr)
    return done.stdout.strip()


def canonical(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


# ---------------------------------------------------------------------------
# groups


def group_of(plan: dict) -> tuple[str, dict]:
    """The name and the `seed` object of the group of a plan."""
    seed = plan['seed']
    kind = seed['kind']
    if kind in ('made', 'real'):
        h = seed['height']
        return f'rule-change-{h}', {'source': 'rule-changes', 'height': h,
                                    'hash_display': cb.sha256d(cb.rule_blocks()[h][:80])[::-1].hex()}
    if kind == 'genesis':
        return f"genesis-{seed['height']}", {'source': 'made-genesis-chain', 'height': seed['height'],
                                             'hash_display': None}
    if kind == 'derived':
        if seed['range'] in EXCLUDED_RANGES:
            raise CorpusError(f"a case on the range {seed['range']}")
        import campaign_states as cs
        st = cs.state(seed['range'], seed['height'])
        return f"{seed['range']}-{seed['height']}", {'source': seed['range'], 'height': seed['height'],
                                                     'hash_display': cb.sha256d(st.block[:80])[::-1].hex()}
    if kind == 'mainnet':
        return f"headers-{seed['fixture']}", {'source': f"headers-{seed['fixture']}", 'height': None,
                                              'hash_display': None}
    if kind == 'regtest':
        return 'headers-regtest', {'source': 'regtest-header-sequences', 'height': None, 'hash_display': None}
    raise CorpusError(f'a seed of the kind {kind}')


def flagless(request: dict) -> bool:
    """Section 8.6: an index without a failure flag and an empty failed list."""
    return not request['failed_blocks'] and not any(e['failed_valid'] or e['failed_child'] for e in request['index'])


def expectation(plan: dict, request: dict) -> dict | None:
    """The expected verdict of the case: None for a case that Core accepts, else the site, the condition,
    the reason, the score, the code and the block (or the header) that Core rejects."""
    expected = plan['expected']
    if expected is None:
        return None
    out = {k: expected[k] for k in ('site', 'condition', 'reason', 'dos', 'code')}
    if plan['op'] == 'block.header_sequence':
        out['position'] = expected['position']
    else:
        out['block'] = len(request['blocks_hex']) - 1 - (1 if plan.get('then_real') else 0)
    return out


def wanted(plan: dict, request: dict) -> bool:
    if plan.get('mode') != 'directed':
        return False
    site = plan['expected'] and plan['expected']['site']
    if plan['op'] == 'block.validate':
        return site is None or site in BLOCK_SITES
    if plan['op'] == 'block.header_sequence':
        return flagless(request) and (site is None or site in HEADER_SITES)
    return False


def control_plan(name: str, plans: list[dict]) -> dict | None:
    """A control for a group of made blocks that lacks one: the made block of the context alone."""
    seed = plans[0]['seed']
    if seed['kind'] in ('made', 'real'):
        return cb.plan(cb.made(seed['height']), [], cb.ACCEPTED, rule='the made block of the context alone',
                       cls='Control')
    if seed['kind'] == 'genesis':
        return cb.plan({'kind': 'genesis', 'height': seed['height']}, [], cb.ACCEPTED,
                       rule='the made block of the genesis chain alone', cls='Control')
    return None


def is_control(plan: dict) -> bool:
    return plan['expected'] is None and not plan['mutations'] and not plan.get('unnamed')


def distinct(name: str, rows: list[tuple[dict, dict, dict | None]]) -> list[tuple[dict, dict, dict | None]]:
    """The rows without each one whose request repeats the request of an earlier row, which would test
    nothing new. A repeated request must have the expectation of the earlier row."""
    seen, out = {}, []
    for row in rows:
        key = canonical(row[1])
        if key in seen:
            if seen[key] != row[2]:
                raise CorpusError(f'{name}: one request with two expectations')
            print(f"{name}: dropped a case that repeats an earlier request: {row[0].get('rule', '')[:60]}",
                  file=sys.stderr)
            continue
        seen[key] = row[2]
        out.append(row)
    return out


def build_plans(plans: list[dict], signer: str) -> list[tuple[dict, dict]]:
    """Each plan with its one request. Made spends get the signatures of `signer`, as in make_cases."""
    collect = cb.Collect()
    built = []
    for p in plans:
        collect.hit = False
        try:
            requests = cb.build(p, collect)
            cb.check_plan(p, requests)
        except (cb.PayloadChanged, cb.Skip) as error:
            if p.get('mode') == 'directed' and p['expected'] is not None:
                print(f"dropped {p['expected']['site']}: {type(error).__name__} {error}", file=sys.stderr)
            continue
        built.append([p, requests, collect.hit])
    if collect.requests:
        signatures = cb.sign_all(signer, list(collect.requests.values()))
        for row in built:
            if row[2]:
                row[1] = cb.build(row[0], signatures)
    out = []
    for p, requests, _ in built:
        if len(requests) != 1:
            raise CorpusError(f'a plan with {len(requests)} requests')
        out.append((p, requests[0]))
    return out


def mined_cases() -> list[tuple[dict, dict, dict | None]]:
    """The mined cases: the plan-like row, the request from the empty set, and the expectation."""
    import campaign_node_blocks as nb
    chain = nb.mainnet_chain()
    out = []
    for row in mc.mined_blocks():
        request = {'op': 'block.validate', 'mode': 'allow_witness', 'check_pow': True, 'check_merkle_root': True,
                   'adjusted_time': MINED_ADJUSTED_TIME, 'chain': [], 'bip34_ancestor_hex': None, 'coins': [],
                   'blocks_hex': [b.hex() for b in chain] + [row['raw'].hex()]}
        site = MINED_SITES[row['name']]
        expected = None
        if site is not None:
            _, reason, _, dos, code = cb.SITES[site[0]]
            if row['expected'] != reason and not row['expected'].startswith(reason + ' ('):
                raise CorpusError(f"the mined case {row['name']} expects {row['expected']}, not a reason of {site[0]}")
            expected = {'site': site[0], 'condition': site[1], 'reason': row['expected'], 'dos': dos, 'code': code,
                        'block': len(request['blocks_hex']) - 1}
        plan = {'class': row['cls'], 'name': row['name'], 'rule': row['site']}
        out.append((plan, request, expected))
    return out


def slug(expected: dict | None) -> str:
    if expected is None:
        return 'accepted'
    reason, line = expected['site'].split('@')
    return f'{reason}-{line}'


def make_group(name: str, seed: dict, rows: list[tuple[dict, dict, dict | None]]) -> tuple[dict, dict]:
    """The group file and its sidecar of expectations. `rows` holds the control first."""
    op = rows[0][1]['op']
    field = 'headers' if op == 'block.header_sequence' else 'blocks_hex'
    shared = {k: v for k, v in rows[0][1].items() if k != field}
    cases, sidecar = [], {}
    for i, (plan, request, expected) in enumerate(rows):
        if set(request) != set(shared) | {field}:
            raise CorpusError(f'{name}: a request with other keys')
        case_name = 'control' if i == 0 else f'{i:03d}-{slug(expected)}'
        # The control of each group has the class Control, which no other case has (docs/conformance.md).
        cls = ccr.CONTROL if i == 0 else plan['class'][0] if isinstance(plan['class'], list) else plan['class']
        site = None if expected is None else f"src/validation.cpp:{cb.SITES[expected['site']][2]}"
        replace = {k: request[k] for k in shared if request[k] != shared[k]}
        cases.append({'case': case_name, 'class': cls, 'site': site, 'replace': replace, field: request[field]})
        sidecar[case_name] = {'expected': expected, 'rule': plan.get('rule', ''), 'mutations': plan.get('mutations', [])}
    group = {'format': ccr.GROUP_FORMAT, 'group': name, 'seed': seed, 'request': shared, 'cases': cases}
    # The request of each case must be the request of its plan (docs/conformance.md, the request of a case).
    for (plan, request, _), rebuilt in zip(rows, case_results.requests_of(group)):
        rebuilt.pop('id')
        if rebuilt != request:
            raise CorpusError(f'{name}: a case does not give the request of its plan')
    return group, sidecar


def groups(args) -> int:
    names = args.ranges
    if any(n in EXCLUDED_RANGES for n in names) or not set(names) <= set(RANGES):
        raise CorpusError(f'the ranges must be among {", ".join(RANGES)}')
    plans = cb.directed_plans()
    if names:
        ns = argparse.Namespace(ranges=names, corpus=args.corpus, harness=args.harness, timeout=args.timeout,
                                derived=args.derived, seed=0, cases=0)
        derived_directed, _ = cb.derived_cases(ns, {}, None)
        plans += derived_directed
    rows = {}
    seeds = {}
    for p, request in build_plans(plans, args.signer):
        if not wanted(p, request):
            continue
        name, seed = group_of(p)
        seeds[name] = seed
        rows.setdefault(name, []).append((p, request, expectation(p, request)))
    for name in list(rows):
        controls = [r for r in rows[name] if is_control(r[0])]
        if not controls:
            extra = control_plan(name, [r[0] for r in rows[name]])
            if extra is None:
                raise CorpusError(f'{name}: no control')
            (p, request), = build_plans([extra], args.signer)
            controls = [(p, request, None)]
            rows[name].append(controls[0])
        rows[name].remove(controls[0])
        rows[name].insert(0, controls[0])
        rows[name] = distinct(name, rows[name])
    mined = mined_cases()
    control = next(r for r in mined if r[2] is None)
    rows['made-chain-31'] = distinct('made-chain-31', [control] + [r for r in mined if r is not control])
    seeds['made-chain-31'] = {'source': 'made-chain', 'height': mc.CASES_HEIGHT, 'hash_display': None}
    out = pathlib.Path(args.work)
    (out / 'groups').mkdir(parents=True, exist_ok=True)
    (out / 'expect').mkdir(parents=True, exist_ok=True)
    for old in (out / 'groups').glob('*.json'):
        old.unlink()
    total = 0
    for name in sorted(rows):
        group, sidecar = make_group(name, seeds[name], rows[name])
        (out / 'groups' / f'{name}.json').write_bytes(canonical(group))
        (out / 'expect' / f'{name}.json').write_bytes(canonical(sidecar))
        total += len(group['cases'])
        print(f"{name}: {len(group['cases'])} cases")
    coverage = cover(out)
    if coverage:
        raise CorpusError('the groups lack ' + '; '.join(coverage))
    print(f'{len(rows)} groups, {total} cases in {out / "groups"}')
    return 0


def cover(work: pathlib.Path) -> list[str]:
    """The sites and the conditions that no case of the groups aims at (section 8.4)."""
    block, header, conditions = set(), set(), set()
    mismatched = []
    names = sorted(p.name for p in (work / 'groups').glob('*.json'))
    if names != sorted(p.name for p in (work / 'expect').glob('*.json')):
        mismatched.append('the groups and their expectations are not the same files')
    for name in names:
        group = json.loads((work / 'groups' / name).read_text())
        expect_path = work / 'expect' / name
        sidecar = json.loads(expect_path.read_text()) if expect_path.is_file() else {}
        cases = [case['case'] for case in group['cases']]
        # Count only the expectations of the cases that the group holds, so that a removed case does
        # not count for its site.
        if sorted(cases) != sorted(sidecar):
            mismatched.append(f'the expectations of {name[:-5]} are not those of its cases')
        target = header if group['request']['op'] == 'block.header_sequence' else block
        for case in cases:
            if case not in sidecar:
                continue
            e = sidecar[case]['expected']
            if e is not None:
                target.add(e['site'])
                if target is block and e['condition'] is not None:
                    conditions.add((e['site'], e['condition']))
    missing = mismatched + [f'the block site {s}' for s in BLOCK_SITES if s not in block]
    missing += [f'the header site {s}' for s in HEADER_SITES if s not in header]
    missing += [f'the condition {s}: {c}' for s, c in BLOCK_CONDITIONS if (s, c) not in conditions]
    missing += [f'a site outside the corpus, {s}' for s in sorted((block - set(BLOCK_SITES)) | (header - set(HEADER_SITES)))]
    return missing


# ---------------------------------------------------------------------------
# compare


def r2(name: str, case: str, op: str, expected: dict | None, result: dict) -> str | None:
    """Property R2 on the harness's result: the reason, the score and the code of the site, at its block."""
    if op == 'block.header_sequence':
        if expected is None:
            return None if result['valid'] is True else f'{name}/{case}: Core rejects the control'
        got = (result['valid'], result['failed_at'], result['reject_reason'], result['dos'], result['reject_code'])
        want = (False, expected['position'], expected['reason'], expected['dos'], expected['code'])
        return None if got == want else f'{name}/{case}: Core gives {got}, the site gives {want}'
    records = result['blocks']
    if expected is None:
        return None if all(r['valid'] for r in records) else f'{name}/{case}: Core rejects a block of the control'
    target = expected['block']
    if not all(r['valid'] for r in records[:target]):
        return f'{name}/{case}: Core rejects a block before the case'
    r = records[target]
    got = (r['valid'], r['reject_reason'], r['dos'], r['reject_code'])
    want = (False, expected['reason'], expected['dos'], expected['code'])
    if got != want:
        return f'{name}/{case}: Core gives {got}, the site gives {want}'
    if not all(x['valid'] for x in records[target + 1:]):
        return f'{name}/{case}: Core rejects the real block after the rejected candidate'
    return None


def checker(path: pathlib.Path, results: pathlib.Path, expected: pathlib.Path, mode: list[str]) -> tuple[int, str]:
    """`scripts/check_case_results.py` on one group in one mode: its status and its output."""
    code, out, err = in_session([sys.executable, '-I', str(ROOT / 'scripts/check_case_results.py'), *mode,
                                 '--group', str(path), str(results), str(expected)], 600)
    return code, out.strip() or err.strip()


SITES, CHECKERS = 'sites of the cases', {(): 'case checker', ('--verdict-only',): 'case checker, verdict only'}


def third_group(third, name: str, group: dict, requests: list[dict], responses: dict, sidecar: dict,
                timeout: float) -> list[dict] | None:
    """The third program on one group, after both references: each response against both, and
    property R2 on each case. R2 and the results run also after a failed comparison of a response, so
    that each wrong field fails each check that reads it. Returns the lines of its results, or None
    when a response of the third program has no `ok` object or no line of the results."""
    import compare_core
    op = group['request']['op']
    for request, ours, core in zip(requests, responses['oracle'], responses['core']):
        third.coverage.baseline(op, 'group', compare_core.compare(request, ours, core) is None)
    judged = third.compare_requests(requests, responses['oracle'], responses['core'], 'group', name, timeout)

    def unavailable(reason: str) -> None:
        for property_name in (SITES, *CHECKERS.values()):
            third.coverage.property(property_name, 'unavailable', reason)

    if not third.supports(op):
        third.workload.setdefault('omitted_groups', []).append(name)
        print(f'{name}: no third program run, because {op} is not declared')
        unavailable(f'{op} is not declared')
        return None
    if len(judged) != len(requests):
        unavailable('the third program did not answer')
        return None
    lines, complete = [], True
    for i, (case, request) in enumerate(zip(group['cases'], requests)):
        judgement, resp = judged[i]
        ok = third_program.project(request, resp)[0].get('ok')
        if judgement.outcome != 'compared' or not isinstance(ok, dict):
            if case['case'] in sidecar:
                third.coverage.property(SITES, 'unavailable', 'no compared result of the third program on the case')
            complete = False
            continue
        if case['case'] in sidecar:
            try:
                failure = r2(name, case['case'], op, sidecar[case['case']]['expected'], ok)
            except (KeyError, TypeError, IndexError) as error:
                failure = f"{name}/{case['case']}: the result lacks {error}"
            if failure:
                third.fail('SITE', name, f'{third.name}: {failure}')
            third.coverage.property(SITES, 'failed' if failure else 'passed', 'another reason, score or code' if failure else '')
        try:
            lines.append(case_results.case_line(case, op, ok))
        except case_results.ResultsError as error:
            third.fail('RESULTS', name, f'{third.name}: {error}')
            complete = False
    if not complete:
        for property_name in CHECKERS.values():
            third.coverage.property(property_name, 'unavailable', 'a response of the third program has no results')
        return None
    return lines


def third_checker(third, name: str, path: pathlib.Path, work: pathlib.Path, group_sha256: str, lines: list[dict]) -> None:
    """The checker in both modes on the third program's results against the harness's results."""
    head = {'format': ccr.FORMAT, 'group': name, 'group_sha256': group_sha256}
    results = work / 'results' / f'{name}.third.jsonl'
    results.write_text(''.join(json.dumps(x, sort_keys=True) + '\n' for x in [head] + lines))
    for mode, property_name in CHECKERS.items():
        code, out = checker(path, results, work / 'results' / f'{name}.core.jsonl', list(mode))
        if code != 0:
            third.fail('RESULTS', name, f'{property_name} fails on {third.name}: {out}')
        third.coverage.property(property_name, 'passed' if code == 0 else 'failed',
                                '' if code == 0 else 'the results differ from the harness\'s')


def compare(args, third=None) -> int:
    import compare_core
    if third:
        third.references = {'lean': {'program': args.oracle}, 'core': {'program': args.harness}}
        third.handshake(120)
    work = pathlib.Path(args.work)
    failures = []
    summary = {}
    for path in sorted((work / 'groups').glob('*.json')):
        name = path.stem
        group, group_sha256 = ccr.read_group(str(path))
        sidecar = json.loads((work / 'expect' / path.name).read_text())
        requests = case_results.requests_of(group)
        responses = {}
        for side, program in (('oracle', args.oracle), ('core', args.harness)):
            began = time.monotonic()
            keep = work / 'responses' / name / side
            responses[side] = run_raw([program], requests, args.timeout, keep)
            summary.setdefault(name, {})[f'{side}_seconds'] = round(time.monotonic() - began, 1)
        op = group['request']['op']
        lines = {'oracle': [], 'core': []}
        for case, request, ours, core in zip(group['cases'], requests, responses['oracle'], responses['core']):
            failure = compare_core.compare(request, ours, core)
            if failure:
                failures.append(f"{name}/{case['case']}: the programs disagree: {failure[1]}")
                continue
            if 'ok' not in core:
                failures.append(f"{name}/{case['case']}: Core refuses the request")
                continue
            if case['case'] not in sidecar:
                failures.append(f"{name}/{case['case']}: the case has no expectation")
                continue
            failure = r2(name, case['case'], op, sidecar[case['case']]['expected'], core['ok'])
            if failure:
                failures.append(failure)
            for side, response in (('oracle', ours), ('core', core)):
                try:
                    lines[side].append(case_results.case_line(case, op, response['ok']))
                except case_results.ResultsError as error:
                    failures.append(f'{name}: {side}: {error}')
        third_lines = third_group(third, name, group, requests, responses, sidecar, args.timeout) if third else None
        if failures:
            if third_lines is not None:
                for property_name in CHECKERS.values():
                    third.coverage.property(property_name, 'unavailable', 'a check of the references failed')
            continue
        head = {'format': ccr.FORMAT, 'group': name, 'group_sha256': group_sha256}
        for side in lines:
            (work / 'results').mkdir(exist_ok=True)
            (work / 'results' / f'{name}.{side}.jsonl').write_text(
                ''.join(json.dumps(x, sort_keys=True) + '\n' for x in [head] + lines[side]))
        for mode in ([], ['--verdict-only']):
            code, out = checker(path, work / 'results' / f'{name}.oracle.jsonl', work / 'results' / f'{name}.core.jsonl',
                                mode)
            if code != 0:
                failures.append(f'{name}: the checker fails on the oracle: {out}')
        if third_lines is not None:
            third_checker(third, name, path, work, group_sha256, third_lines)
        summary[name].update(cases=len(group['cases']), group_sha256=group_sha256,
                             results_sha256=frb.sha256_file(work / 'results' / f'{name}.core.jsonl'))
        print(f"{name}: {len(group['cases'])} cases agree, each at its site; "
              f"oracle {summary[name]['oracle_seconds']} s, Core {summary[name]['core_seconds']} s")
    coverage = cover(work)
    failures += [f'the groups lack {m}' for m in coverage]
    for failure in failures:
        print('FAIL', failure)
    if failures:
        return 1
    run = {'commit': git('rev-parse', 'HEAD'), 'scripts_commit': git('log', '-1', '--format=%H', '--', 'scripts'),
           'clean': children.run(['git', '-C', str(ROOT), 'diff', '--quiet', 'HEAD'], timeout=60).returncode == 0,
           'oracle': args.oracle, 'harness': args.harness}
    (work / 'compare.json').write_text(json.dumps({'run': run, 'groups': summary}, indent=1, sort_keys=True) + '\n')
    print(f'PASS: {len(summary)} groups')
    return 0


def run_raw(program: list[str], requests: list[dict], timeout: float, keep: pathlib.Path) -> list[dict]:
    """The complete responses of one process of `program`, without the checks of an `ok` object: the
    comparison reads errors too."""
    text = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in requests)
    keep.mkdir(parents=True, exist_ok=True)
    (keep / 'requests.jsonl').write_text(text)
    with tempfile.TemporaryFile() as stdin:
        stdin.write(text.encode())
        stdin.seek(0)
        try:
            done = case_results.run_program(program, stdin, timeout)
        except case_results.ResultsError as error:
            raise CorpusError(f'{program[0]}: {error}') from None
    (keep / 'responses.jsonl').write_bytes(done.stdout)
    if done.returncode != 0:
        raise CorpusError(f'{program[0]} exited with status {done.returncode}')
    lines = done.stdout.decode().splitlines()
    if len(lines) != len(requests):
        raise CorpusError(f'{program[0]} wrote {len(lines)} responses to {len(requests)} requests')
    out = [json.loads(line) for line in lines]
    if [r.get('id') for r in out] != [r['id'] for r in requests]:
        raise CorpusError(f'{program[0]} answered with other ids')
    return out


# ---------------------------------------------------------------------------
# record, pack, check


GENERATORS_KEY = 'tests/conformance/cases/'


def record(args) -> int:
    work = pathlib.Path(args.work)
    compared = json.loads((work / 'compare.json').read_text())
    summary, run = compared['groups'], compared['run']
    stamp = dict(line.split(' ', 1) for line in (pathlib.Path(args.harness_build) / 'core.stamp').read_text().splitlines()
                 if ' ' in line)
    if 'pin' not in stamp:
        raise CorpusError('the harness build names no pinned Core commit')
    # The comparison ran at `commit`: the tools of the run and the source of the oracle build. A run
    # on a tree with changes that no commit holds names no such commit, so it cannot be recorded.
    if not run['clean']:
        raise CorpusError('the comparison ran on a tree with changes that no commit holds; commit them and compare again')
    if CASES_DIR.exists():
        shutil.rmtree(CASES_DIR)
    sums, tables, total = [], [], 0
    for name, entry in sorted(summary.items()):
        target = CASES_DIR / name / 'expected.jsonl'
        target.parent.mkdir(parents=True)
        shutil.copyfile(work / 'results' / f'{name}.core.jsonl', target)
        sha256 = frb.sha256_file(target)
        if sha256 != entry['results_sha256']:
            raise CorpusError(f'{target}: not the results of the compared run')
        total += target.stat().st_size
        sums.append(f'{sha256}  {name}/expected.jsonl\n')
        tables.append(f'''
[generators."{GENERATORS_KEY}{name}/expected.jsonl"]
format = "dogelib-case-results/1"
program = "build/core-harness/core-oracle: the Core harness of scripts/build_core_harness.sh, without --trap-overflow"
core_repository = "dogecoin/dogecoin"
core_commit = {json.dumps(stamp["pin"])}
dogelib_commit = {json.dumps(run["commit"])}
scripts_commit = {json.dumps(run["scripts_commit"])}
compiler = {json.dumps(stamp.get("cxx", ""))}
agreed = ".lake/build/bin/dogelib-oracle, built from the DogeLib commit dogelib_commit"
command = "python3 -I scripts/negative_corpus.py compare .lake/build/bin/dogelib-oracle build/core-harness/core-oracle"
date = {json.dumps(time.strftime('%Y-%m-%d', time.gmtime()))}
group_sha256 = {json.dumps(entry["group_sha256"])}
results_sha256 = {json.dumps(sha256)}
cases = {entry["cases"]}
core_seconds = {entry["core_seconds"]}
oracle_seconds = {entry["oracle_seconds"]}
''')
    if total > EXPECTED_MAX:
        raise CorpusError(f'the expected results have {total} bytes, above the budget of {EXPECTED_MAX}')
    (CASES_DIR / 'SHA256SUMS').write_text(''.join(sums))
    text = GENERATORS.read_text()
    marker = f'\n[generators."{GENERATORS_KEY}'
    if marker in text:
        text = text[:text.index(marker)].rstrip('\n') + '\n'
    GENERATORS.write_text(text + ''.join(tables))
    print(f'wrote {len(sums)} expected-results files, {total} bytes, {CASES_DIR / "SHA256SUMS"} and {GENERATORS}')
    return 0


def asset_name(name: str, revision: int) -> str:
    """The asset of the group `name`. A group whose content changes after its upload gets the next
    revision, so that a published asset keeps its bytes under its name."""
    return f'negative-{name}.json.xz' if revision == 1 else f'negative-{name}-{revision}.json.xz'


def asset_revision(name: str, asset) -> int | None:
    """The revision of an asset name of the group `name`, or None for another name."""
    if not isinstance(asset, str):
        return None
    if asset == asset_name(name, 1):
        return 1
    prefix, suffix = f'negative-{name}-', '.json.xz'
    number = asset[len(prefix):-len(suffix)] if asset.startswith(prefix) and asset.endswith(suffix) else ''
    if not number.isascii() or not number.isdigit() or number.startswith('0') or int(number) < 2:
        return None
    return int(number)


def pack(args) -> int:
    work, assets = pathlib.Path(args.work), pathlib.Path(args.assets)
    assets.mkdir(parents=True, exist_ok=True)
    published = {e['name']: e for e in load_assets()['groups']} if ASSETS_FILE.exists() else {}
    entries, total = [], 0
    for path in sorted((work / 'groups').glob('*.json')):
        group, _ = ccr.read_group(str(path))
        if group['seed']['source'] in EXCLUDED_RANGES:
            raise CorpusError(f'{path.stem}: a group on {group["seed"]["source"]}')
        content = path.read_bytes()
        data = lzma.compress(content, format=lzma.FORMAT_XZ, preset=9 | lzma.PRESET_EXTREME)
        if len(data) > GROUP_XZ_MAX:
            raise CorpusError(f'{path.stem}: {len(data)} bytes after xz, above the budget of {GROUP_XZ_MAX}')
        total += len(data)
        old = published.get(path.stem)
        asset_sha256 = hashlib.sha256(data).hexdigest()
        if old is None:
            asset = asset_name(path.stem, 1)
        elif old['asset_sha256'] == asset_sha256:
            asset = old['asset']
        else:
            asset = asset_name(path.stem, asset_revision(path.stem, old['asset']) + 1)
        (assets / asset).write_bytes(data)
        entries.append({'name': path.stem, 'cases': len(group['cases']), 'asset': asset, 'asset_bytes': len(data),
                        'asset_sha256': asset_sha256, 'bytes': len(content),
                        'sha256': hashlib.sha256(content).hexdigest()})
        print(f'{asset}: {len(data)} bytes, {len(content)} bytes decompressed')
    if total > TOTAL_XZ_MAX:
        raise CorpusError(f'the assets have {total} bytes, above the budget of {TOTAL_XZ_MAX}')
    ASSETS_FILE.write_text(json.dumps({'format': ASSETS_FORMAT, 'repository': REPOSITORY, 'tag': args.tag,
                                       'groups': entries}, indent=2) + '\n')
    print(f'{len(entries)} assets, {total} bytes in all; wrote {ASSETS_FILE}')
    return check(args)


def load_assets(path: pathlib.Path | None = None) -> dict:
    """Read and validate the assets file in the format dogelib-case-assets/1."""
    path = path or ASSETS_FILE
    try:
        release = json.loads(path.read_text())
    except (OSError, ValueError) as error:
        raise CorpusError(f'{path}: cannot read: {type(error).__name__}') from None
    if not isinstance(release, dict) or sorted(release) != ['format', 'groups', 'repository', 'tag'] \
            or release['format'] != ASSETS_FORMAT:
        raise CorpusError(f'{path}: not a file of the format {ASSETS_FORMAT}')
    repository, tag, groups_ = release['repository'], release['tag'], release['groups']
    if (not isinstance(repository, str) or len(repository.split('/')) != 2
            or not all(frb.is_name(part) for part in repository.split('/')) or not frb.is_name(tag)):
        raise CorpusError(f'{path}: malformed repository or tag')
    keys = ['asset', 'asset_bytes', 'asset_sha256', 'bytes', 'cases', 'name', 'sha256']
    if not isinstance(groups_, list) or not groups_:
        raise CorpusError(f'{path}: no group')
    for entry in groups_:
        if (not isinstance(entry, dict) or sorted(entry) != keys or not frb.is_name(entry['name'])
                or asset_revision(entry['name'], entry['asset']) is None or not frb.is_count(entry['cases'])
                or not frb.is_count(entry['bytes']) or not frb.is_count(entry['asset_bytes'])
                or not frb.is_sha256(entry['sha256']) or not frb.is_sha256(entry['asset_sha256'])):
            raise CorpusError(f'{path}: malformed group entry {entry!r:.80}')
    names = [e['name'] for e in groups_]
    if names != sorted(set(names)):
        raise CorpusError(f'{path}: the groups are not in order, or a name repeats')
    return release


def check(args=None, path: pathlib.Path | None = None, cases_dir: pathlib.Path | None = None) -> int:
    """The assets file names one group for each committed expected-results file, with its SHA-256, its
    number of cases and the budget of section 8.5; SHA256SUMS pins each expected-results file."""
    path, cases_dir = path or ASSETS_FILE, cases_dir or CASES_DIR
    release = load_assets(path)
    failures = []
    on_disk = sorted(p.parent.name for p in cases_dir.glob('*/expected.jsonl'))
    names = [e['name'] for e in release['groups']]
    if names != on_disk:
        failures.append(f'the groups of {path.name} are not those of {cases_dir}')
    sums = {}
    for line in (cases_dir / 'SHA256SUMS').read_text().splitlines():
        digest, file = line.split('  ', 1)
        sums[file] = digest
    if sorted(sums) != [f'{n}/expected.jsonl' for n in on_disk]:
        failures.append('SHA256SUMS does not pin exactly the expected-results files')
    total_asset, total_expected = 0, 0
    for entry in release['groups']:
        expected = cases_dir / entry['name'] / 'expected.jsonl'
        if not expected.is_file():
            continue
        total_expected += expected.stat().st_size
        total_asset += entry['asset_bytes']
        lines = expected.read_text().splitlines()
        head = json.loads(lines[0])
        if head.get('group_sha256') != entry['sha256'] or head.get('group') != entry['name']:
            failures.append(f"{entry['name']}: the expected results name another group file")
        if len(lines) - 1 != entry['cases']:
            failures.append(f"{entry['name']}: {len(lines) - 1} case lines for {entry['cases']} cases")
        if frb.sha256_file(expected) != sums.get(f"{entry['name']}/expected.jsonl"):
            failures.append(f"{entry['name']}: SHA256SUMS does not pin the expected results")
        if entry['asset_bytes'] > GROUP_XZ_MAX:
            failures.append(f"{entry['name']}: the asset is above the budget of {GROUP_XZ_MAX} bytes")
        if any(entry['name'].startswith(f'{r}-') for r in EXCLUDED_RANGES):
            failures.append(f"{entry['name']}: a group on a seed of E1 or E2")
    if total_asset > TOTAL_XZ_MAX:
        failures.append(f'the assets have {total_asset} bytes, above {TOTAL_XZ_MAX}')
    if total_expected > EXPECTED_MAX:
        failures.append(f'the expected results have {total_expected} bytes, above {EXPECTED_MAX}')
    for failure in failures:
        print('FAIL', failure)
    if failures:
        return 1
    print(f"ok {path.name}: {len(names)} groups, {sum(e['cases'] for e in release['groups'])} cases, "
          f'{total_asset} bytes of assets and {total_expected} bytes of expected results')
    return 0


# ---------------------------------------------------------------------------
# fetch, run


def fetch(args) -> int:
    release = load_assets()
    output = pathlib.Path(args.output)
    output.mkdir(parents=True, exist_ok=True)
    chosen = set(args.groups)
    unknown = chosen - {e['name'] for e in release['groups']}
    if unknown:
        raise CorpusError(f'no group {sorted(unknown)[0]}')
    for entry in release['groups']:
        if chosen and entry['name'] not in chosen:
            continue
        try:
            source = frb.restore_file(release, entry, output / f"{entry['name']}.json",
                                      pathlib.Path(args.assets) if args.assets else None, frb.download, 120.0)
        except frb.AssetError as error:
            raise CorpusError(str(error)) from None
        print(f"{entry['name']}: {source}")
    return 0


def in_session(command: list[str], timeout: float) -> tuple[int, str, str]:
    """Run `command` through `children`, and reap its process group on every way out. At the deadline
    or on a signal, the group first gets SIGTERM, so that `case_results.py` can kill the program that it
    started in a session of its own, and SIGKILL after five seconds."""
    child = children.spawn(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           text=True)
    try:
        out, err = children.communicate(child, timeout=max(timeout, 0.1))
    except subprocess.TimeoutExpired:
        children.reap(child, grace=5)
        return 124, '', 'the group ran past the deadline'
    finally:
        children.reap(child, grace=5)
    return child.returncode, out, err


def run(args) -> int:
    release = load_assets()
    output = pathlib.Path(args.output)
    failures = []
    began = time.monotonic()
    deadline = began + args.seconds
    for entry in release['groups']:
        left = deadline - time.monotonic()
        if left <= 0:
            failures.append(f"{entry['name']}: the deadline of {args.seconds} seconds passed before the group")
            continue
        group = output / f"{entry['name']}.json"
        if not group.is_file() or frb.sha256_file(group) != entry['sha256']:
            failures.append(f"{entry['name']}: {group} is absent or not the group of {ASSETS_FILE.name}; run fetch")
            continue
        results = output / 'results' / f"{entry['name']}.jsonl"
        code, _, err = in_session([sys.executable, '-I', str(ROOT / 'scripts/case_results.py'), '--group', str(group),
                                   '--output', str(results), '--timeout', f'{left:.1f}', *args.program], left + 5)
        if code != 0:
            failures.append(f"{entry['name']}: case_results.py: {err.strip()}")
            continue
        for mode in ([], ['--verdict-only']):
            code, out, err = in_session([sys.executable, '-I', str(ROOT / 'scripts/check_case_results.py'), *mode,
                                         '--group', str(group), str(results),
                                         str(CASES_DIR / entry['name'] / 'expected.jsonl')],
                                        deadline - time.monotonic())
            print(out.strip())
            if code != 0:
                failures.append(f"{entry['name']}: {out.strip() or err.strip()}")
    for failure in failures:
        print('FAIL', failure)
    if failures:
        return 1
    print(f"PASS: {len(release['groups'])} groups, {sum(e['cases'] for e in release['groups'])} cases, "
          f'in {time.monotonic() - began:.0f} seconds')
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest='command', required=True)
    p = sub.add_parser('groups')
    p.add_argument('--signer', required=True)
    p.add_argument('--ranges', nargs='*', default=list(RANGES))
    p.add_argument('--corpus', default=str(ROOT / 'build/conformance'))
    p.add_argument('--derived', default=str(ROOT / 'build/derived'))
    p.add_argument('--work', default=str(DEFAULT_WORK))
    p.add_argument('--timeout', type=float, default=300)
    p.add_argument('harness')
    p = compare_parser = sub.add_parser('compare')
    p.add_argument('--work', default=str(DEFAULT_WORK))
    p.add_argument('--timeout', type=float, default=1800)
    p.add_argument('oracle')
    p.add_argument('harness')
    third_program.add_arguments(p)
    p = sub.add_parser('record')
    p.add_argument('--work', default=str(DEFAULT_WORK))
    p.add_argument('harness_build')
    p = sub.add_parser('pack')
    p.add_argument('--tag', required=True)
    p.add_argument('--work', default=str(DEFAULT_WORK))
    p.add_argument('--assets', default=str(DEFAULT_ASSETS))
    sub.add_parser('check')
    p = sub.add_parser('fetch')
    p.add_argument('--assets')
    p.add_argument('--output', default=str(DEFAULT_OUTPUT))
    p.add_argument('groups', nargs='*')
    p = sub.add_parser('run')
    p.add_argument('--output', default=str(DEFAULT_OUTPUT))
    p.add_argument('--seconds', type=float, default=300, help='one deadline for every group (section 9.3)')
    p.add_argument('program', nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    commands = {'groups': groups, 'compare': compare, 'record': record, 'pack': pack, 'check': check,
                'fetch': fetch, 'run': run}
    third = None
    if args.command == 'compare':
        third = third_program.from_arguments(compare_parser, args, 'negative_corpus.compare', {'work': args.work})
    try:
        with children.guard():
            if third:
                return third_program.guarded(third, lambda: compare(args, third))
            return commands[args.command](args)
    except (CorpusError, ccr.Malformed, case_results.ResultsError) as error:
        print(f'ERROR: {error}', file=sys.stderr)
        return 1
    except children.Stopped as error:
        print(f'ERROR: stopped by {error}; the active program was killed', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
