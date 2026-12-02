"""Triage of a saved block failure: the checks B1 and B3 and the labels of design record 0013, section 6.5.

- B1 sends the stored harness requests of `block.validate` again with each other carrier and form of the
  coin set: the map with the coins in the request, the map with the coins in a snapshot file, and Core's
  `CCoinsViewDB` (docs/core-harness.md, "Block validation in the harness" and "The Core pass"). It also
  asks the harness for Core's version-bits state of the predecessor, and compares it with the state that
  Core's text gives for the chain of the request, where the text alone gives it.
- B3 replays the failure on a harness build of the current commit of the pin's branch. When that commit
  is the pin, the pin build is that build. The tool reads the commit from `git ls-remote` and checks the
  build's stamp against it; it never assumes the two are equal.
- `label` gives one of the six labels of section 6.5 from the stored evidence and, for every label but
  the `harness-fault` of B1, a derivation that a person wrote from Core's text.

What the tool cannot establish from Core's own results stays `not-comparable`, `error`, `not-checked` or
`undetermined`, never a pass. Every child gets only the time left of the deadline.

All Core citations refer to commit e0a1c157791544e818c901bd9341896965afbf9d.
"""

import datetime
import hashlib
import json
import pathlib
import re
import shutil
import tempfile
import time

import campaign
import campaign_states as cs
from campaign_blocks import DeadlineExpired, replay as replay_blocks
from campaign_production import build_identity
from oracle_block_validate import coin_record

# Section 6.5: the six labels of a finding.
LABELS = ('dogelib-model', 'dogelib-adapter', 'harness-fault', 'generator-fault', 'core-outside-model',
          'core-candidate')
# The carriers and forms of B1. `map-inline` and `map-file` are the map of MemoryCoinsView with `coins` and
# with `coins_file`; `db` is CCoinsViewDB in a fresh scratch directory, with the coins of the request.
CARRIERS = ('map-inline', 'map-file', 'db')
# B1 outcomes, and the exit status of `campaign.py replay --level B1`.
B1_EXIT = {'carrier-dependent': 0, 'carrier-independent': 1, 'not-comparable': 3, 'error': 3}
B3_EXIT = {'reproduced': 0, 'not-reproduced': 1, 'error': 3}
UPSTREAM_REMOTE = 'https://github.com/dogecoin/dogecoin.git'
UPSTREAM_BRANCH = 'refs/heads/1.14-maint'
# src/chainparams.cpp, lines 97 and 105 to 111: the mainnet window and the CSV and SegWit times.
WINDOW = 10080
CSV_START, CSV_TIMEOUT = 1462060800, 1493596800
SEGWIT_START = 1479168000
# A citation of the pinned source or of the harness: a path and a line.
CITATION = re.compile(r'^(src/[\w./-]+\.(?:cpp|h)|harness/core/[\w./-]+\.(?:cpp|inc|h)):\d+(?:-\d+)?$')
VERDICT_FIELDS = ('valid', 'reject_reason', 'dos', 'reject_code')


class Refused(ValueError):
    """A replay or a label that the evidence does not allow. Nothing is recorded."""


def remaining(deadline: float | None, limit: float) -> float:
    """The time of the next child: at most `limit`, and at most what is left before `deadline`."""
    if deadline is None:
        return limit
    left = deadline - time.monotonic()
    if left <= 0:
        raise DeadlineExpired('the deadline passed before a triage child started')
    return min(limit, left)


def harness_version(harness: str, deadline: float | None) -> dict:
    capture = {}
    try:
        return json.loads(campaign.run_captured(harness, ['--version'], '', remaining(deadline, 10), capture))
    except (campaign.RunError, json.JSONDecodeError) as error:
        raise Refused(f'{harness} --version failed: {error}') from error


# ---------------------------------------------------------------------------
# B1


def median_time(chain: list[dict], height: int) -> int | None:
    """The median time past of the entry at `height`: the median of it and its ten predecessors
    (src/chain.h, GetMedianTimePast), or None when the chain does not hold all eleven, or the genesis
    block below them."""
    by_height = {e['height']: e['time'] for e in chain}
    times = [by_height.get(h) for h in range(height, max(-1, height - 11), -1)]
    if any(t is None for t in times):
        return None
    return sorted(times)[len(times) // 2]


def expected_states(chain: list[dict]) -> dict:
    """The version-bits states of the block after the predecessor that Core's text gives without history.

    versionbits.cpp, lines 44 to 108: the walk starts at the last entry of the previous period. If the
    median time of that entry is below a deployment's start, the state is DEFINED at once. SegWit has the
    timeout 0, so every later state is FAILED (a DEFINED state at or after the timeout becomes FAILED, and
    FAILED stays). The CSV state at or after its start depends on the counts of the walk, which the harness
    seeds (docs/core-harness.md): B1 records it as `not-checked`."""
    if not chain:
        return {'csv': 'not-checked', 'segwit': 'not-checked'}
    tip = chain[0]['height']
    boundary = tip - ((tip + 1) % WINDOW)
    if boundary < 0:
        return {'csv': 'defined', 'segwit': 'defined'}
    mtp = median_time(chain, boundary)
    if mtp is None:
        return {'csv': 'not-checked', 'segwit': 'not-checked'}
    return {'csv': 'defined' if mtp < CSV_START else 'not-checked',
            'segwit': 'defined' if mtp < SEGWIT_START else 'failed'}


def coins_file_of(coins: list[dict]) -> bytes:
    """A snapshot of `dogelib-coins/1` with the coins of a request (docs/oracle.md, "Coin-set snapshots")."""
    records = []
    for entry in coins:
        txid = bytes.fromhex(entry['txid_hex'])
        for out in entry['outputs']:
            records.append(((txid, out['n']), coin_record(2, txid + out['n'].to_bytes(4, 'little'), entry['height'],
                                                          entry['coinbase'], int(out['value']),
                                                          bytes.fromhex(out['script_hex']))))
    # The IDs in the order of their 32 bytes, and the outputs of one ID in index order.
    return b''.join(r for _, r in sorted(records))


def blocks_file_of(blocks_hex: list[str], heights: list[int]) -> bytes:
    """A blocks file of `scripts/fetch_blocks.py`: each block with its height and its length."""
    return b''.join(h.to_bytes(4, 'little') + (len(raw) // 2).to_bytes(4, 'little') + bytes.fromhex(raw)
                    for raw, h in zip(blocks_hex, heights))


def variants(request: dict, reference: dict, workdir: pathlib.Path) -> dict[str, dict]:
    """The requests of each carrier and form. `reference` is the harness's response to the stored request,
    whose record heights the blocks file of `map-file` takes (a rejected block leaves the height)."""
    out = {}
    stored = 'map-file' if 'coins_file' in request else 'map-inline'
    out[stored] = request
    if 'coins' in request:
        records = (reference.get('ok') or {}).get('blocks') or []
        if 'blocks_hex' in request and len(records) == len(request['blocks_hex']):
            digest = hashlib.sha256(json.dumps(request, sort_keys=True).encode()).hexdigest()[:16]
            coins = workdir / f'coins-{digest}.bin'
            blocks = workdir / f'blocks-{digest}.bin'
            coins.write_bytes(coins_file_of(request['coins']))
            blocks.write_bytes(blocks_file_of(request['blocks_hex'], [r['height'] for r in records]))
            twin = {k: v for k, v in request.items() if k not in ('coins', 'blocks_hex')}
            out['map-file'] = dict(twin, coins_file=str(coins.resolve()), blocks_file=str(blocks.resolve()),
                                   id=request['id'] + '-map-file')
    db = workdir / f"db-{len(list(workdir.glob('db-*')))}"
    db.mkdir()
    out['db'] = dict(request, coins_db=str(db.resolve()), coins_db_cache_mb=1, id=request['id'] + '-db')
    return out


def b1(record: dict, oracle: str, harness: str, deadline: float | None = None) -> dict:
    """Check B1 on a saved failure. Return the evidence; the caller stores it."""
    pairs = [(i, r) for i, r in enumerate(record['harness_requests']) if r.get('op') == 'block.validate']
    evidence = dict(level='B1', harness=str(pathlib.Path(harness).resolve()),
                    harness_version=harness_version(harness, deadline), requests=[])
    if not pairs:
        evidence['outcome'] = 'not-comparable'
        evidence['reason'] = 'no request of the failure carries a coin set'
        return evidence
    base = campaign.ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    workdir = pathlib.Path(tempfile.mkdtemp(prefix='b1-', dir=base))
    timeout = record['timeout']
    try:
        stored = campaign.execute(harness, [r for _, r in pairs], remaining(deadline, timeout))
        if 'error' in stored:
            evidence['outcome'], evidence['reason'] = 'error', f"the stored requests: {stored['error']}"
            return evidence
        core = record['responses'].get('core', {}).get('responses') or []
        saved = [core[i] if i < len(core) else None for i, _ in pairs]
        if any(s is None or cs.project(s) != cs.project(r) for s, r in zip(saved, stored['responses'])):
            evidence['outcome'] = 'not-comparable'
            evidence['reason'] = 'the harness does not give the stored response, so it is not the build of the failure'
            return evidence
        runs, failed = {}, []
        sets = [variants(r, response, workdir) for (_, r), response in zip(pairs, stored['responses'])]
        # Each request needs all three carriers. Agreement of the carriers that ran is no evidence of
        # independence, so a missing form makes the outcome not-comparable.
        missing = [f'request {index}: {carrier}' for (index, _), v in zip(pairs, sets)
                   for carrier in CARRIERS if carrier not in v]
        if missing:
            evidence['outcome'] = 'not-comparable'
            evidence['reason'] = f"B1 cannot build every carrier: {', '.join(missing)}"
            return evidence
        for carrier in CARRIERS:
            run = campaign.execute(harness, [v[carrier] for v in sets], remaining(deadline, timeout))
            if 'error' in run:
                failed.append(f"{carrier}: {run['error']}")
            runs[carrier] = iter(run.get('responses') or [])
        vb_heights = [r['chain'][0]['height'] for _, r in pairs if r.get('chain')]
        vb = [dict(r, version_bits_heights=[r['chain'][0]['height']], id=r['id'] + '-vb')
              for _, r in pairs if r.get('chain')]
        vb_run = campaign.execute(harness, vb, remaining(deadline, timeout)) if vb else {'responses': []}
        if 'error' in vb_run:
            failed.append(f"version bits: {vb_run['error']}")
        if failed:
            evidence['outcome'], evidence['reason'] = 'error', '; '.join(failed)
            return evidence
        vb_responses = iter(vb_run['responses'])
        vb_states = [(x.get('ok') or {}).get('version_bits_states') if isinstance(x.get('ok'), dict) else None
                     for x in vb_run['responses']]
        if any(not isinstance(s, list) or len(s) != 1 or not isinstance(s[0], dict) for s in vb_states):
            # A missing report is no evidence of a state: the outcome is an error, not a dependence.
            evidence['outcome'], evidence['reason'] = 'error', 'the harness reported no version-bits state'
            return evidence
        if [s[0].get('height') for s in vb_states] != vb_heights:
            # A state of another height is no evidence of the state of the requested one.
            evidence['outcome'] = 'error'
            evidence['reason'] = 'the harness reported a version-bits state of another height than the requested one'
            return evidence
        dependent = False
        for (index, request), v, response in zip(pairs, sets, stored['responses']):
            item = dict(index=index, carriers={})
            for carrier in CARRIERS:
                result = next(runs[carrier])
                item['carriers'][carrier] = dict(response=result, projection=cs.project(result))
            projections = {json.dumps(x['projection'], sort_keys=True) for x in item['carriers'].values()}
            item['agree'] = len(projections) == 1
            dependent |= not item['agree']
            if request.get('chain'):
                state = next(vb_responses)['ok']['version_bits_states'][0]
                expected = expected_states(request['chain'])
                reported = {k: state.get(k) for k in ('csv', 'segwit')}
                item['version_bits'] = dict(expected=expected, reported=reported, checks={
                    k: ('not-checked' if expected[k] == 'not-checked' else
                        'agrees' if reported[k] == expected[k] else 'differs') for k in expected})
                dependent |= 'differs' in item['version_bits']['checks'].values()
            item['agrees_with_oracle'] = agrees_with_oracle(record, index, item)
            evidence['requests'].append(item)
        evidence['outcome'] = 'carrier-dependent' if dependent else 'carrier-independent'
        return evidence
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def agrees_with_oracle(record: dict, index: int, item: dict) -> dict:
    """For each carrier: whether its projected records (section 6.2) equal the oracle's stored ones. So the
    evidence shows which carrier alone makes the candidate."""
    lean = record['responses'].get('lean', {}).get('responses')
    if not lean or index >= len(lean):
        return {}
    ours = cs.project(lean[index])
    return {carrier: x['projection'] == ours for carrier, x in item['carriers'].items()}


# ---------------------------------------------------------------------------
# B3


def ls_remote(deadline: float | None = None, git: str = 'git') -> dict:
    """The current commit of the pin's branch upstream, from `git ls-remote`, with the time of the read.

    git runs in its own session through `campaign.run_captured`, like every child of the campaign. At the
    deadline, and on a signal to the command, its whole process group is killed, with the helper that
    git starts for the network."""
    capture = {}
    try:
        stdout = campaign.run_captured(git, ['ls-remote', UPSTREAM_REMOTE, UPSTREAM_BRANCH], '',
                                       remaining(deadline, 60), capture)
    except (OSError, campaign.RunError) as error:
        raise Refused(f'git ls-remote failed: {error}') from error
    lines = [line.split() for line in stdout.splitlines() if line.strip()]
    if len(lines) != 1 or len(lines[0]) != 2 or lines[0][1] != UPSTREAM_BRANCH or \
            not re.fullmatch(r'[0-9a-f]{40}', lines[0][0]):
        raise Refused(f'git ls-remote gave no single commit of {UPSTREAM_BRANCH}')
    return dict(remote=UPSTREAM_REMOTE, branch=UPSTREAM_BRANCH, commit=lines[0][0],
                read_at=datetime.datetime.now(datetime.UTC).strftime('%Y-%m-%dT%H:%M:%SZ'))


def upstream_build(harness: str, upstream: dict, deadline: float | None = None) -> dict:
    """Check that `harness` is a build of the upstream commit. A pin build counts only when the commit is
    the pin. A planted build never counts."""
    version = harness_version(harness, deadline)
    if 'planted' in version:
        raise Refused(f"{harness} has the planted fault {version['planted']}, so it is not Core")
    identity = build_identity(harness, pathlib.Path(harness).resolve().parent / 'core.stamp', None)
    kind = identity['stamp'].split()[0]
    if identity['revision'] != upstream['commit']:
        raise Refused(f"upstream {upstream['branch']} is at {upstream['commit']}, and {harness} is a build of "
                      f"{identity['revision']}: build that commit with scripts/build_core_harness.sh --revision")
    if version.get('core_revision', campaign.PIN) != identity['revision']:
        raise Refused(f'{harness} --version names another Core commit than its stamp')
    identity['version'] = version
    identity['pin_build_reused'] = kind == 'pin'
    return identity


def b3(record: dict, oracle: str, harness: str, upstream: dict, deadline: float | None = None) -> dict:
    """Replay a failure that reproduces at the pin on the build of the upstream commit."""
    pins = [r for r in (record.get('triage') or {}).get('replays', []) if r['level'] == 'pin']
    if not pins or pins[-1]['outcome'] != 'reproduced':
        raise Refused('B3 needs a failure that reproduces at the pin: run replay --level pin first')
    identity = upstream_build(harness, upstream, deadline)
    try:
        reproduced, results = replay_blocks(record, oracle, harness, deadline)
    except DeadlineExpired:
        raise
    errors = [r for r in results if r[0] in ('crash', 'timeout') and (r[0], r[1]) !=
              (record['class'], record['failing_side'])]
    outcome = 'reproduced' if reproduced else 'error' if errors else 'not-reproduced'
    return dict(level='B3', upstream=upstream, harness=identity, results=[list(r) for r in results],
                outcome=outcome)


def pin(record: dict, oracle: str, harness: str, deadline: float | None = None) -> dict:
    """Replay a failure on the unchanged pin build: the condition of B3."""
    version = harness_version(harness, deadline)
    if 'planted' in version:
        raise Refused(f"{harness} has the planted fault {version['planted']}, so it is not Core")
    identity = build_identity(harness, pathlib.Path(harness).resolve().parent / 'core.stamp', campaign.PIN)
    if identity['stamp'].split()[0] != 'pin':
        raise Refused(f'{harness} is a --revision build, not the pin build')
    reproduced, results = replay_blocks(record, oracle, harness, deadline)
    errors = [r for r in results if r[0] in ('crash', 'timeout')]
    outcome = 'reproduced' if reproduced else 'error' if errors else 'not-reproduced'
    return dict(level='pin', harness=identity, results=[list(r) for r in results], outcome=outcome)


# ---------------------------------------------------------------------------
# Labels


def verdict_of(response: dict, block: int) -> dict | None:
    """The verdict fields of one block record of a response, or None."""
    records = (response.get('ok') or {}).get('blocks') if isinstance(response, dict) else None
    if not isinstance(records, list) or not -len(records) <= block < len(records):
        return None
    return {k: records[block].get(k) for k in VERDICT_FIELDS}


def plan_verdict(plan: dict) -> dict:
    """The verdict fields that a plan expects of its candidate: acceptance for None, else its site's."""
    e = plan.get('expected')
    if e is None:
        return dict(valid=True, reject_reason=None, dos=None, reject_code=None)
    return dict(valid=False, reject_reason=e['reason'], dos=e['dos'], reject_code=e['code'])


def check_derivation(derivation: dict) -> dict:
    """A derivation: the label that a person chose, the expected verdict of one block from Core's text,
    and the cited lines. Refuse one without citations, with another label, or without its fields."""
    if not isinstance(derivation, dict) or derivation.get('label') not in LABELS:
        raise Refused(f'a derivation names one of the labels {", ".join(LABELS)}')
    citations = derivation.get('citations')
    if not isinstance(citations, list) or not citations or not all(
            isinstance(c, str) and CITATION.match(c) for c in citations):
        raise Refused('a derivation cites at least one line, as src/<file>:<line> or harness/core/<file>:<line>')
    if not isinstance(derivation.get('author'), str) or not derivation['author'].strip():
        raise Refused('a derivation names the person who derived it')
    expected = derivation.get('expected')
    if not isinstance(expected, dict) or set(expected) != set(VERDICT_FIELDS):
        raise Refused(f"a derivation gives the expected {', '.join(VERDICT_FIELDS)} of one block")
    if type(derivation.get('request', 0)) is not int or type(derivation.get('block', -1)) is not int:
        raise Refused('a derivation names its request and its block by position')
    return derivation


def label(record: dict, derivation: dict | None = None) -> dict:
    """The label of a saved failure from its stored triage evidence and an optional derivation.

    `harness-fault` follows from B1 alone. Every other label needs the derivation, and the stored
    responses and replays must agree with it as section 6.5 states. Otherwise `undetermined`."""
    replays = (record.get('triage') or {}).get('replays', [])
    b1s = [r for r in replays if r['level'] == 'B1']
    last_b1 = b1s[-1]['outcome'] if b1s else None
    if last_b1 == 'carrier-dependent':
        return dict(label='harness-fault', basis='B1: the result depends on the carrier or the form of the coins')
    if derivation is None:
        return dict(label='undetermined', basis='no derivation, and no check gave a label')
    d = check_derivation(derivation)
    index, block = d.get('request', 0), d.get('block', -1)
    responses = record['responses']
    try:
        ours = verdict_of(responses['lean']['responses'][index], block)
        core = verdict_of(responses['core']['responses'][index], block)
    except (KeyError, IndexError, TypeError):
        ours = core = None
    if ours is None or core is None:
        raise Refused('the derivation names a block that the stored responses do not both hold')
    expected = d['expected']
    # B1 must have run and found no dependence, unless no request of the failure carries a coin set.
    carried = any(r.get('op') == 'block.validate' for r in record.get('harness_requests') or [])
    carrier_ok = last_b1 == 'carrier-independent' or not carried
    chosen = d['label']
    if chosen == 'generator-fault':
        if not (ours == core == expected):
            raise Refused('generator-fault needs both programs to give the derived result')
        if plan_verdict(record['plan']['inputs'][index]) == expected:
            raise Refused('generator-fault needs a plan expectation that differs from the derived result')
    elif chosen in ('dogelib-model', 'dogelib-adapter'):
        if not carrier_ok or core != expected or ours == expected:
            raise Refused(f'{chosen} needs B1 without a carrier dependence, the harness on the derived result '
                          'and the oracle off it')
    elif chosen == 'core-candidate':
        if not carrier_ok or core == expected:
            raise Refused('core-candidate needs B1 without a carrier dependence and the harness off the '
                          'derived result')
    elif chosen == 'core-outside-model':
        if not isinstance(d.get('known_behaviour'), str) or not d['known_behaviour'].strip():
            raise Refused('core-outside-model needs the text of its entry of the known behaviours')
    elif chosen == 'harness-fault':
        if core == expected or ours != expected or not any(c.startswith('harness/core/') for c in d['citations']):
            raise Refused('harness-fault by derivation needs the harness off the derived result, the oracle on '
                          'it, and a cited line of the harness')
    return dict(label=chosen, basis=f"derivation by {d['author']}", derivation=d)


def store(path: pathlib.Path, record: dict, entry: dict | None = None, labelled: dict | None = None):
    """Append a replay to the triage of a saved failure, or set its label, and write it back."""
    triage = record.setdefault('triage', {'replays': [], 'label': None})
    if entry is not None:
        triage['replays'].append(entry)
    if labelled is not None:
        triage['label'] = labelled
    path.write_text(json.dumps(record, indent=2) + '\n')


def summary(entry: dict) -> dict:
    """The printed line of a replay: the level, the outcome and the labels, never requests."""
    out = dict(level=entry['level'], outcome=entry['outcome'])
    if entry['level'] == 'B1':
        out['requests'] = [dict(index=i['index'], agree=i['agree'], agrees_with_oracle=i['agrees_with_oracle'],
                                version_bits=(i.get('version_bits') or {}).get('checks')) for i in entry['requests']]
    if entry['level'] == 'B3':
        out.update(commit=entry['upstream']['commit'], read_at=entry['upstream']['read_at'],
                   pin_build_reused=entry['harness']['pin_build_reused'])
    if entry.get('reason'):
        out['reason'] = entry['reason']
    return out
