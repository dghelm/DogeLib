"""The reducer for block plans of design record 0013, section 7 (stage 2, exit condition 5).

`campaign.py reduce` calls it for a saved failure with `plan_kind` `block` or `header` (stage 3). A candidate plan replaces the
current one when the search's own run path, on that candidate alone, saves a failure with the same property,
class, failing side and reached reject sites. The steps, in order, repeated until no change applies:

1. Remove one mutation, then two adjacent mutations, then halves.
2. Remove each transaction that no mutation names and no later transaction spends. Then remove each
   input and each output of a made transaction.
3. Replace a real seed with a made block on the same header.
4. Restrict the coins to the IDs that the blocks of the case name.
5. Replace each number with the simplest value of its boundary class: 0, 1, or half of it.
6. Clear `check_merkle_root`, or clear `check_pow`: each is a candidate of its own.

For a header plan, step 2 removes headers (`campaign_headers.step_headers`), and steps 3, 4 and 6 are
block-only: a header request has no made block, no coins and neither flag.

`build` applies the fix-ups of the plan again for each candidate. A candidate whose block does not keep
its seed's AuxPoW payload and AuxPoW bit raises `PayloadChanged`, so the reducer refuses it, as it
refuses a plan that its seed cannot hold. The reducer never shortens the chain (section 5.5).

All candidates of one step run in one search run, with the twins of R3 and R4, so a candidate pays for
the version probes and the derived states once. Every child stops at the deadline of the run.
"""

import argparse
import copy
import json
import pathlib
import shlex
import shutil
import sys
import tempfile
import time

import campaign
import campaign_blocks as cb

class Ambiguous(ValueError):
    """A failure whose Core rejection names no single site: the reducer refuses it."""


STEPS = ('mutations', 'transactions', 'seed', 'coins', 'numbers', 'flags')
INDEX_KEYS = ('tx', 'input', 'header', 'index')


AMBIGUOUS = 'ambiguous'


def core_site(op: str, record: dict) -> str:
    """Core's reject site from Core's own result, or AMBIGUOUS when that result does not name one.

    The oracle's path is no evidence of Core's site. So `bad-blk-sigops` (lines 1969 and 2994) and
    `bad-txns-nonfinal` of `block.validate` (lines 1958 and 3141) are ambiguous, as is any reason that
    names no site. For `block.header_sequence`, `campaign_headers.core_site` names the site of
    `bad-prevblk` (lines 3231, 3234 and 3253) from Core's marks, score and code, or none."""
    if op == 'block.header_sequence':
        import campaign_headers
        site = campaign_headers.core_site(record)
        return site if site in cb.SITES else AMBIGUOUS
    reason = record.get('reject_reason')
    sites = {cb.site_of(op, reason, path) for path in (None, 'connect.sigOps', 'contextualBody.nonFinal')}
    site = sites.pop()
    return site if not sites and site is not None and not site.endswith('@?') else AMBIGUOUS


def reached(record: dict) -> tuple:
    """The reject sites that each program reached in the responses of a saved failure, with the constructor
    path of the oracle. Two sites can share a reason, score and code, such as `bad-blk-sigops` of lines
    1969 and 2994. The path separates them for the oracle, and Core's own reason must name Core's site
    (section 3.2)."""
    op = record['plan']['inputs'][0]['op']
    runs = record.get('responses') or {}
    lean = (runs.get('lean') or {}).get('responses') or []
    core = (runs.get('core') or {}).get('responses') or []
    sites = []
    for j in range(max(len(lean), len(core))):
        ours = cb.records(op, lean[j]) if j < len(lean) else []
        theirs = cb.records(op, core[j]) if j < len(core) else []
        for k in range(max(len(ours), len(theirs))):
            a = ours[k] if k < len(ours) else {}
            b = theirs[k] if k < len(theirs) else {}
            path = cb.path_of(a.get('diagnostic')) if a.get('valid') is False else None
            lean_site = cb.site_of(op, a.get('reject_reason'), path) if a.get('valid') is False else None
            core = core_site(op, b) if b.get('valid') is False else None
            if lean_site or core:
                sites.append((j, k, lean_site, path, core))
    return tuple(sites)


def condition(record: dict) -> tuple | None:
    """The failure condition that a candidate must keep, or None for a record of more than one plan.
    The search saves such a record only for a batch whose every case passed alone, so no single
    candidate holds that failure."""
    if len(record['plan']['inputs']) != 1:
        return None
    return record['property'], record['class'], record['failing_side'], reached(record)


def step_mutations(plan: dict):
    ms = plan['mutations']
    n = len(ms)
    for i in range(n):
        yield dict(plan, mutations=ms[:i] + ms[i + 1:]), f'remove mutation {i}'
    for i in range(n - 1):
        yield dict(plan, mutations=ms[:i] + ms[i + 2:]), f'remove mutations {i} and {i + 1}'
    if n >= 4:
        yield dict(plan, mutations=ms[:n // 2]), 'keep the first half'
        yield dict(plan, mutations=ms[n // 2:]), 'keep the second half'


def named_txs(plan: dict) -> set:
    names = set()
    for m in plan['mutations']:
        v = m.get('value')
        if isinstance(v, dict) and isinstance(v.get('tx'), int):
            names.add(v['tx'])
        if m['op'] == 'real_reorder':
            names.add(v)
    return names


def step_transactions(plan: dict, failed_at: int | None = None):
    if plan.get('op') == 'block.header_sequence':
        # Step 2 of a header plan removes headers (campaign_headers.step_headers).
        import campaign_headers
        yield from campaign_headers.step_headers(plan, failed_at)
        return
    seed = plan.get('seed') or {}
    if seed.get('kind') in ('real', 'derived'):
        d = cb.apply(dict(plan, mutations=[], drop_txs=[], trim=[], flags={}))
        txs = [cb.read_tx(t, 0)[0] for t in d.txs if isinstance(t, bytes)]
        named, dropped = named_txs(plan), set(plan.get('drop_txs', ()))
        free = [txs[k]['txid'].hex() for k in range(1, len(txs)) if k not in named and txs[k]['txid'].hex() not in dropped
                and not any(prev[:32] == txs[k]['txid'] for later in txs[k + 1:] for prev, _, _ in later['ins'])]
        # All of them at once, then halves, then each one, as step 1 does for the mutations. A drop names
        # the transaction by its ID, and applies after the mutations, whose indices stay those of the seed.
        groups = [free] if len(free) > 1 else []
        if len(free) >= 4:
            groups += [free[:len(free) // 2], free[len(free) // 2:]]
        groups += [[k] for k in reversed(free)]
        for group in groups:
            yield dict(plan, drop_txs=sorted(dropped | set(group))), f'remove {len(group)} real transactions'
    if plan.get('txs') == 'spends':
        yield dict(plan, txs='coinbase'), 'remove the made spends of the seed'
    try:
        d = cb.apply(plan)
    except cb.Skip:
        return
    for k, tx in enumerate(d.txs):
        if not isinstance(tx, dict) or k == 0:
            continue
        for side in ('ins', 'outs'):
            for i in range(len(tx[side])):
                if len(tx[side]) > 1:
                    yield (dict(plan, trim=list(plan.get('trim', ())) + [{'tx': k, 'side': side, 'index': i}]),
                           f'remove {side[:-1]}put {i} of transaction {k}')


def step_seed(plan: dict):
    seed = plan.get('seed') or {}
    if seed.get('kind') == 'real':
        yield dict(plan, seed=dict(seed, kind='made')), 'a made block on the same header'


def step_coins(plan: dict):
    if plan.get('op') == 'block.validate' and not plan.get('restrict') and (plan.get('seed') or {}).get('kind') != 'derived':
        yield dict(plan, restrict=True), 'restrict the coins to the named IDs'


def simpler(value: int):
    for v in (0, 1, value // 2):
        if abs(v) < abs(value):
            yield v


def step_numbers(plan: dict):
    for i, m in enumerate(plan['mutations']):
        v = m.get('value')
        if isinstance(v, int) and not isinstance(v, bool):
            for s in simpler(v):
                ms = copy.deepcopy(plan['mutations'])
                ms[i]['value'] = s
                yield dict(plan, mutations=ms), f'mutation {i}: {v} to {s}'
        elif isinstance(v, dict):
            for key, x in v.items():
                if isinstance(x, int) and not isinstance(x, bool) and key not in INDEX_KEYS:
                    for s in simpler(x):
                        ms = copy.deepcopy(plan['mutations'])
                        ms[i]['value'][key] = s
                        yield dict(plan, mutations=ms), f'mutation {i}: {key} {x} to {s}'


def step_flags(plan: dict):
    # Two independent candidates from the current plan: a failure that needs one check can still lose
    # the other.
    if plan.get('op') == 'block.header_sequence':
        return      # a header request has neither flag: the step is block-only
    flags = plan.get('flags', {})
    for name in ('check_merkle_root', 'check_pow'):
        if flags.get(name) is not False:
            yield dict(plan, flags=dict(flags, **{name: False})), f'clear {name}'


STEP_FUNCTIONS = dict(zip(STEPS, (step_mutations, step_transactions, step_seed, step_coins, step_numbers, step_flags)))


class Reducer:
    """Evaluate the candidates of a step in one run of the search, with a limit on the candidates."""

    def __init__(self, record: dict, oracle: str, harness: str, signer: str | None, workdir: pathlib.Path,
                 limit: int, deadline: float | None = None):
        self.record, self.oracle, self.harness, self.signer = record, oracle, harness, signer
        self.workdir, self.limit, self.deadline = workdir, limit, deadline
        self.target = condition(record)
        if self.target is None:
            raise ValueError('the block reducer needs a saved failure of one case')
        if any(entry[4] == AMBIGUOUS for entry in self.target[3]):
            # A candidate could move Core's rejection to another site with the same reason, unseen.
            raise Ambiguous("Core's reject reason does not name its site, so the reducer refuses this failure")
        self.candidates = 0
        self.runs = 0
        self.revisions = None
        # `judge` keeps a failure of the primary requests whose side they name, so the twins of R3 and R4
        # decide the condition only for those properties, and for the side of a digest difference.
        self.twins = record['property'] in ('R3', 'R4') or record['class'] == 'digest'

    def cases_of(self, plans: list[dict]) -> tuple[list[dict], list[int]]:
        """Build each plan once with placeholder signatures, sign the made spends, and build them again.
        A plan that its seed cannot hold, or whose block loses its seed's payload, is refused."""
        collect = cb.Collect()
        built, keep = [], []
        for i, p in enumerate(plans):
            collect.hit = False
            try:
                requests = cb.build(p, collect)
                cb.check_plan(p, requests)
            except (cb.Skip, cb.PayloadChanged, AssertionError, ValueError, LookupError, TypeError,
                    ZeroDivisionError, OverflowError):
                # The plan's own construction cannot build the candidate, so the reducer refuses it.
                continue
            built.append({'plan': p, 'requests': requests, 'signed': collect.hit})
            keep.append(i)
        if collect.requests:
            if not self.signer:
                raise ValueError('a plan with made spends needs the signer')
            signatures = cb.sign_all(self.signer, list(collect.requests.values()), self.deadline)
            for case in built:
                if case['signed']:
                    case['requests'] = cb.build(case['plan'], signatures)
        for index, case in enumerate(built):
            case.pop('signed')
            case['case_index'] = index
            for j, r in enumerate(case['requests']):
                r['id'] = f'rejection-{index}-{j}'
        return built, keep

    def evaluate(self, plans: list[dict]) -> list[tuple[dict, str] | None]:
        """For each plan, the saved failure and its path when it keeps the failure condition, else None."""
        out = [None] * len(plans)
        cases, keep = self.cases_of(plans)
        self.candidates += len(plans)
        if not cases:
            return out
        self.runs += 1
        seconds = 600.0 if self.deadline is None else self.deadline - time.monotonic()
        if seconds <= 0:
            raise cb.DeadlineExpired('the deadline passed before a candidate run')
        args = argparse.Namespace(campaign='rejection', seed=self.record['seed'], cases=len(cases), seconds=seconds,
                                  timeout=self.record['timeout'], batch_size=64, output=str(self.workdir / f'run-{self.runs}'),
                                  oracle=self.oracle, harness=self.harness, signer=self.signer, twins=self.twins, jobs=4)
        summary = cb.run(args, cases, revisions=self.revisions)
        self.revisions = summary['revisions']
        if summary['exhausted']:
            raise cb.DeadlineExpired('the deadline passed in a candidate run')
        for path in summary['saved']:
            saved = json.loads(pathlib.Path(path).read_text())
            if self.keeps(saved):
                i = keep[saved['case_index']]
                out[i] = out[i] or (saved, path)
        return out

    def keeps(self, saved: dict) -> bool:
        """A saved failure of one candidate with the target's property, class, side and reached sites."""
        return condition(saved) == self.target

    def run(self, plan: dict):
        """Apply the steps in order until a complete pass keeps no change, or the limit ends it. The label
        `minimal` follows only a pass in which every step offered no candidate that was not yet tried."""
        current = self.evaluate([plan])[0]
        if current is None:
            raise ValueError('the stored plan does not reproduce the failure condition')
        trace, held = [], {campaign.canonical(plan)}
        while True:
            changed = False
            for number, name in enumerate(STEPS, 1):
                progress = True
                while progress:
                    progress = False
                    header = name == 'transactions' and plan.get('op') == 'block.header_sequence'
                    step = STEP_FUNCTIONS[name](plan, failed_at(current[0])) if header else STEP_FUNCTIONS[name](plan)
                    candidates = [(c, change) for c, change in step if campaign.canonical(c) not in held]
                    if not candidates:
                        break
                    # Chunks of 1, 4, 16 and so on, in the order of the step, until a candidate keeps the
                    # condition: the first such candidate is the one that a sequential search takes. Without
                    # twins a candidate costs little next to a run, so the step runs in one chunk.
                    start, size = 0, 1 if self.twins else len(candidates)
                    while start < len(candidates) and not progress:
                        chunk = candidates[start:start + size]
                        if self.candidates + len(chunk) > self.limit:
                            return plan, current, trace, 'budget'
                        found = self.evaluate([c for c, _ in chunk])
                        held.update(campaign.canonical(c) for c, _ in chunk)
                        for (candidate, change), result in zip(chunk, found):
                            if result is not None:
                                plan, current, progress, changed = candidate, result, True, True
                                held.add(campaign.canonical(plan))
                                trace.append(dict(step=number, name=name, change=change, candidates=self.candidates,
                                                  mutations=len(plan['mutations'])))
                                break
                        start, size = start + size, size * 4
            if not changed:
                return plan, current, trace, 'minimal'


def failed_at(record: dict) -> int | None:
    """The position of Core's rejection in the saved failure of a header plan, or None."""
    if record['plan']['inputs'][0]['op'] != 'block.header_sequence':
        return None
    core = ((record.get('responses') or {}).get('core') or {}).get('responses') or []
    ok = core[0].get('ok') if core and isinstance(core[0].get('ok'), dict) else {}
    position = ok.get('failed_at')
    return position if type(position) is int else None


def keep_files(record: dict, directory: pathlib.Path, workdir: pathlib.Path) -> dict:
    """Copy the files of the twins that the work directory holds beside the reduced output, so it replays."""
    for twin in record.get('twins') or []:
        for key in ('blocks_file', 'coins_file'):
            source = pathlib.Path(twin['request'].get(key, ''))
            if key in twin['request'] and source.is_relative_to(workdir):
                directory.mkdir(parents=True, exist_ok=True)
                target = directory / source.name
                if not target.exists():
                    shutil.copyfile(source, target)
                twin['request'][key] = str(target.resolve())
    return record


def reduce_failure(path, oracle: str, harness: str, signer: str | None = None, limit: int = 2000,
                   deadline: float | None = None) -> tuple[pathlib.Path, dict]:
    """Reduce one saved failure of a block plan, and write the result beside its run, under reduced/."""
    path = pathlib.Path(path).resolve()
    record = json.loads(path.read_text())
    if record.get('format') != campaign.FORMAT or record.get('plan_kind') not in ('block', 'header'):
        raise ValueError('the block reducer needs a saved failure of a block plan or a header plan')
    inputs = record['plan']['inputs']
    if len(inputs) != 1:
        raise ValueError('the block reducer needs a saved failure of one case')
    plan = copy.deepcopy(inputs[0])
    base = campaign.ROOT / 'build/campaign'
    base.mkdir(parents=True, exist_ok=True)
    workdir = pathlib.Path(tempfile.mkdtemp(prefix='reduce-blocks-', dir=base))
    try:
        reducer = Reducer(record, oracle, harness, signer, workdir, limit, deadline)
        plan, (result, saved_path), trace, label = reducer.run(plan)
        output = path.parent.parent / 'reduced'
        output.mkdir(exist_ok=True)
        name = pathlib.Path(saved_path).name
        target = output / name
        result = keep_files(result, output / (name.removesuffix('.json') + '-files'), workdir)
        for key in ('campaign', 'seed', 'case_index', 'budget'):
            result[key] = record[key]
        result['reduced_from'] = path.name
        result['reduction'] = dict(label=label, candidates=reducer.candidates, runs=reducer.runs, limit=limit,
                                   steps=trace)
        result['replay'] = shlex.join([sys.executable, '-I', str(campaign.ROOT / 'scripts/campaign.py'), 'replay',
                                       str(target), oracle, harness])
        target.write_text(json.dumps(result, indent=2) + '\n')
        return target, result
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def reduce_command(args) -> int:
    """The `campaign.py reduce` command for a block plan: print the label and counts, never requests."""
    try:
        target, result = reduce_failure(args.failure, args.oracle, args.harness, args.signer, args.max_candidates)
    except Ambiguous as error:
        print(json.dumps(dict(failure=str(args.failure), label='refused', reason=str(error))))
        return 1
    print(json.dumps(dict(output=str(target), reduced_from=result['reduced_from'], label=result['reduction']['label'],
                          candidates=result['reduction']['candidates'], changes=len(result['reduction']['steps']),
                          property=result['property'], failing_side=result['failing_side'],
                          **{'class': result['class']})))
    return 0
