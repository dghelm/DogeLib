#!/usr/bin/env python3
"""The derived states of design record 0013, section 5.5: Core's carried set below a height of a corpus range.

Usage:
  python3 -I scripts/derive_states.py [--corpus DIR] [--output DIR] <core-oracle> <range>...

A derived state is the state of a request at a height `h` inside one of the nine ranges of the
conformance corpus. The tool makes it in four steps:

1. It reads the range request and the blocks of `scripts/conformance.py fetch`. Each file must have
   the size and the SHA-256 of `tests/conformance/release.json`.
2. The Core harness runs the range request on the blocks from the first height of the range to
   `h - 1`, with `snapshot_heights`. After the block at `h - 1` it writes its carried set as the
   snapshot `coins-<h-1>.bin` (docs/core-harness.md). No program under test runs.
3. Every block of that run must be accepted with its line of the committed expected results,
   `tests/conformance/ranges/<range>/expected.jsonl`. Each snapshot must have the digest, the number
   of coins and the total value that the harness reports, computed again from the file.
4. For each height it writes `state.json`: the snapshot, the chain of the range request with the
   headers of the replayed blocks above it, the BIP34 ancestor of the height, the real block of `h`
   and its line of the expected results.

The coins of a case at `h` are the entries of the snapshot whose transaction ID a block of the case
names (`scripts/restrict_coins.py`). So they are Core's own entries. `validateBlock_restrict` states
for the Lean definition that the restricted coins give the same error or the same coin changes
(docs/soundness/blocks.md), and property R4 of section 6.2 tests it on both programs.

The heights are fixed in `HEIGHTS`, one or two in each range (exit condition 1 of stage 2). The
tool uses only the nine ranges of the corpus. Every child gets at most the time left before the
deadline of `DOGELIB_REJECTION_DEADLINE`, and none starts after it.
"""

import argparse
import hashlib
import json
import os
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))

import campaign  # noqa: E402
import children  # noqa: E402
import conformance  # noqa: E402
import fetch_blocks as fb  # noqa: E402
from oracle_block_validate import BIP34_HEIGHT, sha256d, snapshot_summary  # noqa: E402

FORMAT = 'dogelib-derived-state/1'
EXPECTED_FIELDS = ('hash_display', 'valid', 'reject_reason', 'changes_digest_hex', 'spent', 'created')

# The heights of the derived states, by range, with the reason of each (design record 0013, stage 2).
HEIGHTS = {
    'short': (10000,),          # a multiple of 1,000: the accepted control of exit condition 4
    'A': (145002,),             # a legacy block, moved up past 371,337: late-legacy-block
    'B': (371337,),             # the first AuxPoW block, moved down below 371,337: early-auxpow-block
    'C': (599001,),             # an AuxPoW block below 600,000: bad-cb-amount and bad-version when moved up
    'D': (1034384,),            # DERSIG and BIP34 from 1,034,383: bad-cb-height when moved up
    'E1': (1198521,),           # the chain stays unchanged (section 5.5)
    'E2': (1702521,),
    'F': (3464751,),            # CHECKLOCKTIMEVERIFY from 3,464,751
    'H': (5049002,),
}
assert list(HEIGHTS) == list(conformance.RANGES)


class DeriveError(ValueError):
    """A missing or changed input, or a harness run that does not give Core's recorded results."""


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        while chunk := stream.read(1 << 24):
            digest.update(chunk)
    return digest.hexdigest()


def remaining(deadline: float | None, timeout: float) -> float:
    if deadline is None:
        return timeout
    left = deadline - time.monotonic()
    if left <= 0:
        raise DeriveError('the deadline passed before the harness started')
    return min(timeout, left)


def expected_lines(name: str) -> dict[int, dict]:
    path = ROOT / 'tests/conformance/ranges' / name / 'expected.jsonl'
    lines = [json.loads(line) for line in path.read_text().splitlines()]
    return {line['height']: line for line in lines[1:-1]}


def derive(name: str, corpus: Path, harness: str, output: Path, deadline: float | None = None,
           timeout: float = 3600, log=print) -> list[dict]:
    """The derived states of the range `name`, as written to `<output>/<name>/<h>/state.json`."""
    release = conformance.load_release()
    entry = next(e for e in release['ranges'] if e['name'] == name)
    first = entry['first']
    request_file = corpus / name / 'request.json'
    blocks_file = corpus / name / 'fixture' / 'blocks.bin'
    for path, record in ((request_file, entry['files']['request.json']), (blocks_file, entry['files']['blocks.bin'])):
        if not path.is_file() or path.stat().st_size != record['bytes'] or file_sha256(path) != record['sha256']:
            raise DeriveError(f'{path}: absent, or not the file of release.json; run scripts/conformance.py fetch {name}')
    heights = HEIGHTS[name]
    last = max(heights)
    blocks = {}
    for height, raw in fb.read_blocks(blocks_file):
        if height > last:
            break
        blocks[height] = raw
    if sorted(blocks) != list(range(first, last + 1)):
        raise DeriveError(f'{blocks_file}: the heights {first} to {last} are not all present')
    request = json.loads(request_file.read_text())
    expected = expected_lines(name)
    directory = output / name
    directory.mkdir(parents=True, exist_ok=True)
    replay = directory / 'replay.bin'
    with open(replay, 'wb') as stream:
        for height in range(first, last):
            raw = blocks[height]
            stream.write(height.to_bytes(4, 'little') + len(raw).to_bytes(4, 'little') + raw)
    snapshots = [h - 1 for h in heights]
    if min(snapshots) < first:
        raise DeriveError(f'range {name}: a height needs at least one replayed block')
    run = {**request, 'id': f'derive-{name}', 'blocks_file': str(replay), 'snapshot_heights': snapshots,
           'snapshot_dir': str(directory)}
    started = time.monotonic()
    result = campaign.execute(harness, [run], remaining(deadline, timeout))
    if 'error' in result:
        raise DeriveError(f"range {name}: the harness failed: {result['error']['message']}")
    ok = result['responses'][0].get('ok')
    if not isinstance(ok, dict):
        raise DeriveError(f"range {name}: the harness returned {json.dumps(result['responses'][0])[:300]}")
    records = ok['blocks']
    if len(records) != last - first or ok.get('out_of_domain_at') is not None:
        raise DeriveError(f'range {name}: the harness gave {len(records)} records for {last - first} blocks')
    for height, record in zip(range(first, last), records):
        want = expected[height]
        if record.get('height') != height or any(record.get(f) != want[f] for f in EXPECTED_FIELDS):
            raise DeriveError(f'range {name}: the record of height {height} differs from expected.jsonl')
    if [s['height'] for s in ok.get('snapshots', [])] != snapshots:
        raise DeriveError(f'range {name}: the harness did not write every snapshot')
    log(f'range {name}: Core replayed heights {first} to {last - 1} in {time.monotonic() - started:.1f} seconds')
    states = []
    has_version = 'version' in request['chain'][0]
    for height, snap in zip(heights, ok['snapshots']):
        path = directory / snap['file']
        data = path.read_bytes()
        digest, coins, value = snapshot_summary(data)
        if (len(data), hashlib.sha256(data).hexdigest(), digest, coins, value) != (
                snap['bytes'], snap['sha256'], snap['set_digest_hex'], snap['set_coins'], snap['set_value']):
            raise DeriveError(f'range {name}: the snapshot at {height - 1} differs from its report')
        added = []
        for h in range(height - 1, first - 1, -1):
            header = blocks[h][:80]
            item = {'height': h, 'time': int.from_bytes(header[68:72], 'little'),
                    'bits': int.from_bytes(header[72:76], 'little')}
            if has_version:
                item['version'] = int.from_bytes(header[:4], 'little')
            added.append(item)
        # The ancestor at BIP34Height that ConnectBlock reads (line 1877): the supplied one below the range,
        # or the block of that height inside it.
        ancestor = request['bip34_ancestor_hex']
        if height - 1 >= BIP34_HEIGHT and ancestor is None:
            ancestor = sha256d(blocks[BIP34_HEIGHT][:80]).hex()
        state = {'format': FORMAT, 'range': name, 'height': height,
                 'request_sha256': entry['files']['request.json']['sha256'],
                 'blocks_sha256': entry['files']['blocks.bin']['sha256'],
                 'snapshot': {'file': str(path), 'bytes': len(data), 'sha256': snap['sha256'],
                              'set_digest_hex': digest, 'coins': coins, 'set_value': value,
                              'block_hash_display': snap['hash_display']},
                 'mode': request['mode'], 'adjusted_time': request['adjusted_time'],
                 'chain': added + request['chain'], 'bip34_ancestor_hex': ancestor,
                 'block_hex': blocks[height].hex(), 'expected': expected[height]}
        (directory / str(height)).mkdir(exist_ok=True)
        (directory / str(height) / 'state.json').write_text(json.dumps(state) + '\n')
        states.append(state)
        log(f'range {name}: derived state at {height}: {coins} coins, digest {digest}')
    replay.unlink()
    return states


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--corpus', default=str(ROOT / 'build/conformance'))
    parser.add_argument('--output', default=str(ROOT / 'build/derived'))
    parser.add_argument('harness')
    parser.add_argument('ranges', nargs='+', choices=list(HEIGHTS))
    args = parser.parse_args(argv)
    value = os.environ.get('DOGELIB_REJECTION_DEADLINE')
    deadline = None if value is None else time.monotonic() + float(value) - time.time()
    try:
        with children.guard():
            for name in args.ranges:
                derive(name, Path(args.corpus), str(Path(args.harness).resolve()), Path(args.output), deadline)
    except (DeriveError, OSError, ValueError, KeyError, children.Stopped) as error:
        print(f'derive_states: {error}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
