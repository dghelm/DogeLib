#!/usr/bin/env python3
"""Test the harness arguments of the Core pass and scripts/core_pass.py (design record 0011, stage 2).

Usage:
  python3 -I scripts/test_core_pass.py <dogelib-oracle> <core-oracle> <core-oracle-trap> <genesis-10000-fixture>

The fixture is the released blocks of heights 0 to 10,000 (scripts/fetch_release_blocks.py). The
test has seven parts:

1. The CSV window. Synthetic chains from the genesis block: one that signals CSV for a whole
   period inside the window, one that never signals, and one that crosses the CSV timeout. At
   each period boundary, `block.validate` with a chain that reaches back to the boundary below the
   CSV start, and with `version_bits_heights`, reports Core's state. It must equal
   `block.version_bits_state` of the oracle and of the harness on the whole chain, and the state
   that `block.validate` of the oracle reports by its walk in the window. A chain one entry
   shorter, and an entry above that boundary without a version, are request errors in both programs.
   A block after a boundary whose state is `ACTIVE` is the error `outside_model` in the oracle.
   Issue 288 adds four chains with hand-derived states: a lock-in and then the CSV timeout
   (`ACTIVE` past it), one signal below the threshold and then the timeout (`FAILED`), and a first
   boundary in the window and past the timeout, where Core's walk stops at its null boundary.
   A chain past the timeout that lacks a median below the boundary gives the assumed `FAILED` in
   both programs, also where Core's walk on the whole chain gives `ACTIVE`. A missing median at the
   boundary stays an error. A missing version is an error when the chain reaches the base, and the
   same entry without a version on the short history gets the assumed `FAILED`. The made chain of scripts/made_signalling_chain.py,
   from the genesis block with `check_pow` false, gives the same records and states in both
   programs to height 40,319, where CSV is `ACTIVE`. The next block is `outside_model` in the
   oracle, and Core accepts it.
2. The coin database. Each small request of scripts/oracle_block_validate.py gives the same
   response with `coins_db` as without it, apart from the digests of the whole set in the block
   records and the fields of the database.
3. The pass. scripts/core_pass.py replays heights 0 to 10,000 in segments of 2,500 blocks, with a
   cache of 1 MB, so that the harness writes the database after every block. Its digest at
   10,000 must equal the digest of the harness with the set in memory. A pass that starts again
   from its newest restart snapshot, at height 9,000, must reach the same digest, and the older one
   at 3,000 is deleted. A restart from a changed snapshot fails. A segment request whose first
   block does not name the database's best block is the error `coins_db_best_block`.
4. `hash_serialized`. At height 9,000 the harness's `hash_serialized` and `transactions` must
   equal the values that this script computes from the snapshot file by the definition of Core's
   GetUTXOStats.
5. The range script. scripts/run_range.py runs heights 9,001 to 9,200 from the pass's snapshot at
   9,000 in both programs, and they agree with each other and with the pass. A changed hash list
   and a committed snapshot manifest that differs from the pass's both fail. Then
   scripts/restrict_coins.py writes the restricted coins of that run, and the oracle gives the
   recorded block records on them. scripts/compare_range.py runs both programs on them, and they
   agree. A missing coin entry, changed expected records, and a file without the hash of its
   SHA256SUMS each fail.
6. The overflow trap. On the two requests of the arithmetic-domain cases that leave the int64_t
   range, the trap build stops with a signed-overflow report, one in validation.cpp and one in
   coins.cpp. On the other requests of those cases it gives the response of the ordinary build.
7. A set above 2^64. Twenty supplied coins, nineteen of MAX_MONEY and one of MAX_MONEY - 1, and
   one block, give a total value of 20 * MAX_MONEY - 1 koinu. That is above the int64_t range of
   CAmount and above the uint64_t range, and a binary64 double does not hold it exactly. The oracle
   and the harness must give the exact decimal value, with the coins in the request, in `coins_db`,
   in a `coins_file` snapshot and in the manifest of a written snapshot. The comparator of scripts/oracle_block_validate.py must
   accept both responses and agree with the expectation of its model.
"""

import contextlib
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import core_pass
import fetch_blocks
import oracle_block_validate as validate
import compare_range
import restrict_coins
import run_range
import made_signalling_chain
from replay_blocks import ReplayError
from oracle_block_check import compact_size

PERIOD = core_pass.PERIOD
SIGNAL = 0x20000001  # The top bits of BIP 9 and bit 0, the CSV bit.


def check(condition, detail):
    """Keep checks active when Python optimizes bytecode."""
    if not condition:
        raise RuntimeError(detail)


def run(program, requests, timeout=600):
    data = "".join(json.dumps({**r, "id": str(i)}) + "\n" for i, r in enumerate(requests))
    done = subprocess.run([program], input=data, capture_output=True, text=True, timeout=timeout)
    check(done.returncode == 0, f"{program} exited with {done.returncode}: {done.stderr[-400:]}")
    lines = [json.loads(line) for line in done.stdout.splitlines() if line.strip()]
    check(len(lines) == len(requests), f"{program} gave {len(lines)} responses for {len(requests)} requests")
    return lines


# 1. The CSV window


def synthetic(periods: int, t0: int, spacing: int, signalling: set[int]) -> list[dict]:
    """A chain from the genesis block. Every block of each period in `signalling` signals CSV."""
    return [{"height": h, "time": t0 + spacing * h, "bits": 0x1e0ffff0,
             "version": SIGNAL if h // PERIOD in signalling else 0x00620004} for h in range(periods * PERIOD)]


def periods_chain(periods: list[tuple[int, int]]) -> list[dict]:
    """A chain from the genesis block, one period of 10,080 blocks for each `(time, signals)`.

    The blocks of a period are 60 seconds apart from `time`, so the median time past at its boundary
    is `time + 60 * 10074`. The first `signals` blocks of the period signal CSV.
    """
    return [{"height": p * PERIOD + i, "time": t0 + 60 * i, "bits": 0x1e0ffff0,
             "version": SIGNAL if i < signals else 0x00620004}
            for p, (t0, signals) in enumerate(periods) for i in range(PERIOD)]


def boundary_mtp(chain: list[dict], tip: int) -> int:
    """The median time past at a boundary of a chain whose times rise within each period."""
    return chain[tip - 5]["time"]


def window_request(chain: list[dict], tip: int, floor: int, drop_version: int | None = None) -> dict:
    entries = []
    for h in range(tip, floor - 1, -1):
        entry = dict(chain[h])
        if h == drop_version:
            del entry["version"]
        entries.append(entry)
    req = validate.request([])
    req.update(chain=entries, version_bits_heights=[tip])
    return req


# Issue 288. Period 0 is below the CSV start, periods 1 and 2 are in the window, and periods 3 and 4
# are past the timeout. Each boundary's median time is its period's time plus 604,440 seconds.
BELOW = core_pass.CSV_START - 2_000_000
IN_WINDOW = core_pass.CSV_START + 1000
PAST = core_pass.CSV_TIMEOUT + 1000
LOCK_IN_TIMEOUT = [(BELOW, 0), (IN_WINDOW, 0), (IN_WINDOW + 700_000, PERIOD), (PAST, 0), (PAST + 700_000, 0)]


def test_window(oracle: str, harness: str, fixture: str | None = None) -> int:
    start = core_pass.CSV_START
    # Each case: its name, the chain, the lowest height of the chain of block.validate, and the CSV
    # states of GetStateFor at the boundaries, derived by hand (src/versionbits.cpp, lines 24 to 106).
    cases = [
        # Boundary 10,079 is below the CSV start. Period 2 signals, so CSV locks in and then activates.
        ("lock-in", synthetic(5, start - PERIOD * 60 - 30000, 60, {2}), 10069, None),
        ("no signal", synthetic(5, start - PERIOD * 60 - 30000, 60, set()), 10069, None),
        # Twenty-minute spacing crosses the CSV timeout in the fifth period.
        ("timeout", synthetic(6, start - PERIOD * 1200 - 30000, 1200, set()), 10069, None),
        # Issue 288: STARTED at boundary 1, LOCKED_IN at 2 (10,080 signals), then ACTIVE at 3, past the
        # timeout, and ACTIVE stays. The shortcut gave FAILED at 3 and 4.
        ("lock-in, then timeout", periods_chain(LOCK_IN_TIMEOUT), 10069,
         ["defined", "started", "locked_in", "active", "active"]),
        # 9,575 signals, one below the threshold: STARTED stays, and FAILED past the timeout.
        ("below the threshold, then timeout",
         periods_chain([(BELOW, 0), (IN_WINDOW, 0), (IN_WINDOW + 700_000, 9575), (PAST, 0), (PAST + 700_000, 0)]),
         10069, ["defined", "started", "started", "failed", "failed"]),
        # The first boundary is in the window. Core's walk stops at the null boundary below it, whose
        # state is DEFINED: STARTED. Then FAILED past the timeout. The chain reaches height 0.
        ("first boundary in the window", periods_chain([(IN_WINDOW, 0), (PAST, 0)]), 0, ["started", "failed"]),
        # The first boundary is past the timeout: FAILED from the null boundary.
        ("first boundary past the timeout", periods_chain([(PAST, 0), (PAST + 700_000, 0)]), 0, ["failed", "failed"]),
    ]
    seen = set()
    count = 0
    for name, chain, floor, expected in cases:
        tips = [h for h in range(PERIOD - 1, len(chain), PERIOD)]
        walks = []
        for tip in tips:
            full = {"op": "block.version_bits_state", "chain": [{"version": e["version"], "time": e["time"]} for e in chain[:tip + 1]]}
            walks.append(full)
        ours = run(oracle, walks)
        core = run(harness, walks)
        local = run(harness, [window_request(chain, tip, floor) for tip in tips])
        mine = run(oracle, [window_request(chain, tip, floor) for tip in tips])
        if expected is not None:
            states = [b.get("ok", {}).get("csv") for b in core]
            check(states == expected, f"{name}: Core's walk gives {states}, the derivation {expected}")
        for tip, a, b, c, d in zip(tips, ours, core, local, mine):
            check(a.get("ok") == b.get("ok"), f"{name} {tip}: the oracle's walk {a} and Core's walk {b} differ")
            check("ok" in c, f"{name} {tip}: block.validate returned {c}")
            states = c["ok"]["version_bits_states"]
            check(states == [{"height": tip, **b["ok"]}], f"{name} {tip}: block.validate reports {states}, the walk {b['ok']}")
            check("ok" in d and d["ok"]["version_bits_states"] == states,
                  f"{name} {tip}: block.validate of the oracle returned {json.dumps(d)[:300]}, and Core {states}")
            seen.add(b["ok"]["csv"])
            count += 1
        # The refusals, at the last boundary inside the window: a chain one entry short of the median of
        # the base, and an entry above the base without a version. With the null base, the chain must
        # reach height 0.
        inside = [tip for tip in tips if core_pass.CSV_START <= boundary_mtp(chain, tip) < core_pass.CSV_TIMEOUT]
        if inside:
            tip = inside[-1]
            for program in (harness, oracle):
                short, unversioned = run(program, [window_request(chain, tip, floor + 1),
                                                   window_request(chain, tip, floor, drop_version=floor + 11)])
                check(short.get("error", {}).get("kind") == "request", f"{name}: a short chain gave {short}")
                check(unversioned.get("error", {}).get("kind") == "request",
                      f"{name}: an entry without a version gave {unversioned}")
        # A block after a boundary with the state ACTIVE is outside the oracle's model.
        active = [tip for tip, b in zip(tips, core) if b["ok"]["csv"] == "active"]
        if active and fixture is not None:
            raw = next(r for h, r in validate_blocks(Path(fixture) / "blocks.bin") if h == 1)
            req = window_request(chain, active[0], floor)
            req.update(blocks_hex=[raw.hex()], version_bits_heights=[])
            (answer,) = run(oracle, [req])
            error = answer.get("error", {})
            check(error.get("reason") == "outside_model" and error.get("detail") == "csv_active",
                  f"{name}: a block after an active boundary gave {json.dumps(answer)[:300]}")
    check({"defined", "started", "locked_in", "active", "failed"} <= seen, f"the cases reach only the states {seen}")
    print(f"CSV window: {count} boundaries agree with both full walks, states {sorted(seen)}; refusals OK")
    return count


def test_short_history(oracle: str, harness: str) -> None:
    """Issue 288: which requests past the timeout take the assumed state, and which are errors.

    On the chain of "lock-in, then timeout", boundary 40,319 is past the timeout, and Core's walk
    gives ACTIVE there. A chain from 10,070 lacks the median of the base, boundary 10,079. The state
    is then unknown, and both programs assume FAILED: no boundary of the history is LOCKED_IN or
    ACTIVE. Here the assumption is false, and the answer is not Core's. A missing median at the
    boundary itself stays an error. A missing version is an error when the chain reaches the base,
    from 10,069. The short history reads no version, so the same entry without a version on the
    chain from 10,070 gets the assumed FAILED.
    """
    chain = periods_chain(LOCK_IN_TIMEOUT)
    tip = 4 * PERIOD - 1
    requests = [window_request(chain, tip, 10069), window_request(chain, tip, 10070),
                window_request(chain, tip, 10069, drop_version=20000), window_request(chain, tip, tip - 5),
                window_request(chain, tip, 10070, drop_version=20000)]
    for program in (oracle, harness):
        full, short, unversioned, no_median, short_unversioned = run(program, requests)
        check(full.get("ok", {}).get("version_bits_states") == [{"height": tip, "csv": "active", "segwit": "failed"}],
              f"{program}: the full history gave {json.dumps(full)[:300]}")
        check(short.get("ok", {}).get("version_bits_states") == [{"height": tip, "csv": "failed", "segwit": "failed"}],
              f"{program}: the short history gave {json.dumps(short)[:300]}")
        check(unversioned.get("error", {}).get("kind") == "request",
              f"{program}: an entry without a version gave {json.dumps(unversioned)[:300]}")
        check("error" in no_median, f"{program}: a chain without the median of the boundary gave {json.dumps(no_median)[:300]}")
        check(short_unversioned.get("ok", {}).get("version_bits_states") == [{"height": tip, "csv": "failed", "segwit": "failed"}],
              f"{program}: the short history with an entry without a version gave {json.dumps(short_unversioned)[:300]}")
    print("short history: the assumed FAILED only where the chain lacks a median below the boundary, also without a version; "
          "a missing version on the full history and a missing median at the boundary stay errors")


def test_made_chain(oracle: str, harness: str) -> None:
    """Issue 288: the made chain of scripts/made_signalling_chain.py, from the genesis block with check_pow false.

    The request of blocks 0 to 40,319 ends at the first report of ACTIVE. Both programs must accept
    every block, agree in every field of the comparison, and report the derived states. A second
    request holds the chain to 40,319 and the block at 40,320, which reads ACTIVE. The oracle gives
    its documented refusal `outside_model`, and Core accepts the block. That request is not a
    comparison.
    """
    chain = made_signalling_chain.blocks()
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(scratch) / "blocks.bin"
        made_signalling_chain.write(path, chain[:4 * PERIOD])
        req = {"op": "block.validate", "mode": "base", "check_pow": False, "check_merkle_root": True,
               "adjusted_time": validate.ADJUSTED_TIME, "chain": [], "bip34_ancestor_hex": None, "coins": [],
               "blocks_file": str(path), "version_bits_heights": sorted(made_signalling_chain.STATES)}
        (ours,) = run(oracle, [req])
        (core,) = run(harness, [req])
    for side, answer in (("oracle", ours), ("harness", core)):
        records = answer.get("ok", {}).get("blocks", [])
        check(len(records) == 4 * PERIOD and all(r["valid"] for r in records),
              f"{side}: the made chain gave {json.dumps(answer)[:300]}")
        states = {s["height"]: {"csv": s["csv"], "segwit": s["segwit"]} for s in answer["ok"]["version_bits_states"]}
        check(states == made_signalling_chain.STATES, f"{side}: the made chain reports {states}")
    fault = validate.compare({**req, "id": "0"}, ours, core)
    check(fault is None, f"the comparator refuses the made chain: {fault}")
    entries = [made_signalling_chain.entry(h, raw) for h, raw in reversed(list(enumerate(chain[:4 * PERIOD])))]
    after = validate.request([chain[4 * PERIOD]], chain=entries)
    (ours,) = run(oracle, [after])
    (core,) = run(harness, [after])
    error = ours.get("error", {})
    check(error.get("reason") == "outside_model" and error.get("detail") == "csv_active",
          f"the oracle gave {json.dumps(ours)[:300]} for the block that reads ACTIVE")
    check([r["valid"] for r in core.get("ok", {}).get("blocks", [])] == [True],
          f"the harness gave {json.dumps(core)[:300]} for the block that reads ACTIVE")
    print(f"made chain: {4 * PERIOD} blocks with check_pow false agree, CSV ACTIVE at {4 * PERIOD - 1}; "
          "the next block is outside the oracle's model")


# 2. The coin database


def db_projection(answer: dict) -> dict:
    answer = {k: v for k, v in answer.items() if k != "id"}
    if "ok" not in answer:
        return answer
    ok = {k: v for k, v in answer["ok"].items() if not k.startswith("coins_db_")}
    ok["blocks"] = [{k: v for k, v in r.items() if k not in ("set_digest_hex", "set_value")} for r in ok["blocks"]]
    return {**answer, "ok": ok}


def test_database(harness: str) -> int:
    requests = [{k: v for k, v in req.items() if k not in ("expect", "expected")}
                for _, group in validate.block_validate_sets() for req in group]
    plain = run(harness, requests)
    count = 0
    for i, (req, a) in enumerate(zip(requests, plain)):
        with tempfile.TemporaryDirectory() as db:
            (b,) = run(harness, [{**req, "coins_db": db, "coins_db_cache_mb": 1}])
        check(db_projection(a) == db_projection(b), f"request {i}: with coins_db {json.dumps(b)[:300]}, without {json.dumps(a)[:300]}")
        count += 1
    print(f"coin database: {count} small requests give the response of the set in memory")
    return count


# 3. The pass, and 4. hash_serialized


def var_int(n: int) -> bytes:
    """Core's VARINT (serialize.h, WriteVarInt)."""
    out = [n & 0x7F]
    while n > 0x7F:
        n = (n >> 7) - 1
        out.append((n & 0x7F) | 0x80)
    return bytes(reversed(out))


def utxo_stats(snapshot: bytes, best: bytes) -> tuple[str, int]:
    """Core's hash_serialized and transactions of the set of a snapshot, from GetUTXOStats."""
    offsets = validate.snapshot_offsets(snapshot)
    stream = bytearray(best)
    transactions, last = 0, None
    for start, end in zip(offsets, offsets[1:]):
        point, _, _, value, script = validate.record_fields(snapshot[start:end])
        txid, n = point[:32], int.from_bytes(point[32:], "little")
        if txid != last:
            if last is not None:
                stream += var_int(0)
            stream += txid
            transactions += 1
            last = txid
        stream += var_int(n + 1) + value.to_bytes(8, "little") + compact_size(len(script)) + script
    if last is not None:
        stream += var_int(0)
    return hashlib.sha256(hashlib.sha256(bytes(stream)).digest()).digest()[::-1].hex(), transactions


def range_fixture(blocks: Path, first: int, last: int, directory: Path) -> None:
    """A fixture of `scripts/fetch_blocks.py` with the heights from `first` to `last` of `blocks`."""
    verifier = fetch_blocks.Verifier(fetch_blocks.Pins.load())
    records = b""
    for height, raw in fetch_blocks.read_blocks(blocks):
        if first <= height <= last:
            verifier.add(height, raw)
            records += validate.file_record(height, raw)
    directory.mkdir(parents=True)
    (directory / fetch_blocks.BLOCKS_FILE).write_bytes(records)
    manifest = {"format": fetch_blocks.FORMAT, "selection": "range", "first": first, "last": last, **verifier.derived()}
    text = fetch_blocks.manifest_text(manifest).encode()
    (directory / fetch_blocks.MANIFEST_FILE).write_bytes(text)
    (directory / fetch_blocks.SUMS_FILE).write_text(
        f"{hashlib.sha256(records).hexdigest()}  {fetch_blocks.BLOCKS_FILE}\n{hashlib.sha256(text).hexdigest()}  {fetch_blocks.MANIFEST_FILE}\n")


def test_range(oracle: str, harness: str, blocks: Path, state_dir: Path, scratch: Path) -> None:
    core_pass.RANGES["T"] = (9000, 9200)
    fixture, hashes, manifests = scratch / "fixture", scratch / "hashes", scratch / "manifests"
    range_fixture(blocks, 9001, 9200, fixture)
    manifests.mkdir()
    quiet = lambda text: None
    summary = run_range.run_range("T", state_dir, fixture, scratch / "out", oracle, harness, write_hashes=True,
                                  cache_mb=1, log=quiet, hashes=hashes, manifests=manifests)
    pass_end = json.loads((state_dir / "state.json").read_text())["digests"]["9200"]
    check((summary["blocks"], summary["set_digest_hex"], summary["set_coins"]) == (200, pass_end["set_digest_hex"], pass_end["set_coins"]),
          f"range T: {summary}")
    check((hashes / "T" / "SHA256SUMS").exists() and len((hashes / "T" / "hashes.txt").read_text().splitlines()) == 200,
          "range T: no hash list")
    fetch_blocks.read_range_hashes(hashes / "T")
    # A changed hash list.
    listing = hashes / "T" / "hashes.txt"
    lines = listing.read_text().splitlines()
    lines[7] = lines[7][:-1] + ("0" if lines[7][-1] != "0" else "1")
    listing.write_text("\n".join(lines) + "\n")
    try:
        run_range.run_range("T", state_dir, fixture, scratch / "out", oracle, harness, log=quiet, hashes=hashes, manifests=manifests)
        check(False, "range T: a changed hash list did not fail")
    except ReplayError as error:
        check("differ from the committed list" in str(error), f"range T: a changed hash list gave {error}")
    # A committed manifest that differs from the pass's. `write_hashes` writes the list again first.
    written = json.loads((state_dir / "snapshots" / "coins-9000.json").read_text())
    (manifests / "coins-9000.json").write_text(json.dumps({**written, "coins": written["coins"] + 1}, indent=2) + "\n")
    try:
        run_range.run_range("T", state_dir, fixture, scratch / "out", oracle, harness, write_hashes=True, log=quiet,
                            hashes=hashes, manifests=manifests)
        check(False, "range T: a changed committed manifest did not fail")
    except ReplayError as error:
        check("differs from the committed" in str(error), f"range T: a changed manifest gave {error}")
    test_restricted(oracle, harness, fixture, scratch / "out", scratch / "restricted", summary)


def rewrite_sums(directory: Path) -> None:
    (directory / "SHA256SUMS").write_text("".join(
        f"{hashlib.sha256((directory / name).read_bytes()).hexdigest()}  {name}\n" for name in ("expected.json", "request.json")))


def test_restricted(oracle: str, harness: str, fixture: Path, run_dir: Path, out: Path, summary: dict) -> None:
    """scripts/restrict_coins.py and scripts/compare_range.py on range T, with four planted faults."""
    check(restrict_coins.main(["--run", str(run_dir), "--output", str(out), "--check", oracle]) == 0,
          "range T: restrict_coins.py failed")
    request = json.loads((out / "request.json").read_text())
    restricted = sum(len(entry["outputs"]) for entry in request["coins"])
    check(0 < restricted < summary["snapshot"]["coins"], f"range T: {restricted} restricted coins")
    result = compare_range.compare_range(out, fixture, oracle, harness, log=lambda text: None)
    check(result["set_digest_hex"] != summary["set_digest_hex"], "range T: the restricted set has the digest of the whole set")
    faults = []
    # An entry that a block spends is missing.
    missing = {**request, "coins": request["coins"][1:]}
    faults.append(("request.json", json.dumps(missing) + "\n", True))
    # The recorded records differ.
    expected = json.loads((out / "expected.json").read_text())
    changed = {**expected, "records_sha256": "00" * 32}
    faults.append(("expected.json", json.dumps(changed, indent=2) + "\n", True))
    # A file without the hash of SHA256SUMS.
    faults.append(("request.json", json.dumps({**request, "adjusted_time": request["adjusted_time"] + 1}) + "\n", False))
    for name, text, sums in faults:
        original = (out / name).read_text()
        (out / name).write_text(text)
        if sums:
            rewrite_sums(out)
        try:
            compare_range.compare_range(out, fixture, oracle, harness, log=lambda text: None)
            check(False, f"range T: a changed {name} did not fail")
        except compare_range.RangeError as error:
            print(f"restricted coins: a changed {name} fails: {str(error)[:160]}")
        (out / name).write_text(original)
        rewrite_sums(out)
    # A source request that changed after scripts/run_range.py wrote the summary.
    source = run_dir / "range-request.json"
    original = source.read_text()
    changed_source = json.loads(original)
    changed_source["adjusted_time"] += 1
    source.write_text(json.dumps(changed_source) + "\n")
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        status = restrict_coins.main(["--run", str(run_dir), "--output", str(out.parent / "restricted-changed")])
    source.write_text(original)
    check(status == 1 and "does not have the SHA-256 of the recorded run" in printed.getvalue()
          and not (out.parent / "restricted-changed").exists(),
          f"range T: a changed source request gave {status}: {printed.getvalue()[:300]}")
    print(f"restricted coins: a changed source request fails: {printed.getvalue().strip()[:160]}")
    print(f"restricted coins: range T with {restricted} of {summary['snapshot']['coins']} coins gives the records of the "
          f"snapshot run in both programs, and four planted faults fail")
    print("range: heights 9,001 to 9,200 from the snapshot at 9,000 agree with the pass; a changed list and manifest fail")


def test_pass(oracle: str, harness: str, trap: str, fixture: str) -> None:
    blocks = Path(fixture) / "blocks.bin"
    whole = validate.request([], check_pow=True, mode="allow_witness")
    del whole["blocks_hex"]
    whole.update(blocks_file=str(blocks), digest_heights=[9000, 10000])
    (memory,) = run(harness, [whole])
    expected = {d["height"]: d for d in memory["ok"]["set_digests"]}
    quiet = lambda text: None
    with tempfile.TemporaryDirectory() as directory:
        state_dir = Path(directory) / "pass"
        args = dict(harness=trap, state_dir=state_dir, last=10000, local_fixtures=[fixture], cache_mb=1,
                    max_blocks=2500, max_bytes=4_000_000_000, min_free=0, log=quiet,
                    extra_snapshots=(3000, 9000), extra_digests=(9000, 9200))
        state = core_pass.core_pass(stop_after=None, **args)
        for height in (9000, 10000):
            got = {k: state["digests"][str(height)][k] for k in ("set_digest_hex", "set_coins", "set_value", "hash_serialized", "transactions")}
            want = {k: expected[height][k] for k in got}
            check(got == want, f"pass at {height}: {got}, the set in memory gives {want}")
        # 4. hash_serialized from the snapshot file at 9000.
        snapshot = (state_dir / "snapshots" / "coins-9000.bin").read_bytes()
        best = bytes.fromhex(state["snapshots"]["9000"]["block_hash_hex"])
        computed = utxo_stats(snapshot, best)
        check(computed == (expected[9000]["hash_serialized"], expected[9000]["transactions"]),
              f"hash_serialized at 9000: the harness {expected[9000]['hash_serialized']}, the definition {computed}")
        # 5. The range script on the snapshot at 9,000.
        test_range(oracle, harness, blocks, state_dir, Path(directory) / "range")
        # The restart: a database without the state's best block starts again from the newest restart snapshot.
        data = json.loads((state_dir / "state.json").read_text())
        data["db_height"] = None
        (state_dir / "state.json").write_text(json.dumps(data))
        # Only the newest restart snapshot stays, so the run starts again from 9,000.
        check(not data["snapshots"]["3000"]["kept"] and not (state_dir / "snapshots" / "coins-3000.bin").exists(),
              "the older restart snapshot was not removed")
        restarted = []
        state = core_pass.core_pass(stop_after=None, **{**args, "log": restarted.append})
        check(any("restart from the snapshot at height 9000" in line for line in restarted), "the pass did not restart")
        check(state["digests"]["10000"]["set_digest_hex"] == expected[10000]["set_digest_hex"],
              "the restarted pass reaches another digest")
        # A second pass seeded from the snapshot at 9,000 must reach each digest of the first above it.
        seeded_args = {**args, "extra_snapshots": (), "extra_digests": ()}
        seeded = core_pass.core_pass(stop_after=None, **{**seeded_args, "state_dir": Path(directory) / "seeded",
                                                          "seed": (state_dir, 9000)})
        check(sorted(seeded["seed"]["checked_digests"]) == [9200, 10000],
              f"the seeded pass checked the digests at {seeded['seed']['checked_digests']}")
        check(seeded["digests"]["10000"]["set_digest_hex"] == expected[10000]["set_digest_hex"],
              "the seeded pass reaches another digest")
        # A seed whose recorded digest differs stops the seeded pass.
        planted = Path(directory) / "planted-seed"
        shutil.copytree(state_dir, planted)
        data = json.loads((planted / "state.json").read_text())
        data["digests"]["9200"]["set_digest_hex"] = "00" * 32
        (planted / "state.json").write_text(json.dumps(data))
        try:
            core_pass.core_pass(stop_after=None, **{**seeded_args, "state_dir": Path(directory) / "seeded-2",
                                                    "seed": (planted, 9000)})
            check(False, "a seed with a changed digest did not stop the seeded pass")
        except core_pass.PassError as error:
            check("differs from the seed pass's" in str(error), f"a changed seed digest gave {error}")
        shutil.rmtree(planted)
        # A restart from a changed snapshot fails before the harness runs.
        path = state_dir / "snapshots" / "coins-9000.bin"
        changed = bytearray(path.read_bytes())
        changed[45] ^= 1  # A byte of the first record's amount.
        path.write_bytes(changed)
        data = json.loads((state_dir / "state.json").read_text())
        data["db_height"] = None
        (state_dir / "state.json").write_text(json.dumps(data))
        try:
            core_pass.core_pass(stop_after=None, **args)
            check(False, "a restart from a changed snapshot did not fail")
        except core_pass.PassError as error:
            check("differs from its manifest" in str(error), f"a changed snapshot gave {error}")
        # A first block that does not name the database's best block.
        wrong = core_pass.segment_request(core_pass.Headers(state_dir / "headers.bin", 10001), 9000, blocks,
                                          state_dir / "coins-db", 1, core_pass.plan_of(state_dir, 10000), 9000, None)
        with tempfile.TemporaryDirectory() as scratch:
            one = Path(scratch) / "one.bin"
            raw = next(r for h, r in validate_blocks(blocks) if h == 9000)
            one.write_bytes(validate.file_record(9000, raw))
            wrong.update(blocks_file=str(one), snapshot_heights=[], digest_heights=[], version_bits_heights=[])
            (answer,) = run(trap, [wrong])
        check(answer.get("error", {}).get("reason") == "coins_db_best_block", f"a wrong best block gave {json.dumps(answer)[:300]}")
    print("pass: heights 0 to 10,000 in segments, the restart from a snapshot, hash_serialized and the best-block check OK")


def validate_blocks(path: Path):
    import fetch_blocks
    yield from fetch_blocks.read_blocks(path)


# 6. The overflow trap


def test_trap(harness: str, trap: str) -> None:
    requests = [{k: v for k, v in req.items() if k not in ("expect", "expected")} for req in validate.domain_cases()]
    plain = run(harness, requests)
    stopped = []
    for i, req in enumerate(requests):
        done = subprocess.run([trap], input=json.dumps({**req, "id": "0"}) + "\n", capture_output=True, text=True, timeout=300)
        if done.returncode != 0:
            check("runtime error: signed integer overflow" in done.stderr, f"request {i}: {done.stderr[-300:]}")
            stopped.append("validation.cpp" if "validation.cpp" in done.stderr else "coins.cpp" if "coins.cpp" in done.stderr else "?")
        else:
            check(json.loads(done.stdout) == {**plain[i], "id": "0"}, f"request {i}: the trap build differs")
    check(sorted(stopped) == ["coins.cpp", "validation.cpp"] or sorted(stopped) == ["coins.cpp", "validation.cpp", "validation.cpp"],
          f"the trap stopped on {stopped}")
    print(f"overflow trap: stops in {sorted(set(stopped))}, and agrees with the ordinary build on the other requests")


# 7. A set above 2^64

INT64_MAX = 2**63 - 1


def test_large_value(oracle: str, harness: str) -> None:
    coins = validate.Coins()
    for n in range(20):
        coins.add(validate.coin_id(0x7000 + n), 0, validate.MAX_MONEY - (n == 19))
    base = validate.Base(145000)
    raw = base.block([base.coinbase()])
    req = validate.expect(base.request([raw], coins), [None])
    want = 20 * validate.MAX_MONEY - 1
    check(want >= 2**64 and float(want) != want, f"the test value {want} is not above 2^64 or a double holds it")
    check(validate.EXPECTATIONS[validate.key(req)]["set_value"] == str(want), "the model gives another total")

    (ours,) = run(oracle, [req])
    (core,) = run(harness, [validate.harness_request(req, ours)])
    fault = validate.compare(req, ours, core)
    check(fault is None, f"the comparator refuses the responses: {fault}")
    for side, response in (("oracle", ours), ("harness", core)):
        value = response["ok"]["set_value"]
        check(isinstance(value, str) and int(value) == want, f"{side} gives the total {value!r}, not {want}")
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        (scratch / "db").mkdir()
        (db,) = run(harness, [{**req, "coins_db": str(scratch / "db"), "coins_db_cache_mb": 1}])
        check(db["ok"]["set_value"] == str(want), f"with coins_db the harness gives {db['ok']['set_value']!r}")

        blocks = scratch / "blocks.bin"
        blocks.write_bytes(validate.file_record(base.height, raw))
        snapshot = scratch / "coins.bin"
        snapshot.write_bytes(validate.snapshot_of(req["coins"]))
        from_file = validate.snapshot_request(req, blocks, snapshot)
        (ours_file,) = run(oracle, [from_file])
        (core_file,) = run(harness, [from_file])
        (memory,) = run(oracle, [validate.snapshot_request(req, blocks, snapshot, in_memory=True)])
        fault = validate.compare(from_file, ours_file, core_file)
        check(fault is None, f"the comparator refuses the responses from coins_file: {fault}")
        for side, response in (("oracle", ours_file), ("harness", core_file), ("oracle in memory", memory)):
            value = response["ok"]["set_value"]
            check(value == str(want), f"{side} gives the total {value!r} from coins_file")

        written = scratch / "written"
        written.mkdir()
        (snap,) = run(harness, [{**req, "snapshot_heights": [base.height], "snapshot_dir": str(written)}])
        (manifest,) = snap["ok"]["snapshots"]
        check(manifest["set_value"] == str(want), f"the written snapshot has the total {manifest['set_value']!r}")
    print(f"large value: the total {want} koinu, above 2^64 and above {INT64_MAX}, is exact in both programs")


def main(argv=None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 4:
        print(__doc__.splitlines()[2])
        return 2
    oracle, harness, trap, fixture = args
    test_window(oracle, harness, fixture)
    test_short_history(oracle, harness)
    test_made_chain(oracle, harness)
    test_database(harness)
    test_pass(oracle, harness, trap, fixture)
    test_trap(harness, trap)
    test_large_value(oracle, harness)
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
