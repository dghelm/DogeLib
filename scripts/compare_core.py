"""Compare dogelib-oracle with the Dogecoin Core harness on the same requests.

Usage: python3 -I scripts/compare_core.py [--timeout SECONDS] [--quick] <dogelib-oracle> <core-oracle>

The harness, harness/core/core_oracle.cpp, runs Dogecoin Core's own code and
answers a projection of dogelib-oracle/1 (docs/core-harness.md, "The Core harness").
This script builds a deterministic stream of well-formed requests, runs each
program on it, and requires the two responses to every
supported request to be equal as JSON values, except for the preimage projection: Core does not expose
the preimage of `sighash.legacy`, so the oracle's `preimage_hex` must hash to
Core's digest instead.
Script unsupported results have no compared verdict and are counted separately.

Each program runs once on the whole stream, with two exceptions for `block.validate`.
With --mainnet-blocks, the oracle answers the `block.validate` requests in a second process that
runs at the same time as the first (`run_oracle`).
The harness gets a `block.validate` request without the first block that the oracle reports as
out of the arithmetic domain, and without the blocks after it (`harness_request`).

Each failure line starts with `FAIL <CODE>`; scripts/test_compare_core.py
relies on the codes. The exit status is 0 only when every response agrees.

A full run also requires the stream to hold exactly the number of requests
that EXPECTED_OPERATION_COUNTS gives for each operation. A difference fails
with `FAIL REQUEST_COUNT`. Documents quote these counts, so a change to a
request set changes the table and those documents in the same pull request.

With `--third PATH --third-format LABEL --third-ops OPS --third-summary FILE`,
a third program answers the requests of the operations OPS, after the two
references and on the requests that the harness got. Each of its responses is
compared with both references (scripts/third_program.py, and
docs/core-harness.md, "The third program").

With `--rust-compactsize PATH`, only CompactSize reader requests from the
fixtures and CompactSize boundary set run through all three programs.
The Rust crate has no encoder.
The comparator reads the oracle version at runtime and passes it to the adapter.
This mode is a fixed form of the third program, which declares `compactsize.read` alone.

With `--mainnet-blocks DIR`, only the two ranges of real mainnet blocks run:
`block.check` with both flags on every block of each fixture under DIR.
scripts/fetch_release_blocks.py writes the fixtures, `build/mainnet-blocks`
by default. Each file must have the hash that
tests/block/mainnet-blocks/release.json gives, or the run fails with
`FAIL BLOCK_ASSETS`. The stream must hold one request for each block of
release.json. The ranges are a separate run because the comparator's
self-test runs the full stream twice.
After the comparison, both programs answer `block.subsidy` for each height of
the `block.validate` request from the genesis block, and each total value of
the coin set must be at most the sum of the subsidies up to its height
(`check_issuance`, the bound of `chain_issuance_bound`). A failure is
`FAIL ISSUANCE`.

The transaction field walker below only locates fields in transactions that
are known to parse. No expected value comes from this script.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import random
import signal
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
# Import only the helper beside this script, including under Python's isolated mode.
sys.path.insert(0, str(ROOT / "scripts"))
from oracle_hash_block import header_fields, header_records, header_fixtures, merkle_fixtures, hash_fixtures, sha1_fixtures
from oracle_merkle_branch import branch_sets, GENERATED_SET as MERKLE_BRANCH_GENERATED_SET
from oracle_partial_merkle_tree import pmt_sets

from oracle_script import script_sets, corpus_records, evaluation, validate_eval, adapter_limit_cases, legacy_sets, harness_refused, refused_set, tx_spend_sets, locktime_sets, refusal_precedence_set

from oracle_pubkey import fixed_digest_spends, pubkey_sets, signature_spends
from oracle_header_sequence import sequence_sets, EXPECTATIONS as SEQUENCE_EXPECTATIONS, key as sequence_key, exclude_marks, core_refusal, SEED as SEQUENCE_SEED
from oracle_contextual import contextual_sets, EXPECTATIONS as CONTEXT_EXPECTATIONS, key as context_key, SEED as CONTEXT_SEED
from oracle_contextual_body import (contextual_body_sets, compare as compare_body,
                                    reasons_reached as body_reasons_reached,
                                    reasons_missing as body_reasons_missing,
                                    mainnet_body_sets, mainnet_body_counts)
from oracle_header_pow import header_pow_sets, CODES as HEADER_CODES, EXPECTATIONS as HEADER_EXPECTATIONS, key as header_key
from oracle_subsidy import subsidy_sets, compare as compare_subsidy
from oracle_block_validate import (block_validate_sets, compare as compare_validate, harness_request,
                                   reasons_reached as validate_reasons_reached,
                                   reasons_missing as validate_reasons_missing,
                                   mainnet_validate_sets, mainnet_validate_counts,
                                   issuance_requests, issuance_bound,
                                   QUICK_SETS as VALIDATE_QUICK_SETS)
import children
import third_program
from oracle_block_check import block_check_sets, corpus_requests as check_corpus_requests, compare as compare_block_check, reasons_reached, reasons_missing, LABELS as CHECK_LABELS, QUICK_SET as CHECK_QUICK_SET, mainnet_range_sets, mainnet_range_counts, BlockAssets

ORACLE_FORMAT = "dogelib-oracle/1"
MAX_SIZE = 0x02000000
SEED = 20261104
MAX_REPORTS = 10

# The number of stream requests per operation in a full run, without --quick,
# --rust-compactsize or --mainnet-blocks. The adapter-limit cases and the two-call compositions
# run outside the stream and are not counted here.
# docs/comparison-evidence.md, "The comparison", quotes this table and its sum.
EXPECTED_OPERATION_COUNTS = {
    "auxpow.check": 404,
    "block.check": 2232,
    "block.check_pow": 806,
    "block.check_version": 207,
    "block.contextual_check": 2903,
    "block.contextual_check_body": 22,
    "block.header.read": 7878,
    "block.header_sequence": 257,
    "block.subsidy": 148,
    "block.validate": 42,
    "compactsize.encode": 26,
    "compactsize.read": 404,
    "hash.hash160": 292,
    "hash.ripemd160": 299,
    "hash.sha1": 519,
    "header.encode": 349,
    "header.hash": 347,
    "header.read": 25865,
    "merkle.branch": 730,
    "merkle.compute": 550,
    "merkle.partial_tree_build": 393,
    "merkle.partial_tree_extract": 2146,
    "merkle.root_from_branch": 1815,
    "pubkey.verify": 602,
    "script.eval": 8882,
    "script.read_op": 1233,
    "script.verify_legacy": 8137,
    "scrypt.hash": 272,
    "sighash.legacy": 4496,
    "tx.check": 1384,
    "tx.decode_base": 37694,
    "tx.decode_witness": 45958,
    "tx.read_base": 137991,
    "tx.read_witness": 42286,
    "work.calculate_next": 49255,
    "work.get_compact": 1552,
    "work.next": 1353,
    "work.set_compact": 5140,
}


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


class RunError(Exception):
    def __init__(self, code: str, message: str, capture: dict | None = None):
        super().__init__(message)
        self.code = code
        self.capture = capture or {}


def run_program(program: str, args: list[str], data: str, timeout: float) -> str:
    """Run `program` with `data` on standard input and return its standard output.

    The program and any children it starts are killed when the timeout passes. In the third-program
    mode the run is inside `children.guard`, and the program starts through children.py: a signal
    stops the run at a checkpoint, and the guard reaps the program and its process group."""
    if children.guarded():
        try:
            out = third_program.run_program(program, args, data, timeout)
        except third_program.ProcessFailure as error:
            raise RunError(error.code, str(error)) from None
        return out
    proc = subprocess.Popen([program, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = proc.communicate(data, timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        raise RunError("TIMEOUT", f"{program} did not finish within {timeout} seconds")
    if proc.returncode != 0:
        raise RunError("EXIT", f"{program} exited with status {proc.returncode}: {err.strip()[:500]}")
    return out


def run_stream(program: str, requests: list[dict], timeout: float, args: list[str] | None = None) -> list[dict]:
    """The responses of `program` to `requests`, one per request, ids checked in order."""
    data = "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n" for r in requests)
    lines = run_program(program, args or [], data, timeout).splitlines()
    if len(lines) != len(requests):
        raise RunError("COUNT", f"{program}: {len(lines)} responses to {len(requests)} requests")
    responses = []
    for req, line in zip(requests, lines):
        try:
            resp = json.loads(line)
        except json.JSONDecodeError:
            raise RunError("MALFORMED", f"{program}: response to {req['id']} is not JSON: {line[:200]}")
        if not isinstance(resp, dict):
            raise RunError("MALFORMED", f"{program}: response to {req['id']} is not an object: {line[:200]}")
        if resp.get("id") != req["id"]:
            raise RunError("ID", f"{program}: expected id {req['id']}, got {json.dumps(resp.get('id'))}")
        responses.append(resp)
    return responses


def run_oracle(program: str, requests: list[dict], timeout: float, split: bool) -> list[dict]:
    """The oracle's responses to `requests`.

    With `split`, the `block.validate` requests go to a second process that runs at the same time as
    the first. The replay of 10,001 real blocks takes the oracle several minutes on one core, which
    is longer than every other request of that run together."""
    replay = [i for i, r in enumerate(requests) if r["op"] == "block.validate"] if split else []
    if not replay:
        return run_stream(program, requests, timeout)
    chosen = set(replay)
    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        others = pool.submit(run_stream, program, [r for i, r in enumerate(requests) if i not in chosen], timeout)
        replayed = iter(run_stream(program, [requests[i] for i in replay], timeout))
        # In the third-program mode the main thread waits for the worker in slices, with checkpoints.
        rest = iter(children.results([others])[0] if children.guarded() else others.result())
    return [next(replayed) if i in chosen else next(rest) for i in range(len(requests))]


# ---------------------------------------------------------------------------
# Encoding helpers


def compact_size(n: int) -> bytes:
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b"\xfd" + n.to_bytes(2, "little")
    if n <= 0xffffffff:
        return b"\xfe" + n.to_bytes(4, "little")
    return b"\xff" + n.to_bytes(8, "little")


def compact_size_width(prefix: int, n: int) -> bytes:
    """`n` written in the form that `prefix` selects, canonical or not."""
    size = {0xfd: 2, 0xfe: 4, 0xff: 8}[prefix]
    return bytes([prefix]) + n.to_bytes(size, "little")


def read_compact_size(b: bytes, pos: int) -> tuple[int, int]:
    first = b[pos]
    if first < 0xfd:
        return first, pos + 1
    size = {0xfd: 2, 0xfe: 4, 0xff: 8}[first]
    return int.from_bytes(b[pos + 1:pos + 1 + size], "little"), pos + 1 + size


def walk_tx(b: bytes, witness: bool = False) -> dict:
    """Field offsets of a transaction known to parse in the selected format.

    Returns `counts`: (offset, end, value) of each CompactSize field, and
    `fixed`: (offset, size, name) of the version, each sequence, each output
    value and the lock time."""
    counts, fixed = [], [(0, 4, "version")]
    pos = 4
    start = pos
    n_in, pos = read_compact_size(b, pos)
    counts.append((start, pos, n_in))
    flags = 0
    if witness and n_in == 0:
        flags = b[pos]
        pos += 1
        if flags:
            start = pos
            n_in, pos = read_compact_size(b, pos)
            counts.append((start, pos, n_in))
    for _ in range(n_in):
        pos += 36
        start = pos
        length, pos = read_compact_size(b, pos)
        counts.append((start, pos, length))
        pos += length
        fixed.append((pos, 4, "sequence"))
        pos += 4
    start = pos
    if witness and n_in == 0 and flags == 0:
        n_out = 0
    else:
        n_out, pos = read_compact_size(b, pos)
        counts.append((start, pos, n_out))
    for _ in range(n_out):
        fixed.append((pos, 8, "value"))
        pos += 8
        start = pos
        length, pos = read_compact_size(b, pos)
        counts.append((start, pos, length))
        pos += length
    stacks = []
    if witness and flags & 1:
        for _ in range(n_in):
            stack_start = pos
            start = pos
            n_items, pos = read_compact_size(b, pos)
            counts.append((start, pos, n_items))
            for _ in range(n_items):
                start = pos
                length, pos = read_compact_size(b, pos)
                counts.append((start, pos, length))
                pos += length
            stacks.append((stack_start, pos))
    fixed.append((pos, 4, "lock_time"))
    pos += 4
    if pos != len(b):
        raise ValueError("not a complete transaction in the selected format")
    return {"counts": counts, "fixed": fixed, "inputs": n_in, "outputs": n_out, "stacks": stacks}


# ---------------------------------------------------------------------------
# Request sets


def load_fixtures() -> tuple[list[dict], list[str]]:
    """Fixture requests whose expected response is not a request error.

    Returns the requests and the ids of the records left out, with the reason."""
    req_lines = (ROOT / "tests/oracle/requests.jsonl").read_text().splitlines()
    exp_lines = (ROOT / "tests/oracle/expected.jsonl").read_text().splitlines()
    kept, excluded = [], []

    def no_duplicates(pairs):
        keys = [k for k, _ in pairs]
        if len(keys) != len(set(keys)):
            raise ValueError("repeated key")
        return dict(pairs)

    for req_line, exp_line in zip(req_lines, exp_lines):
        expected = json.loads(exp_line)
        label = json.dumps(expected.get("id"))
        if expected.get("error", {}).get("kind") in ("request", "work_view"):
            excluded.append(f"{label} ({expected['error']['kind']} error)")
            continue
        try:
            req = json.loads(req_line, object_pairs_hook=no_duplicates)
        except ValueError as e:
            excluded.append(f"{label} ({e})")
            continue
        if req.get("op") == "oracle.version":
            excluded.append(f"{label} (oracle.version: checked by the version rule)")
            continue
        kept.append(req)
    return kept, excluded


def campaign_fixtures() -> list[dict]:
    """The regression fixtures of design record 0009, section 10. lake test checks their expected responses."""
    return [json.loads(line) for line in (ROOT / "tests/script/campaign/requests.jsonl").read_text().splitlines()]


def sighash_records() -> list[list]:
    records = json.loads((ROOT / "tests/transaction/sighash/sighash.json").read_text())
    return [r for r in records if len(r) == 5]


def corpus_txs(witness: bool = False) -> list[bytes]:
    txs = []
    for name in ("tx_valid.json", "tx_invalid.json"):
        records = json.loads((ROOT / "tests/transaction/corpus" / name).read_text())
        # Base mode: the byte after the version is not the zero marker of the extended format.
        txs += [bytes.fromhex(r[1]) for r in records if len(r) == 3 and (witness or r[1][8:10] != "00")]
    return txs


def tx_requests(b: bytes, witness: bool = False) -> list[dict]:
    mode = "witness" if witness else "base"
    return [{"op": f"tx.read_{mode}", "bytes_hex": b.hex()}, {"op": f"tx.decode_{mode}", "bytes_hex": b.hex()}]


def set_corpus(txs: list[bytes], witness: bool = False) -> list[dict]:
    return [r for b in txs for r in tx_requests(b, witness)]


def set_prefixes(txs: list[bytes], witness: bool = False) -> list[dict]:
    return [r for b in txs for n in range(len(b)) for r in
            (tx_requests(b[:n], True) if witness else tx_requests(b[:n])[:1])]


def set_suffixes(txs: list[bytes], witness: bool = False) -> list[dict]:
    suffixes = [b"\x00", b"\xfd\x01\x02", bytes(range(40))]
    return [r for b in txs for s in suffixes for r in tx_requests(b + s, witness)]


def count_variants(value: int) -> list[bytes]:
    """Replacements for a CompactSize field that holds `value`."""
    out = []
    for prefix in (0xfd, 0xfe, 0xff):
        if value < 1 << (8 * {0xfd: 2, 0xfe: 4, 0xff: 8}[prefix]):
            out.append(compact_size_width(prefix, value))
    out += [compact_size(MAX_SIZE), compact_size(MAX_SIZE + 1), compact_size_width(0xff, MAX_SIZE + 1),
            compact_size_width(0xff, (1 << 64) - 1), b"\xfd", b"\xfe\x01\x00", b"\xff\x00\x00\x00\x00\x00\x00\x01"]
    return [v for v in out if v != compact_size(value)]


def set_fields(txs: list[bytes], witness: bool = False) -> list[dict]:
    reqs = []
    for b in txs:
        w = walk_tx(b, witness)
        for start, end, value in w["counts"]:
            for v in count_variants(value):
                mutated = b[:start] + v + b[end:]
                reqs += tx_requests(mutated, witness)
                # The replaced field followed by nothing: an error in the field, then the end of input.
                reqs += tx_requests(b[:start] + v, witness)
        for start, end in w["stacks"]:
            # Empty stack, one empty item, two empty items and one byte item.
            for stack in (b"\x00", b"\x01\x00", b"\x02\x00\x00", b"\x01\x01\xab"):
                reqs += tx_requests(b[:start] + stack + b[end:], witness)
        for start, size, name in w["fixed"]:
            if name == "value":
                values = [0, (1 << 63) - 1, 1 << 63, (1 << 64) - 1]
            else:
                values = [0, 0x7fffffff, 0x80000000, 0xffffffff]
            for value in values:
                mutated = b[:start] + value.to_bytes(size, "little") + b[start + size:]
                reqs.append(tx_requests(mutated, witness)[1])
    return reqs


def build_tx(version: bytes, inputs: list[bytes], outputs: list[bytes], lock_time: bytes) -> bytes:
    return (version + compact_size(len(inputs)) + b"".join(inputs) + compact_size(len(outputs))
            + b"".join(outputs) + lock_time)


def set_shapes(txs: list[bytes]) -> list[dict]:
    """Transactions with no inputs, no outputs or empty scripts."""
    reqs = []
    for b in txs:
        w = walk_tx(b)
        version, lock_time = b[:4], b[-4:]
        pos = w["counts"][0][1]
        inputs, empty_inputs = [], []
        for _ in range(w["inputs"]):
            prevout = b[pos:pos + 36]
            length, after = read_compact_size(b, pos + 36)
            script = b[after:after + length]
            sequence = b[after + length:after + length + 4]
            inputs.append(prevout + compact_size(len(script)) + script + sequence)
            empty_inputs.append(prevout + b"\x00" + sequence)
            pos = after + length + 4
        _, pos = read_compact_size(b, pos)
        outputs, empty_outputs = [], []
        for _ in range(w["outputs"]):
            value = b[pos:pos + 8]
            length, after = read_compact_size(b, pos + 8)
            outputs.append(value + compact_size(length) + b[after:after + length])
            empty_outputs.append(value + b"\x00")
            pos = after + length
        for shaped in (build_tx(version, [], outputs, lock_time), build_tx(version, inputs, [], lock_time),
                       build_tx(version, [], [], lock_time), build_tx(version, empty_inputs, empty_outputs, lock_time)):
            reqs += tx_requests(shaped)
            reqs += tx_requests(shaped[:-1])
    return reqs


def set_compactsize() -> list[dict]:
    values = {0, 1, 0xfc, 0xfd, 0xfe, 0xff, 0x100, 0xfffe, 0xffff, 0x10000, 0x10001, MAX_SIZE - 1, MAX_SIZE,
              MAX_SIZE + 1, 0xfffffffe, 0xffffffff, 0x100000000, 0x100000001, (1 << 63), (1 << 64) - 2, (1 << 64) - 1}
    reqs = [{"op": "compactsize.encode", "value": str(v)} for v in sorted(values)]
    forms = set()
    for v in values:
        forms.add(compact_size(v))
        for prefix in (0xfd, 0xfe, 0xff):
            if v < 1 << (8 * {0xfd: 2, 0xfe: 4, 0xff: 8}[prefix]):
                forms.add(compact_size_width(prefix, v))
    for form in sorted(forms):
        for n in range(len(form) + 1):
            reqs.append({"op": "compactsize.read", "bytes_hex": form[:n].hex()})
        reqs.append({"op": "compactsize.read", "bytes_hex": (form + b"\xab\xcd").hex()})
    return reqs


HASH_TYPES = [-2 ** 31, -1, 0, 1, 2, 3, 4, 0x81, 0x82, 0x83, 0x7fffffff, 2 ** 31, 2 ** 32 - 1]


def sighash_request(tx: str, code: str, n: int, h: int) -> dict:
    return {"op": "sighash.legacy", "tx_hex": tx, "script_code_hex": code, "input_index": n, "hash_type": h}


def set_sighash_corpus(records: list[list]) -> list[dict]:
    return [sighash_request(tx, code, n, h) for tx, code, n, h, _ in records]


def set_sighash_endpoints(records: list[list]) -> list[dict]:
    reqs = []
    for tx, code, _, _, _ in records[:25]:
        w = walk_tx(bytes.fromhex(tx))
        indices = {0, w["inputs"], w["inputs"] + 1, 2 ** 32 - 1}
        if w["inputs"] > 0:
            indices.add(w["inputs"] - 1)
        for n in sorted(indices):
            for h in HASH_TYPES:
                reqs.append(sighash_request(tx, code, n, h))
    # The argument tx_hex fails to read: truncated, non-canonical, trailing bytes.
    tx = bytes.fromhex(records[0][0])
    w = walk_tx(tx)
    start, end, value = w["counts"][0]
    for bad in (tx[:-1], tx[:start] + compact_size_width(0xfd, value) + tx[end:], tx + b"\x00\x00"):
        reqs.append(sighash_request(bad.hex(), "", 0, 1))
    return reqs


def random_script(rng: random.Random) -> bytes:
    parts = []
    for _ in range(rng.randrange(0, 12)):
        kind = rng.randrange(6)
        if kind == 0:
            parts.append(b"\xab")  # OP_CODESEPARATOR
        elif kind == 1:
            n = rng.randrange(1, 76)
            parts.append(bytes([n]) + rng.randbytes(rng.randrange(0, n + 1)))  # possibly truncated push
        elif kind == 2:
            parts.append(b"\x4c" + bytes([rng.randrange(256)]) + rng.randbytes(rng.randrange(0, 4)))
        elif kind == 3:
            parts.append(b"\x4d" + rng.randbytes(rng.randrange(0, 3)))
        elif kind == 4:
            parts.append(b"\x4e" + rng.randbytes(rng.randrange(0, 5)))
        else:
            parts.append(rng.randbytes(rng.randrange(1, 4)))
    return b"".join(parts)


def set_sighash_random(records: list[list], rng: random.Random, count: int) -> list[dict]:
    reqs = []
    for _ in range(count):
        tx = rng.choice(records)[0]
        inputs = walk_tx(bytes.fromhex(tx))["inputs"]
        # Mostly an input that exists, so that most cases hash a preimage.
        if inputs > 0 and rng.random() < 0.8:
            n = rng.randrange(inputs)
        else:
            n = rng.choice([inputs, inputs + 1, 2 ** 32 - 1])
        h = rng.choice([rng.choice(HASH_TYPES), rng.randrange(256), 0x80 | rng.randrange(1, 4),
                        rng.randrange(2 ** 32), -rng.randrange(1, 2 ** 31 + 1)])
        reqs.append(sighash_request(tx, random_script(rng).hex(), n, h))
    return reqs


def set_flips(txs: list[bytes], rng: random.Random, count: int, witness: bool = False) -> list[dict]:
    reqs = []
    for _ in range(count):
        b = bytearray(rng.choice(txs))
        for _ in range(rng.randrange(1, 4)):
            b[rng.randrange(len(b))] = rng.randrange(256)
        reqs += tx_requests(bytes(b), True) if witness else tx_requests(bytes(b))[:1]
    return reqs


def set_witness_cases() -> list[dict]:
    """Source-derived flag and stack cases from tests/KnownAnswers/Transaction.lean, Witness.cases."""
    version, lock = bytes.fromhex("01000000"), bytes(4)
    txin = bytes(36) + b"\x00" + bytes.fromhex("ffffffff")
    txout = bytes(9)

    def extended(flags, stack):
        return version + bytes([0, flags, 1]) + txin + b"\x01" + txout + stack

    cases = [version + b"\x00\x00" + lock, version + b"\x00\x00", version + b"\x00",
             version + b"\x00\x01\x00\x01" + txout + lock]
    for flags in (1, 2, 3, 0xff):
        stacks = (b"",) if flags == 2 else (b"\x01\x01\xab", b"\x00", b"\x01\x00",
                  b"\x01\x05\xab", b"\xfd\x01\x00\x01\xab", compact_size(MAX_SIZE + 1),
                  b"\x01" + compact_size(MAX_SIZE + 1))
        for stack in stacks:
            cases += [extended(flags, stack), extended(flags, stack) + lock]
    cases.append(version + b"\x00\x02\x01" + txin + b"\x01" + txout[:4])
    cases.append(extended(1, b"\x01\x01\xab") + lock + b"\x00")
    return [r for b in cases for r in tx_requests(b, True)]


def set_large_base() -> list[dict]:
    """Structured base requests across count widths and larger script lengths.

    Core supplies the comparison results for successes and malformed variants.
    """
    requests = []
    for inputs, outputs, script_size in ((253, 253, 0), (254, 254, 1),
                                          (1000, 1, 0), (1, 1000, 0),
                                          (2, 2, 4096), (1, 4, 16384)):
        script = b"\x51" * script_size
        txin = bytes(36) + compact_size(script_size) + script + b"\xff" * 4
        txout = (1).to_bytes(8, "little") + compact_size(script_size) + script
        tx = build_tx((1).to_bytes(4, "little"), [txin] * inputs,
                      [txout] * outputs, bytes(4))
        fields = walk_tx(tx)
        # Select both vector counts and the first script length of each kind.
        selected = [fields["counts"][i] for i in (0, 1, inputs + 1, inputs + 2)]
        variants = [tx, tx + b"\x00", tx + b"\xfd\x01\x02", tx + bytes(range(40))]
        for start, end, value in selected:
            variants.extend(tx[:start] + replacement + tx[end:]
                            for replacement in count_variants(value))
            variants.extend(tx[:n] for n in range(start, end))
        # End within a script, a sequence, an amount and the lock time.
        variants.extend(tx[:n] for n in (selected[1][1] + script_size // 2,
                                         4 + len(compact_size(inputs)) + len(txin) - 1,
                                         selected[2][1] + 7,
                                         selected[3][1] + script_size // 2, len(tx) - 1))
        for data in variants:
            requests.extend(tx_requests(data))
            requests.append(sighash_request(data.hex(), "51", 0, 1))
    return requests


# Work requests carry no generated expected results. Core supplies the comparison.
def set_work_compact() -> list[dict]:
    requests = []
    for size in range(256):
        for word in (0, 1, 0x7f, 0x80, 0xff, 0x100, 0xffff, 0x10000, 0x123456, 0x7fffff):
            for sign in (0, 0x800000):
                requests.append({"op": "work.set_compact", "compact": size << 24 | sign | word})
    values = {0, (1 << 256) - 1}
    for bit in range(256):
        values.update(v for v in ((1 << bit) - 1, 1 << bit, (1 << bit) + 1) if v < 1 << 256)
    for value in sorted(values):
        for negative in (False, True):
            requests.append({"op": "work.get_compact", "value_hex": f"{value:064x}", "negative": negative})
    return requests


def calculate_request(network, selection, height, last_time, first_time, bits):
    return {"op": "work.calculate_next", "network": network, "selection_height": selection,
            "last_height": height, "last_time": last_time, "first_time": first_time, "last_bits": bits}


def set_work_retarget() -> list[dict]:
    requests = []
    for network in ("mainnet", "testnet", "regtest"):
        for selection in (0, 9, 10, 19, 20, 144999, 145000, 157499, 157500, 158100, 371337, 0xffffffff):
            for height in (0, 4999, 5000, 9999, 10000, 145000, 2147483646):
                # Include clamp boundaries for every network timespan, and negative differences.
                spans = {-69, -68, -67, -8, -7, -6, -1, 0, 1, 2, 7, 8, 9,
                         48, 52, 59, 60, 61, 67, 68, 69, 307, 308, 309,
                         899, 900, 901, 1799, 1800, 1801, 3599, 3600, 3601,
                         14399, 14400, 14401, 57599, 57600, 57601}
                for span in sorted(spans):
                    for bits in (0, 0x04923456, 0x1b671062, 0x207fffff, 0xff123456):
                        requests.append(calculate_request(network, selection, height, 100000 + span, 100000, bits))
            for last_time, first_time in ((0, 0xffffffff), (0xffffffff, 0), (0xffffffff, 0xffffffff)):
                requests.append(calculate_request(network, selection, 145000, last_time, first_time, 0x1e0fffff))
    return requests


def work_chain(height, count=241, bits=0x1c123456, spacing=60):
    return [{"height": h, "time": 1000000 + h % 100000 * spacing, "bits": bits}
            for h in range(height, max(-1, height - count), -1)]


def next_request(network, chain, candidate_time):
    return {"op": "work.next", "network": network, "chain": chain, "candidate_time": candidate_time}


def set_work_next() -> list[dict]:
    requests = []
    heights = (0, 1, 8, 9, 10, 19, 20, 238, 239, 240, 479, 4999, 5000, 9999, 10000,
               144998, 144999, 145000, 145001, 157498, 157499, 157500, 157501,
               158099, 158100, 371336, 371337, 2147483646)
    for network in ("mainnet", "testnet", "regtest"):
        spacing = 1 if network == "regtest" else 60
        requests.append(next_request(network, [], 0))
        for height in heights:
            for bits in (0x1c123456, 0x1e0fffff, 0x207fffff):
                chain = work_chain(height, bits=bits, spacing=spacing)
                for delay in (0, spacing * 2 - 1, spacing * 2, spacing * 2 + 1):
                    requests.append(next_request(network, chain, chain[0]["time"] + delay))
    return requests


def set_work_recovery() -> list[dict]:
    requests = []
    for height in (1, 2, 238, 240, 241, 478, 144998):
        for length in (1, 2, 10, 241):
            chain = work_chain(height, count=min(height + 1, 241), bits=0x1e0fffff)
            # Stop at a nonminimum entry or an interval boundary, before any missing link.
            stop = min(length - 1, len(chain) - 1)
            chain[stop] = {**chain[stop], "bits": 0x1c123456}
            requests.append(next_request("testnet", chain, chain[0]["time"] + 120))
    return requests


def set_work_headers() -> list[dict]:
    chain, requests = [], []
    for line in (ROOT / "tests/work/mainnet-headers/headers.txt").read_text().splitlines():
        height, raw = line.split()
        header = bytes.fromhex(raw)
        entry = {"height": int(height), "time": int.from_bytes(header[68:72], "little"),
                 "bits": int.from_bytes(header[72:76], "little")}
        # The first two records supply context, and 144720 lacks its retarget ancestor.
        if int(height) >= 144721:
            requests.append(next_request("mainnet", chain.copy(), entry["time"]))
        chain.insert(0, entry)
    return requests


def set_header_prefixes() -> list[dict]:
    return [{"op": "header.read", "bytes_hex": raw[:n].hex()}
            for raw, _ in header_records() for n in range(80)]


def set_header_boundaries() -> list[dict]:
    requests = []
    base = header_fields(bytes(range(80)))
    for field in ("version", "time", "bits", "nonce"):
        for value in (0, 1, 255, 256, 257, 0x7fffffff, 0x80000000, 0xffffffff):
            header = {**base, field: value}
            raw = (header["version"].to_bytes(4, "little") + bytes.fromhex(header["prev_block_hex"])
                   + bytes.fromhex(header["merkle_root_hex"])
                   + b"".join(header[k].to_bytes(4, "little") for k in ("time", "bits", "nonce")))
            requests.extend([{"op": "header.encode", "header": header},
                             {"op": "header.hash", "header": header},
                             {"op": "header.read", "bytes_hex": raw.hex() + "00ff"}])
    return requests


def set_merkle_generated() -> list[dict]:
    requests = []
    for n in range(65):
        leaves = [sha256d(i.to_bytes(4, "little")).hex() for i in range(n)]
        variants = [leaves]
        if n >= 2:
            variants.extend([[leaves[0]] * n, leaves[:-1] + [leaves[-2]]])
        width = 1
        while 2 * width <= n:
            # Equal aligned complete subtrees at each possible level, without padding.
            variants.append(leaves[:width] * 2 + leaves[2 * width:])
            width *= 2
        if n > 1 and n & (n - 1):
            # Duplicate the final complete subtree, as Core's deterministic test does.
            width = n & -n
            variants.append(leaves + leaves[-width:])
        requests.extend({"op": "merkle.compute", "leaves_hex": xs} for xs in variants)
    return requests


def set_hash_boundaries(algorithm: str) -> list[dict]:
    lengths = set(range(201))
    for blocks in range(1, 17):
        for delta in (-10, -9, -8, -1, 0, 1):
            lengths.add(64 * blocks + delta)
    return [{"op": "hash." + algorithm,
             "bytes_hex": bytes((i * 131 + n) & 255 for i in range(n)).hex()}
            for n in sorted(lengths)]


# The number of requests that --quick takes from the start of each sampled set.
QUICK_SAMPLE = 8
# The number of corpus records whose two-call composition --quick runs.
QUICK_COMPOSITIONS = 32
QUICK_SETS = (CHECK_QUICK_SET, *VALIDATE_QUICK_SETS, "subsidy boundaries and fixed schedule", "header sequence regtest 34", "header sequence state boundaries", "contextual boundaries", "header PoW fixtures", "full header readers", "header version boundaries", "pubkey Core signatures", "Script signature verdict", "fixtures", "compactsize", "sighash endpoints", "witness flags and stacks",
              "work compact boundaries", "regtest legacy wrap case", "work missing skip traversal", "header field boundaries", "Merkle generated", "Merkle branch mutations", "partial Merkle tree mutations",
              "RIPEMD-160 padding boundaries", "Hash160 padding boundaries", "SHA-1 padding boundaries", "Script reader truncations", "Script resource boundaries", "Script resource boundaries base",
              "Script legacy corpus base", "Script legacy corpus transaction", "Script harness refusal domain", "Script refusal precedence",
              "Script tx spends accept base", "Script tx spends unknown base",
              "Script tx spends accept transaction", "Script tx spends unknown transaction")


def quick_wanted(name: str) -> bool:
    """Whether --quick keeps the set `name`, whole or as a sample."""
    return (name in QUICK_SETS or name.startswith("Script targeted ") or
            name in (f"header sequence mutations seed {SEQUENCE_SEED}", f"contextual mutations seed {CONTEXT_SEED}"))


def request_sets(wanted=None) -> tuple[list[tuple[str, list[dict]]], list[str]]:
    """The named request sets of the full run, in stream order, and the fixtures left out.

    With `wanted`, a predicate on a set's name, the result has only the sets that it keeps, and the
    sets that it drops are not built when that is possible. A builder of several sets runs whole.
    Each kept set has the requests of the full run."""
    keep = wanted or (lambda name: True)
    cache = {}

    def once(function):
        def value():
            if function not in cache:
                cache[function] = function()
            return cache[function]
        return value

    loaded = once(load_fixtures)
    fixtures = lambda: loaded()[0]
    records = once(sighash_records)
    corpus = once(corpus_txs)
    sighash_txs = once(lambda: [bytes.fromhex(r[0]) for r in records()])
    all_txs = lambda: corpus() + sighash_txs()
    witness_corpus = once(lambda: corpus_txs(True))
    extended = once(lambda: [b for b in witness_corpus() if b[4] == 0])
    # Three sets draw from one generator in this order, so they are built together or not at all.
    def random_sets():
        rng = random.Random(SEED)
        return {"sighash random": set_sighash_random(records(), rng, 2000),
                "byte flips": set_flips(all_txs(), rng, 5000),
                "witness byte flips": set_flips(witness_corpus(), rng, 5000, True)}

    drawn = once(random_sets)
    # Each entry is a pair of a name and the function that builds its set, or a function that
    # builds several named sets.
    entries = [
        ("fixtures", lambda: [r for r in fixtures() if not str(r.get("id", "")).startswith(("work-d16-", "work-d7-"))]),
        ("work D16 bignum_SetCompact", lambda: [r for r in fixtures() if str(r.get("id", "")).startswith("work-d16-")]),
        ("work D7 get_next_work", lambda: [r for r in fixtures() if str(r.get("id", "")).startswith("work-d7-")]),
        ("sighash.json", lambda: set_sighash_corpus(records())),
        ("corpus", lambda: set_corpus(corpus())),
        ("prefixes", lambda: set_prefixes(all_txs())),
        ("suffixes", lambda: set_suffixes(all_txs())),
        ("count and fixed fields", lambda: set_fields(corpus() + sighash_txs()[:100])),
        ("shapes", lambda: set_shapes(corpus() + sighash_txs()[:100])),
        ("compactsize", set_compactsize),
        ("sighash endpoints", lambda: set_sighash_endpoints(records())),
        ("sighash random", lambda: drawn()["sighash random"]),
        ("byte flips", lambda: drawn()["byte flips"]),
        ("witness corpus (all records)", lambda: set_corpus(witness_corpus(), True)),
        ("witness corpus (extended records)", lambda: set_corpus(extended(), True)),
        ("witness prefixes", lambda: set_prefixes(extended(), True)),
        ("witness suffixes", lambda: set_suffixes(extended(), True)),
        ("witness counts, lengths and stacks", lambda: set_fields(witness_corpus(), True)),
        ("witness flags and stacks", set_witness_cases),
        ("witness byte flips", lambda: drawn()["witness byte flips"]),
        ("large structured base", set_large_base),
        ("work compact boundaries", set_work_compact),
        ("work retarget boundaries", set_work_retarget),
        ("regtest legacy wrap case", lambda: [calculate_request("regtest", 0, 1, 901, 0, 0x207fffff)]),
        ("work network chains", set_work_next),
        ("work testnet recovery", set_work_recovery),
        ("work mainnet headers", set_work_headers),
        # Height 256 has no skip destination in this suffix. GetAncestor(239) crosses it.
        ("work missing skip traversal", lambda: [next_request("mainnet", work_chain(479), 1028800)]),
        ("header fixtures", lambda: [r for r, _ in header_fixtures()]),
        ("header truncated prefixes", set_header_prefixes),
        ("header field boundaries", set_header_boundaries),
        ("Merkle fixtures", lambda: [r for r, _ in merkle_fixtures()]),
        ("Merkle generated", set_merkle_generated),
        branch_sets,
        pmt_sets,
        ("RIPEMD-160 and Hash160 fixtures", lambda: [r for r, _ in hash_fixtures()]),
        ("RIPEMD-160 padding boundaries", lambda: set_hash_boundaries("ripemd160")),
        ("Hash160 padding boundaries", lambda: set_hash_boundaries("hash160")),
        ("SHA-1 fixtures", lambda: [r for r, _ in sha1_fixtures()]),
        ("SHA-1 padding boundaries", lambda: set_hash_boundaries("sha1")),
        header_pow_sets,
        contextual_sets,
        contextual_body_sets,
        sequence_sets,
        subsidy_sets,
        block_check_sets,
        block_validate_sets,
        ("tx.check corpus", lambda: check_corpus_requests(corpus(), witness_corpus())),
        pubkey_sets,
        ("Script signature verdict", signature_spends),
        ("Script fixed-digest spends", fixed_digest_spends),
        ("Script campaign fixtures", campaign_fixtures),
        script_sets,
        legacy_sets,
        tx_spend_sets,
        locktime_sets,
        ("Script refusal precedence", refusal_precedence_set),
        ("Script harness refusal domain", refused_set),
    ]
    sets = []
    for entry in entries:
        if callable(entry):
            sets.extend((name, reqs) for name, reqs in entry() if keep(name))
        elif keep(entry[0]):
            sets.append((entry[0], entry[1]()))
    # load_fixtures also records the fixtures left out, which every run prints.
    return sets, loaded()[1]


# ---------------------------------------------------------------------------
# Comparison


def json_equal(a, b) -> bool:
    """Equality of JSON values. Unlike Python's `==`, `true` is not `1` and `1.0` is not `1`."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(json_equal(x, y) for x, y in zip(a, b))
    return a == b


def is_hex(s) -> bool:
    return isinstance(s, str) and len(s) % 2 == 0 and all(c in "0123456789abcdefABCDEF" for c in s)


def first_difference(a, b, path="") -> str:
    if type(a) is not type(b):
        return path or "/"
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                return f"{path}/{k}"
            if not json_equal(a[k], b[k]):
                return first_difference(a[k], b[k], f"{path}/{k}")
    if isinstance(a, list):
        if len(a) != len(b):
            return f"{path} (length)"
        for i, (x, y) in enumerate(zip(a, b)):
            if not json_equal(x, y):
                return first_difference(x, y, f"{path}/{i}")
    return path or "/"


def outcome(resp: dict) -> str:
    """A short name for the kind of a response, for the report."""
    if "ok" in resp:
        if "valid" in resp["ok"]:
            return "valid:" + str(resp["ok"]["valid"]).lower()
        if "result" in resp["ok"]:
            return ":".join(str(resp["ok"][k]) for k in ("result", "reason", "script_error") if k in resp["ok"])
        plan = resp["ok"].get("plan")
        return f"ok:{plan}" if plan else "ok"
    err = resp.get("error", {})
    return ":".join(str(err[k]) for k in ("kind", "reason", "argument") if k in err)


def compare_refused(req, ours, core):
    """Validate an excluded request without assigning a Script verdict to either side."""
    if (set(core) != {"id", "error"} or not isinstance(core["error"], dict) or
            set(core["error"]) != {"kind", "message"} or core["error"]["kind"] != "request" or
            not isinstance(core["error"]["message"], str)):
        return "HARNESS_REFUSAL", "Core must refuse requests outside its assertion domain"
    error = validate_eval(req, ours, True)
    if error or ours["ok"] != {"result": "unsupported", "reason": "flags", "bits": req["flags"] & (0xffffffff ^ 1567)}:
        return "ORACLE_REFUSAL", error or "Lean must retain unsupported flags outside the harness domain"
    return None


def compare(req: dict, ours: dict, core: dict, peer: str = "core") -> tuple[str, str] | None:
    """None when the responses agree, else a failure code and a message."""
    if req["op"] == "block.header_sequence":
        expected = SEQUENCE_EXPECTATIONS.get(sequence_key(req))
        if expected is not None and "error" in expected:
            # Core refuses an incomplete view before invoking assertion-bearing helpers.
            if (not json_equal(ours.get("error"), expected["error"]) or
                    not json_equal(core.get("error"), core_refusal(expected["error"]))):
                return "HEADER_SEQUENCE", "adapter error or Core refusal differs from fixture"
            return None
        from oracle_header_sequence import well_shaped
        projected = []
        for side, response in (("oracle", ours), (peer, core)):
            if set(response) != {"id", "ok"} or not isinstance(response["ok"], dict):
                return "HEADER_SEQUENCE", f"{side} must return a sequence verdict"
            ok = dict(response["ok"])
            if side == "oracle":
                if "diagnostic" not in ok or (ok["diagnostic"] is not None and not isinstance(ok["diagnostic"], str)):
                    return "HEADER_SEQUENCE", "missing or malformed Lean diagnostic"
                ok.pop("diagnostic")
            if not well_shaped(ok):
                return "HEADER_SEQUENCE", "malformed sequence verdict"
            projected.append({"id": response["id"], "ok": ok})
        # Establish agreement on the rejection and prefix before deciding whether
        # pointer-address order can change the marking path at that position.
        def without_marks(response):
            return {**response, "ok": {k: v for k, v in response['ok'].items() if k != 'marked_failed_child'}}
        if not json_equal(*(without_marks(r) for r in projected)):
            return "HEADER_SEQUENCE", f"first difference at {first_difference(*projected)}"
        if expected is not None and not json_equal(without_marks(projected[0])['ok'],
                                                   {k: v for k, v in expected.items() if k != 'marked_failed_child'}):
            return "HEADER_SEQUENCE", "oracle disagrees with independent expectation"
        if not exclude_marks(req, projected[0]['ok']):
            if not json_equal(*projected):
                return "HEADER_SEQUENCE", f"first difference at {first_difference(*projected)}"
            if expected is not None and not json_equal(projected[0]['ok'], expected):
                return "HEADER_SEQUENCE", "oracle disagrees with independent expectation"
        return None
    for side, resp in (("oracle", ours), (peer, core)):
        if resp.get("error", {}).get("kind") == "request":
            return "REQUEST_ERROR", f"{side} rejected the request: {resp['error'].get('message')}"
    if req["op"] == "block.contextual_check_body":
        return compare_body(req, ours, core, peer)
    if req["op"] == "block.subsidy":
        return compare_subsidy(req, ours, core, peer)
    if req["op"] == "block.validate":
        return compare_validate(req, ours, core, peer)
    if req["op"] in CHECK_LABELS:
        return compare_block_check(req, ours, core, peer)
    if req["op"] == "block.contextual_check":
        for side, response in (("oracle", ours), (peer, core)):
            if "ok" not in response:
                return "CONTEXTUAL_HEADER", f"{side} must return a verdict"
            ok = dict(response["ok"])
            if side == "oracle":
                if "diagnostic" not in ok or (ok["diagnostic"] is not None and not isinstance(ok["diagnostic"], str)):
                    return "CONTEXTUAL_HEADER", "missing or malformed Lean diagnostic"
                ok.pop("diagnostic")
            if (set(ok) != {"valid", "reject_reason"} or type(ok["valid"]) is not bool or
                    (ok["valid"] and ok["reject_reason"] is not None) or
                    (not ok["valid"] and not isinstance(ok["reject_reason"], str))):
                return "CONTEXTUAL_HEADER", "malformed contextual verdict"
            expected = CONTEXT_EXPECTATIONS.get(context_key(req))
            if expected is not None and not json_equal(ok, expected):
                return "CONTEXTUAL_HEADER", f"{side} disagrees with independent expectation"
        projected = {**ours, "ok": {k: v for k, v in ours["ok"].items() if k != "diagnostic"}}
        if not json_equal(projected, core):
            return "CONTEXTUAL_HEADER", f"first difference at {first_difference(projected, core)}"
        return None
    if req["op"] in HEADER_CODES:
        op = req["op"]
        code = HEADER_CODES[op]
        for side, response in (("oracle", ours), (peer, core)):
            if "ok" in response:
                ok = dict(response["ok"])
                if op in ("auxpow.check", "block.check_pow", "block.check_version"):
                    # Only Lean's diagnostic is excluded. All other fields remain contractual.
                    if side == "oracle":
                        if "diagnostic" not in ok or (ok["diagnostic"] is not None and not isinstance(ok["diagnostic"], str)):
                            return code, "missing or malformed Lean diagnostic"
                        ok.pop("diagnostic", None)
                    if set(ok) != {"valid"} or type(ok["valid"]) is not bool:
                        return code, "expected one Boolean valid field"
                expected = HEADER_EXPECTATIONS.get(header_key(req))
                if expected is not None and not json_equal(ok, expected):
                    return code, f"{side} disagrees with committed fixture"
        if op in ("auxpow.check", "block.check_pow", "block.check_version") and "ok" in ours:
            ours = {**ours, "ok": {k: v for k, v in ours["ok"].items() if k != "diagnostic"}}
        if header_key(req) in HEADER_EXPECTATIONS and ("ok" not in ours or "ok" not in core):
            return code, "fixture must return a verdict or digest"
        if not json_equal(ours, core):
            return code, f"first difference at {first_difference(ours, core)}"
        return None
    if req["op"] == "merkle.partial_tree_extract" and "ok" in ours:
        # Only Lean's diagnostic is excluded. All other fields remain contractual.
        ok = dict(ours["ok"])
        if "diagnostic" not in ok or (ok["diagnostic"] is not None and not isinstance(ok["diagnostic"], str)):
            return "MISMATCH", "missing or malformed Lean diagnostic"
        if (ok.pop("diagnostic") is None) != (ok.get("extracted") is True):
            return "MISMATCH", "the Lean diagnostic disagrees with the field extracted"
        ours = {**ours, "ok": ok}
    if req["op"] == "pubkey.verify":
        for resp in (ours, core):
            if "ok" in resp and (set(resp["ok"]) != {"valid"} or type(resp["ok"]["valid"]) is not bool):
                return "PUBKEY_VALID", "pubkey.verify requires one Boolean valid field"
    if req["op"] in ("script.eval", "script.verify_legacy") and "ok" in ours and "ok" in core:
        for response, allow in ((ours, True), (core, False)):
            error = validate_eval(req, response, allow)
            if error:
                return "SCRIPT_RESULT", error
        if ours["ok"]["result"] == "unsupported":
            return None
    if req["op"] == "sighash.legacy" and "ok" in ours and "ok" in core:
        ok = dict(ours["ok"])
        if "preimage_hex" in core["ok"]:
            return "PROJECTION", "core response has preimage_hex"
        if ok.get("plan") == "hash_bytes":
            if "preimage_hex" not in ok:
                return "PREIMAGE", "oracle response has no preimage_hex for plan hash_bytes"
            preimage = ok.pop("preimage_hex")
            if not is_hex(preimage):
                return "PREIMAGE", "oracle preimage_hex is not a string of hexadecimal digits"
            if sha256d(bytes.fromhex(preimage)).hex() != core["ok"].get("digest_hex"):
                return "PREIMAGE", "oracle preimage does not hash to Core's digest"
        elif "preimage_hex" in ok:
            return "PREIMAGE", "oracle response has preimage_hex for plan fixed_digest"
        ours = {**ours, "ok": ok}
    if not json_equal(ours, core):
        if req["op"] == "pubkey.verify":
            return "PUBKEY_VALID", f"first difference at {first_difference(ours, core)}"
        if (req["op"] == "script.verify_legacy" and
                {k: v for k, v in req.items() if k != "id"} in signature_spends() + fixed_digest_spends()):
            return "SIGNATURE_VERDICT", f"first difference at {first_difference(ours, core)}"
        return "MISMATCH", f"first difference at {first_difference(ours, core)}"
    return None


def check_issuance(requests: list[dict], ours: list[dict], oracle: str, harness: str, timeout: float,
                   third=None) -> list[str]:
    """The bound of `chain_issuance_bound` on each `block.validate` request that starts at the genesis block.

    Both programs answer `block.subsidy` for the accepted heights, and each total value of the
    oracle's response must be at most the sum of the subsidies up to its height. The comparison
    has already required the harness to report the same totals.

    A third program that declares `block.subsidy` gets the same subsidy requests. Its subsidies
    must equal both references', and the bound must hold on the total values of its own
    `block.validate` response when it declares that operation too."""
    failures = []
    for req, a in zip(requests, ours):
        if req["op"] != "block.validate" or not isinstance(a.get("ok"), dict):
            continue
        sent = issuance_requests(req, a["ok"])
        # An empty list still has the bound 0 for the genesis block alone.
        if sent is None:
            continue
        sent = [{**r, "id": f"{req['id']}-s{i}"} for i, r in enumerate(sent)]
        lean_answers = core_answers = None
        try:
            lean_answers = run_stream(oracle, sent, timeout)
            core_answers = run_stream(harness, sent, timeout)
            failure, summary = issuance_bound(req, a["ok"], sent, lean_answers, core_answers)
        except RunError as e:
            failure = (e.code, str(e))
        if third:
            for s in sent:
                third.coverage.baseline(s["op"], "issuance", failure is None)
            issuance_third(third, req, sent, lean_answers, core_answers, timeout)
        if failure:
            failures.append(failure[0])
            print(f"FAIL {failure[0]} [{req['id']}] {failure[1]}")
            continue
        print(f"block.validate {req['id']}: total value {summary['set_value']} koinu after height "
              f"{a['ok']['blocks'][-1]['height']}, at most the sum of the subsidies {summary['subsidy_sum']} koinu, "
              f"at {summary['bound_points']} points")
    return failures


def issuance_third(third, req, sent, lean_answers, core_answers, timeout):
    """The issuance check of the third program on one `block.validate` request."""
    phase, op = "issuance", "block.subsidy"
    cases = sum(len(r["cases"]) for r in sent)
    if not third.supports(op):
        third.coverage.count(op, phase, "unsupported_operation", number=len(sent))
        third.coverage.property("issuance bound", "unavailable", f"{op} is not declared")
        return
    if lean_answers is None or core_answers is None:
        third.coverage.count(op, phase, "reference_excluded", number=len(sent))
        third.coverage.property("issuance bound", "unavailable", "a reference did not answer the subsidy requests")
        return
    answers = third.run(sent, timeout, f"issuance {req['id']}") if third.ready else None
    if answers is None:
        third.coverage.count(op, phase, "not_run", number=len(sent))
        third.coverage.property("issuance bound", "unavailable", "the third program did not answer")
        return
    third.coverage.add_work(op, phase, "seed_cases", cases)
    passed = True
    for s, x, y, t in zip(sent, lean_answers, core_answers, answers):
        judgement = third_program.judge(s, x, y, t, compare, third.name)
        third.record(s, phase, judgement, f"issuance {req['id']}", {"oracle": x, "core": y, third.name: t})
        passed = passed and judgement.failure is None and judgement.outcome == "compared"
    validated = third.validated.get(req["id"])
    if not passed:
        third.coverage.property("issuance bound", "failed", "the subsidies differ")
    elif validated is None:
        third.coverage.property("issuance bound", "unavailable", "no compared block.validate response of the third program")
    else:
        projected = [third_program.project(s, t)[0] for s, t in zip(sent, answers)]
        failure, _ = issuance_bound(req, validated, sent, lean_answers, projected, third.name)
        if failure:
            third.fail(failure[0], f"issuance {req['id']}", f"{third.name}: {failure[1]}")
            third.coverage.property("issuance bound", "failed", failure[1][:200])
        else:
            third.coverage.property("issuance bound", "passed")


def check_versions(oracle: str, harness: str, timeout: float, oracle_format: str = ORACLE_FORMAT) -> list[str]:
    failures = []
    for program, expected in ((oracle, oracle_format), (harness, oracle_format + "-core-projection")):
        try:
            out = run_program(program, ["--version"], "", timeout).strip()
            resp = run_stream(program, [{"id": "version", "op": "oracle.version"}], timeout)[0]
        except RunError as e:
            failures.append(f"FAIL {e.code} {e}")
            continue
        if out != json.dumps({"format": expected}, separators=(",", ":")):
            failures.append(f"FAIL VERSION {program} --version printed {out!r}, expected format {expected}")
        if resp.get("ok") != {"format": expected}:
            failures.append(f"FAIL VERSION {program} oracle.version answered {json.dumps(resp)}")
    return failures


def compare_adapter_limits(oracle, harness, timeout, third=None):
    """Check both adapters, and the third program on its declared operations, against the
    documented resource-limit expectations."""
    cases = adapter_limit_cases()
    requests = [{**request, "id": f"resource-{i}"} for i, (request, _) in enumerate(cases)]
    try:
        ours = run_stream(oracle, requests, timeout)
        core = run_stream(harness, requests, timeout)
    except RunError as error:
        print(f"FAIL {error.code} Script adapter limits: {error}")
        return [error.code]
    failures = []
    for request, (_, expected), a, b in zip(requests, cases, ours, core):
        passed = all(json_equal(response, {"id": request["id"], **expected}) for response in (a, b))
        if not passed:
            print(f"FAIL MISMATCH Script adapter limits: {request['id']}")
            failures.append("MISMATCH")
        if third:
            third.coverage.baseline(request["op"], "adapter_limits", passed)
    print(f"Script adapter limits: {len(cases)} requests, {len(failures)} disagreements")
    if third:
        sent = [i for i, r in enumerate(requests) if third.supports(r["op"])]
        answers = third.run([requests[i] for i in sent], timeout, "Script adapter limits") if third.ready else None
        answers = dict(zip(sent, answers)) if answers is not None else None
        for i, (request, (_, expected), a, b) in enumerate(zip(requests, cases, ours, core)):
            if not third.supports(request["op"]):
                third.coverage.count(request["op"], "adapter_limits", "unsupported_operation")
            elif answers is None:
                third.coverage.count(request["op"], "adapter_limits", "not_run")
            else:
                t = answers[i]
                pairs = {"lean_third": json_equal(t, a), "core_third": json_equal(t, b)}
                failure = None
                if not json_equal(t, {"id": request["id"], **expected}):
                    failure = ("MISMATCH", f"{request['id']}: the third program disagrees with the documented expectation")
                judgement = third_program.Judgement("compared", pairs, failure)
                third.record(request, "adapter_limits", judgement, "Script adapter limits",
                             {"oracle": a, "core": b, third.name: t})
    return failures


def compare_compositions(oracle, harness, timeout, limit=None, third=None):
    """Run two calls per corpus record, with each side's own successful stack.

    `limit` keeps only the first records, for --quick."""
    records = corpus_records()[:limit]
    first = [{**evaluation(bytes.fromhex(r["scriptSig_hex"]), r["effective_flags_mask"]),
              "id": f"composition-{r['source_index']}"} for r in records]
    try:
        sides = []
        for program in (oracle, harness):
            initial = run_stream(program, first, timeout)
            second = [{**evaluation(bytes.fromhex(r["scriptPubKey_hex"]), r["effective_flags_mask"], a["ok"]["stack_hex"]),
                       "id": req["id"]}
                      for r, req, a in zip(records, first, initial)
                      if a.get("ok", {}).get("result") == "accepted"]
            final = {r["id"]: r for r in run_stream(program, second, timeout)}
            sides.append((initial, final))
    except RunError as e:
        print(f"FAIL {e.code} Script corpus composition: {e}")
        return [e.code]
    failures, outcomes, unsupported, baseline = [], {}, {}, []
    for record, req, a, b in zip(records, first, sides[0][0], sides[1][0]):
        failure = compare(req, a, b)
        final_a = sides[0][1].get(req["id"], a)
        final_b = sides[1][1].get(req["id"], b)
        if failure is None:
            # An unsupported first call stays a first-call result.
            final_req = req if a.get("ok", {}).get("result") != "accepted" else {**req, "bytes_hex": record["scriptPubKey_hex"]}
            failure = compare(final_req, final_a, final_b)
        baseline.append(failure is None)
        label = outcome(final_b)
        outcomes[label] = outcomes.get(label, 0) + 1
        if final_a.get("ok", {}).get("result") == "unsupported":
            label = final_a["ok"].get("reason", "malformed") + " -> Core " + label
            unsupported[label] = unsupported.get(label, 0) + 1
        if failure:
            failures.append(failure[0])
            if len(failures) <= MAX_REPORTS:
                print(f"FAIL {failure[0]} Script corpus composition source_index={req['id']}: {failure[1]}")
    skipped = sum(unsupported.values())
    print(f"Script corpus composition: {len(records)} records, {len(records) - skipped} compared, {skipped} unsupported, {len(failures)} disagreements")
    print("  Core's outcomes: " + ", ".join(f"{k} {v}" for k, v in sorted(outcomes.items())))
    for label, count in sorted(unsupported.items()):
        print(f"  unsupported {label}: {count}")
    if third:
        compose_third(third, records, first, sides, baseline, timeout)
    return failures


def compose_third(third, records, first, sides, baseline, timeout):
    """The two-call composition of the third program, with its own successful stack.

    Each record counts once under `script.eval` in the phase `composition`. The judgement is the
    one of the second call, or of the first call when that call fails or is not accepted. Only the
    pairs that a judgement checks are counted: a record whose Lean call is unsupported counts
    `core_third` alone."""
    phase, op = "composition", "script.eval"
    for passed in baseline:
        third.coverage.baseline(op, phase, passed)
    if not third.supports(op):
        third.coverage.count(op, phase, "unsupported_operation", number=len(records))
        third.coverage.property("Script corpus composition", "unavailable", f"{op} is not declared", len(records))
        return
    initial = third.run(first, timeout, "Script corpus composition") if third.ready else None
    final = {}
    if initial is not None:
        second = [{**evaluation(bytes.fromhex(r["scriptPubKey_hex"]), r["effective_flags_mask"], t["ok"]["stack_hex"]),
                   "id": req["id"]}
                  for r, req, t in zip(records, first, initial)
                  if t.get("ok", {}).get("result") == "accepted" and isinstance(t["ok"].get("stack_hex"), list)]
        answers = third.run(second, timeout, "Script corpus composition") if second else []
        final = {r["id"]: r for r in answers} if answers is not None else None
    if initial is None or final is None:
        third.coverage.count(op, phase, "not_run", number=len(records))
        return
    for record, req, a, b, t in zip(records, first, sides[0][0], sides[1][0], initial):
        judgement = third_program.judge(req, a, b, t, compare, third.name)
        responses = {"oracle": a, "core": b, third.name: t}
        # The second call follows the third program's own accepted first call. The first call already
        # agrees with Core, so Core made its second call too. When Lean's first call is unsupported,
        # `judge` compares the second calls of Core and the third program alone.
        if (judgement.failure is None and judgement.outcome == "compared"
                and t.get("ok", {}).get("result") == "accepted" and req["id"] in final):
            final_req = {**req, "bytes_hex": record["scriptPubKey_hex"]}
            final_a = sides[0][1].get(req["id"], a)
            final_b = sides[1][1].get(req["id"], b)
            final_t = final.get(req["id"], t)
            judgement = third_program.judge(final_req, final_a, final_b, final_t, compare, third.name)
            responses = {"oracle": final_a, "core": final_b, third.name: final_t}
        third.record(req, phase, judgement, f"Script corpus composition source_index={req['id']}", responses)


def check_operation_counts(requests: list[dict], expected: dict[str, int] | None = None,
                           source: str = "EXPECTED_OPERATION_COUNTS in scripts/compare_core.py") -> list[str]:
    """Require the stream to hold the expected number of requests for each operation.

    Prints one `FAIL REQUEST_COUNT` line for each operation whose count differs,
    including an operation that only one side names, and returns one failure code per line.
    `source` names the place that holds the expected counts."""
    if expected is None:
        expected = EXPECTED_OPERATION_COUNTS
    actual = {}
    for request in requests:
        actual[request["op"]] = actual.get(request["op"], 0) + 1
    failures = []
    for op in sorted(set(actual) | set(expected)):
        if actual.get(op, 0) != expected.get(op, 0):
            failures.append("REQUEST_COUNT")
            print(f"FAIL REQUEST_COUNT {op}: {actual.get(op, 0)} requests, expected {expected.get(op, 0)}. "
                  f"If the change is intended, update {source} "
                  "and the counts that docs/comparison-evidence.md quotes.")
    if not failures:
        print(f"operation counts: {len(expected)} operations and {sum(expected.values())} stream requests match {source.split()[0]}")
    return failures


def check_auxpow_reconstruction(harness, timeout):
    """Core's independently constructed check_auxpow bytes and verdicts match the pinned records."""
    from oracle_header_pow import payload_cases
    try:
        rows = json.loads(run_program(harness, ["--check-auxpow-fixtures"], "", timeout))
        expected = payload_cases()[:26]
        if not isinstance(rows, list) or len(rows) != 26:
            raise ValueError("expected 26 reconstructed cases")
        fields = ("line", "payload_hex", "hash_aux_block_hex", "chain_id", "strict_chain_id", "expected")
        for actual, wanted in zip(rows, expected):
            if not isinstance(actual, dict) or any(not json_equal(actual.get(k), wanted[k]) for k in fields):
                raise ValueError(f"reconstructed bytes or arguments differ at line {wanted['line']}")
            if type(actual.get("valid")) is not bool or actual["valid"] != wanted["expected"]:
                raise ValueError(f"Core verdict differs at line {wanted['line']}")
    except (RunError, ValueError, TypeError) as error:
        print(f"FAIL AUXPOW_RECONSTRUCTION {error}")
        return ["AUXPOW_RECONSTRUCTION"]
    print("AuxPoW reconstruction: 26 payloads, exact bytes and Core verdicts agree")
    return []


def check_auxpow_pow_reconstruction(harness, timeout):
    """Repeat Core's nonce mining and require every recorded byte and assertion to agree."""
    from oracle_header_pow import mined_fixture
    try:
        actual = json.loads(run_program(harness, ["--auxpow-pow-fixtures"], "", timeout))
        expected = {k: v for k, v in mined_fixture().items() if k not in ("generator", "capture_date")}
        if not json_equal(actual, expected):
            raise ValueError(f"Core auxpow_pow differs at {first_difference(actual, expected)}")
    except (RunError, ValueError, TypeError) as error:
        print(f"FAIL AUXPOW_POW_RECONSTRUCTION {error}")
        return ["AUXPOW_POW_RECONSTRUCTION"]
    print("AuxPoW PoW reconstruction: 12 predicate cases, 11 mining checks and two hash checks agree")
    return []


def reference_excluded(req: dict) -> bool:
    """Whether no comparable reference result exists for a third program on `req`.

    A request outside the assertion domain of the harness has no Core verdict, and Lean returns
    unsupported flags for it. A header sequence whose expected response is an error of the finite
    view of the Lean adapter has no consensus result: Core refuses it."""
    if harness_refused(req):
        return True
    if req["op"] == "block.header_sequence":
        expected = SEQUENCE_EXPECTATIONS.get(sequence_key(req))
        return expected is not None and "error" in expected
    return False


def stream_third(third, requests, owner, sent, ours, core, timeout, legacy=False, given=None):
    """Run the third program on its declared, comparable stream requests and judge each response.

    `sent` are the requests that the harness got, so a `block.validate` request has the same
    shortened block list for Core and the third program (`harness_request`). Returns the judgements
    and the responses by stream index. With `legacy`, the caller reports each failure in its
    per-set counts, as
    `--rust-compactsize` did before the third-program mode. `given` are responses to every request
    of the stream that the caller already has, in the place of a run."""
    judgements = {}
    chosen = [i for i, r in enumerate(requests) if third.supports(r["op"]) and not reference_excluded(r)]
    if given is not None:
        answers = [given[i] for i in chosen]
    else:
        answers = third.run([sent[i] for i in chosen], timeout, "stream") if third.ready else None
    answers = dict(zip(chosen, answers)) if answers is not None else None
    for i, (req, name, a, b) in enumerate(zip(requests, owner, ours, core)):
        op = req["op"]
        if not third.supports(op):
            third.coverage.count(op, "stream", "unsupported_operation")
            continue
        if reference_excluded(req):
            third.coverage.count(op, "stream", "reference_excluded")
            continue
        if answers is None:
            third.coverage.count(op, "stream", "not_run")
            continue
        t = answers[i]
        judgement = third_program.judge(req, a, b, t, compare, third.name)
        judgements[i] = judgement
        third.record(req, "stream", judgement, name, {"oracle": a, "core": b, third.name: t}, report=not legacy)
        if op == "block.validate":
            if "blocks_hex" in req:
                third.coverage.add_work(op, "stream", "blocks_requested", len(req["blocks_hex"]))
                third.coverage.add_work(op, "stream", "blocks_sent", len(sent[i]["blocks_hex"]))
                third.coverage.add_work(op, "stream", "blocks_excluded",
                                        len(req["blocks_hex"]) - len(sent[i]["blocks_hex"]))
            projected = third_program.project(req, t)[0]
            if judgement.failure is None and judgement.outcome == "compared" and isinstance(projected.get("ok"), dict):
                third.coverage.add_work(op, "stream", "block_records_compared", len(projected["ok"]["blocks"]))
                third.validated[req["id"]] = projected["ok"]
    return judgements, answers or {}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--timeout", type=float,
                        help="seconds for each program run: 600 by default, and 3600 with --mainnet-blocks, "
                             "where the oracle replays 10,001 blocks")
    parser.add_argument("--quick", action="store_true",
                        help=f"only the sets {', '.join(QUICK_SETS)}, the first {QUICK_SAMPLE} requests of the seeded "
                             f"sequence mutations, of the seeded contextual mutations and of each targeted timelock set, "
                             f"and the composition of the first {QUICK_COMPOSITIONS} corpus records, for the comparator's self-test")
    parser.add_argument("--rust-compactsize", metavar="PATH",
                        help="compare only CompactSize reader requests with this native Rust adapter as a third program; "
                             "a fixed form of --third")
    parser.add_argument("--mainnet-blocks", metavar="DIR",
                        help="compare only block.check, block.contextual_check_body and block.validate on the "
                             "real mainnet block ranges under DIR, which scripts/fetch_release_blocks.py writes")
    third_program.add_arguments(parser)
    parser.add_argument("oracle")
    parser.add_argument("harness")
    args = parser.parse_args()
    if args.mainnet_blocks and (args.quick or args.rust_compactsize):
        parser.error("--mainnet-blocks runs alone, without --quick or --rust-compactsize")
    if args.timeout is None:
        args.timeout = 3600.0 if args.mainnet_blocks else 600.0
    workload = {"mode": "mainnet-blocks" if args.mainnet_blocks else "quick" if args.quick else "full",
                "mainnet_blocks": args.mainnet_blocks}
    third = third_program.from_arguments(parser, args, "compare_core", workload, legacy=bool(args.rust_compactsize))
    if args.rust_compactsize:
        # The legacy CompactSize mode: a third program that declares compactsize.read alone, on the
        # CompactSize reader requests only. Its format and argument come from the oracle's version.
        third = third_program.Third(args.rust_compactsize, "", ["compactsize.read"], None, "compare_core",
                                    {"mode": "compactsize"}, name="rust", legacy=True)
    return third_program.guarded(third, lambda: run(args, third))


def run(args, third) -> int:
    """The comparison. Returns the number of failures of the two references."""
    if third:
        # `guarded` read the revision through children.py.
        revision, dirty = third.source["revision"], third.source["dirty"]
    else:
        revision = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
        dirty = bool(subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True).stdout)
    print(f"DogeLib revision: {revision}" + (" (dirty tree)" if dirty else ""))
    print("Expected Core source revision: e0a1c157791544e818c901bd9341896965afbf9d")
    print("Seeds: transaction mutations 20261104, Script evaluation 20261105, legacy spends 20261106, targeted timelocks 20261107, header PoW 20261108, contextual headers 20261109, header sequences 20261110")

    if args.rust_compactsize:
        try:
            version = json.loads(run_program(args.oracle, ["--version"], "", args.timeout))
            oracle_format = version["format"]
            if oracle_format != ORACLE_FORMAT:
                raise ValueError(f"oracle format {oracle_format!r} does not match pinned {ORACLE_FORMAT}")
            # The legacy identity check, with its old messages, in the place of `Third.handshake`.
            third.label = oracle_format + "-rust-compactsize"
            third.args = ["--oracle-format", oracle_format]
            expected = {"format": third.label}
            rust_version = json.loads(run_program(args.rust_compactsize, [*third.args, "--version"], "", args.timeout))
            response = run_stream(args.rust_compactsize, [{"id": "version", "op": "oracle.version"}],
                                  args.timeout, third.args)[0]
            if not json_equal(rust_version, expected) or not json_equal(response, {"id": "version", "ok": expected}):
                raise ValueError("unexpected Rust projection format")
        except RunError as e:
            print(f"FAIL {e.code} {e}")
            return 1
        except (ValueError, KeyError, TypeError) as e:
            print(f"FAIL VERSION {e}")
            return 1
        third.ready = True
    else:
        oracle_format = ORACLE_FORMAT
        if third:
            third.handshake(args.timeout)
    failures = check_versions(args.oracle, args.harness, args.timeout, oracle_format)
    for line in failures:
        print(line)
    if third:
        third.references = {"lean": {"program": args.oracle, "format": oracle_format},
                            "core": {"program": args.harness, "format": oracle_format + "-core-projection"}}

    if not args.rust_compactsize and not args.mainnet_blocks:
        failures.extend(check_auxpow_reconstruction(args.harness, args.timeout))
        failures.extend(check_auxpow_pow_reconstruction(args.harness, args.timeout))

    if args.rust_compactsize:
        fixtures, excluded = load_fixtures()
        sets = [("fixtures", fixtures), ("compactsize", set_compactsize())]
        sets = [(name, [r for r in reqs if r["op"] == "compactsize.read"]) for name, reqs in sets]
        print("CompactSize-only: compiled Rust, oracle and Core (reader only, no Rust encoder)")
    elif args.mainnet_blocks:
        try:
            sets = (mainnet_range_sets(args.mainnet_blocks) + mainnet_body_sets(args.mainnet_blocks) +
                    mainnet_validate_sets(args.mainnet_blocks))
            excluded = []
        except BlockAssets as e:
            print(f"FAIL BLOCK_ASSETS {e}. Run python3 -I scripts/fetch_release_blocks.py first.")
            return 1
        print(f"Mainnet block ranges only: block.check, block.contextual_check_body and block.validate on the fixtures under {args.mainnet_blocks}")
    else:
        sets, excluded = request_sets(quick_wanted if args.quick else None)
    if args.quick:
        # The first few seeded sequence and contextual mutations have no fixture expectation, so
        # the self-test can reach the Lean and Core cross-comparison without streaming all of them.
        # A sampled targeted set keeps its name, because the reached-opcode check selects by name.
        sampled = (f"header sequence mutations seed {SEQUENCE_SEED}", f"contextual mutations seed {CONTEXT_SEED}")
        sets = ([(name, reqs) for name, reqs in sets if name in QUICK_SETS] +
                [(f"{name} sample", reqs[:QUICK_SAMPLE]) for name, reqs in sets if name in sampled] +
                [(name, reqs[:QUICK_SAMPLE]) for name, reqs in sets if name.startswith("Script targeted ")])
    print(f"fixtures left out: {len(excluded)}")
    for e in excluded:
        print(f"  {e}")

    requests = []
    owner = []
    for name, reqs in sets:
        for r in reqs:
            requests.append({**r, "id": f"c{len(requests)}"})
            owner.append(name)
    if third:
        third.workload["requests"] = len(requests)
    try:
        ours = run_oracle(args.oracle, requests, args.timeout, bool(args.mainnet_blocks))
        # The harness gets no block that the oracle found outside the int64 range (design record 0010, section 3).
        sent = [harness_request(r, a) for r, a in zip(requests, ours)]
        core = run_stream(args.harness, sent, args.timeout)
        # The legacy CompactSize mode runs its adapter here, so a failed run ends as it did before
        # the third-program mode, with its old message and no totals.
        rust = run_stream(args.rust_compactsize, sent, args.timeout, third.args) if args.rust_compactsize else None
    except RunError as e:
        print(f"FAIL {e.code} {e}")
        return 1
    legacy = bool(args.rust_compactsize)
    judgements, third_answers = {}, {}
    if third:
        # The third program runs after the references, on the requests that the harness got.
        judgements, third_answers = stream_third(third, requests, owner, sent, ours, core, args.timeout, legacy, rust)

    per_set = {name: [len(reqs), 0] for name, reqs in sets}
    outcomes = {name: {} for name, _ in sets}
    unsupported = {name: {} for name, _ in sets}
    refused = {name: 0 for name, _ in sets}
    agreements = {name: 0 for name, _ in sets}
    reached = {name: 0 for name, _ in sets}
    sanity_expected = next((len(reqs) for name, reqs in sets if name == "Script tx spends accept transaction"), None)
    sanity_checks = 0
    sanity_failures = 0
    reported = 0
    for i, (req, name, a, b) in enumerate(zip(requests, owner, ours, core)):
        if harness_refused(req):
            result = compare_refused(req, a, b)
            refused[name] += 1
        else:
            kind = outcome(b)
            if req["op"] in ("script.eval", "script.verify_legacy") and a.get("ok", {}).get("result") == "unsupported":
                label = a["ok"].get("reason", "malformed") + " -> Core " + kind
                unsupported[name][label] = unsupported[name].get(label, 0) + 1
            outcomes[name][kind] = outcomes[name].get(kind, 0) + 1
            result = compare(req, a, b)
            if name == "Script tx spends accept transaction":
                sanity_checks += 1
                if b.get("ok") != {"result": "accepted", "script_error": "OK"}:
                    sanity_failures += 1
                    result = ("TX_VALID_CORE", "Core transaction checker must accept every tx_valid input")
            if third and not third_program.is_unsupported(a):
                third.coverage.baseline(req["op"], "stream", result is None)
        if name.startswith("Script targeted "):
            if outcome(b) in {"accepted:OK", "rejected:NEGATIVE_LOCKTIME", "rejected:UNSATISFIED_LOCKTIME"}:
                reached[name] += 1
            else:
                result = ("TARGETED_OPCODE", "Core outcome does not establish that the target opcode was reached")
        if result is None and legacy and i in judgements:
            # The legacy CompactSize mode counts a disagreement of the adapter in its set and total,
            # with the message of the old comparison against the oracle.
            if judgements[i].failure:
                result = (compare(req, a, third_answers[i], "rust") if i in third_answers else None) \
                    or judgements[i].failure
        if result is None:
            if not harness_refused(req) and a.get("ok", {}).get("result") != "unsupported":
                agreements[name] += 1
            continue
        per_set[name][1] += 1
        failures.append(result[0])
        if reported < MAX_REPORTS:
            reported += 1
            code, message = result
            print(f"FAIL {code} [{name}] {message}")
            print(f"  request: {json.dumps(req)[:400]}")
            print(f"  oracle:  {json.dumps(a)[:400]}")
            print(f"  core:    {json.dumps(b)[:400]}")
            if legacy and i in judgements:
                print(f"  rust:    {json.dumps(third_answers.get(i))[:400]}")
    if sanity_expected is not None and sanity_checks != sanity_expected:
        failures.append("TX_VALID_CORE_COUNT")
        print(f"FAIL TX_VALID_CORE_COUNT {sanity_checks} acceptance checks, expected {sanity_expected}")
    for name, (total, bad) in per_set.items():
        skipped = sum(unsupported[name].values())
        print(f"{name}: {total} requests, {total - skipped - refused[name]} compared, {skipped} unsupported, {refused[name]} harness-refused, {bad} disagreements")
        print(f"  agreement: {agreements[name]}")
        if name.startswith("Script targeted "):
            print(f"  reached {name.split()[2]}: {reached[name]}")
        for label, count in sorted(unsupported[name].items()):
            print(f"  unsupported {label}: {count}")
        print("  Core's outcomes: " + ", ".join(f"{k} {v}" for k, v in sorted(outcomes[name].items())))
    if not args.rust_compactsize and not args.mainnet_blocks:
        print(f"tx_valid Core acceptance requirements: {sanity_checks} checked, {sanity_failures} failed")
    subsidy = [(a, b) for req, a, b in zip(requests, ours, core) if req["op"] == "block.subsidy"]
    if subsidy:
        # The random subsidy follows Boost's algorithm, so the report names the harness's Boost release.
        versions = sorted({str(b.get("ok", {}).get("boost_version")) for _, b in subsidy})
        redraws = [r for a, _ in subsidy for r in a.get("ok", {}).get("redraws", []) if isinstance(r, int)]
        print(f"block.subsidy: {sum(len(a.get('ok', {}).get('subsidies', [])) for a, _ in subsidy)} cases, "
              f"harness Boost {', '.join(versions)}, {sum(1 for r in redraws if r)} cases with a redraw, "
              f"largest number of redraws {max(redraws, default=0)}")
    if not args.rust_compactsize:
        # Design record 0010, section 4, lists the reject reasons that a request can reach.
        # A full run fails when Core returned one of them for no request.
        reached = reasons_reached(requests, core)
        for op in sorted(op for op in reached if reached[op]):
            print(f"{op}: {sum(reached[op].values())} requests, Core's results: " +
                  ", ".join(f"{name} {count}" for name, count in sorted(reached[op].items())))
        body_reached = body_reasons_reached(requests, core)
        if body_reached:
            print("block.contextual_check_body: " + ", ".join(f"{name} {count}"
                  for name, count in sorted(body_reached.items())))
        validate_reached = validate_reasons_reached(requests, core)
        if validate_reached:
            print("block.validate block records: " + ", ".join(f"{name} {count}"
                  for name, count in sorted(validate_reached.items())))
        if not args.quick and not args.mainnet_blocks:
            for missing in validate_reasons_missing(validate_reached):
                failures.append("REASON_NOT_REACHED")
                print(f"FAIL REASON_NOT_REACHED Core returned {missing} for no block")
            for missing in reasons_missing(reached):
                failures.append("REASON_NOT_REACHED")
                print(f"FAIL REASON_NOT_REACHED Core returned {missing} for no request")
            for missing in body_reasons_missing(body_reached):
                failures.append("REASON_NOT_REACHED")
                print(f"FAIL REASON_NOT_REACHED Core returned {missing} for no request")
    if args.mainnet_blocks:
        failures.extend(check_issuance(requests, ours, args.oracle, args.harness, args.timeout, third))
        failures.extend(check_operation_counts(requests, {**mainnet_range_counts(), **mainnet_body_counts(),
                                                          **mainnet_validate_counts()},
                                               "tests/block/mainnet-blocks/release.json"))
    elif args.quick and not args.rust_compactsize:
        failures.extend(compare_compositions(args.oracle, args.harness, args.timeout, QUICK_COMPOSITIONS, third))
    elif not args.rust_compactsize:
        failures.extend(compare_adapter_limits(args.oracle, args.harness, args.timeout, third))
        failures.extend(compare_compositions(args.oracle, args.harness, args.timeout, third=third))
        failures.extend(check_operation_counts(requests))
    print(f"total: {len(requests)} stream requests, {len(failures)} failures")
    return len(failures)


if __name__ == "__main__":
    sys.exit(main())
