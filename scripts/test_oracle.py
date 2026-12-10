"""Tests of the oracle, `dogelib-oracle`, through its standard input and output.

Usage: python3 -I scripts/test_oracle.py <path to dogelib-oracle>

`scripts/test_oracle.sh` builds the oracle and runs this file. It checks five things:

1. Each request of `tests/oracle/requests.jsonl` gets the response on the same line of
   `tests/oracle/expected.jsonl`. Two parts of a response are not compared exactly:
   - an `error` of kind `request` is compared by its kind only, because its message is free text;
   - an expected `preimage_hex` of `"*"` requires a preimage whose double SHA-256 is `digest_hex`.
2. Every record of Core's `sighash.json` gets Core's digest from `sighash.legacy`.
3. Every base-mode record of Core's `tx_valid.json` and `tx_invalid.json` gets its own bytes back
   from `tx.decode_base`, and a transaction ID equal to the double SHA-256 that `hashlib` computes.
4. Every transaction corpus record passes both witness operations. Its stacks and base bytes follow
   D4's field layout. Its witness serialization and both hashes agree with those bytes and `hashlib`.
5. The process answers each line before it reads the next, keeps going after a malformed line,
   skips blank lines, and answers a final line that has no newline.

The expected values come from Core's files, Core's source and `hashlib`, never from the oracle.
`tests/oracle/README.md` gives the source of each fixture.
"""

import hashlib
import json
import pathlib
import subprocess
import sys
import threading

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from oracle_hash_block import header_fixtures, merkle_fixtures, hash_fixtures, sha1_fixtures
from oracle_merkle_branch import branch_fixtures, branch_mutations
from oracle_partial_merkle_tree import pmt_fixtures, pmt_mutations, pmt_request_errors

from oracle_script import adapter_limit_cases
from oracle_header_pow import fixture_cases, header_pow_sets, CODES, key, EXPECTATIONS

TIMEOUT = 10


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def run_batch(oracle: str, lines: list[str]) -> list[dict]:
    """The responses to `lines`, sent in one batch."""
    out = subprocess.run([oracle], input="\n".join(lines) + "\n", capture_output=True, text=True,
                         check=True, timeout=600).stdout
    return [json.loads(line) for line in out.splitlines()]


def run_requests(oracle: str, name: str, requests: list[dict]) -> list[dict] | None:
    """The responses to `requests`, or `None` after a report when they are not one per request with each `id` in order."""
    got = run_batch(oracle, [json.dumps(r) for r in requests])
    if len(got) != len(requests):
        print(f"FAIL {name}: {len(got)} responses to {len(requests)} requests")
        return None
    for line, (req, resp) in enumerate(zip(requests, got), start=1):
        if resp.get("id") != req["id"]:
            print(f"FAIL {name}: response {line} has id {resp.get('id')!r}, expected {req['id']!r}")
            return None
    return got


def matches(got, want) -> bool:
    """Whether a response matches its expected value, with the two exceptions of item 1."""
    if isinstance(want, dict) and isinstance(got, dict):
        if want.get("kind") == "request" and set(want) == {"kind"}:
            return got.get("kind") == "request" and set(got) == {"kind", "message"}
        if want.get("preimage_hex") == "*":
            pre = got.get("preimage_hex")
            if not isinstance(pre, str) or sha256d(bytes.fromhex(pre)).hex() != got.get("digest_hex"):
                return False
            got = {k: v for k, v in got.items() if k != "preimage_hex"}
            want = {k: v for k, v in want.items() if k != "preimage_hex"}
        return set(got) == set(want) and all(matches(got[k], want[k]) for k in want)
    if isinstance(want, list) and isinstance(got, list):
        return len(got) == len(want) and all(matches(g, w) for g, w in zip(got, want))
    return type(got) is type(want) and got == want


def check_fixtures(oracle: str) -> int:
    requests = (ROOT / "tests/oracle/requests.jsonl").read_text().splitlines()
    expected = [json.loads(line) for line in (ROOT / "tests/oracle/expected.jsonl").read_text().splitlines()]
    got = run_batch(oracle, requests)
    failures = 0
    if len(got) != len(expected):
        print(f"FAIL fixtures: {len(got)} responses to {len(expected)} requests")
        return 1
    for line, (g, e) in enumerate(zip(got, expected), start=1):
        if not matches(g, e):
            failures += 1
            print(f"FAIL fixture line {line}: got {json.dumps(g)}, expected {json.dumps(e)}")
    print(f"fixtures: {len(expected)} records, {failures} failures")
    return failures


def check_partial_merkle_tree(oracle: str) -> int:
    """Design record 0015, stage 7: each fixture and mutation of the partial Merkle tree gives the response that
    scripts/oracle_partial_merkle_tree.py derives without the oracle, the Lean-only diagnostic included."""
    failures = 0
    for name, cases in (("partial Merkle tree fixtures", pmt_fixtures()),
                        ("partial Merkle tree mutations", pmt_mutations()),
                        ("partial Merkle tree builder domain", pmt_request_errors())):
        requests = [{**req, "id": i} for i, (req, _) in enumerate(cases)]
        responses = run_requests(oracle, name, requests)
        if responses is None:
            failures += 1
            continue
        bad = 0
        for i, (response, (_, expected)) in enumerate(zip(responses, cases)):
            if response != {"id": i, **expected}:
                print(f"FAIL {name} {i}: {json.dumps(response)[:300]}, expected {json.dumps(expected)[:300]}")
                bad += 1
        print(f"{name}: {len(cases)} records, {bad} failures")
        failures += bad
    return failures


def check_sighash_corpus(oracle: str) -> int:
    records = json.loads((ROOT / "tests/transaction/sighash/sighash.json").read_text())
    records = [r for r in records if len(r) == 5]
    requests = [{"id": i, "op": "sighash.legacy", "tx_hex": tx, "script_code_hex": code,
                 "input_index": n, "hash_type": h}
                for i, (tx, code, n, h, _) in enumerate(records)]
    responses = run_requests(oracle, "sighash.json", requests)
    if responses is None:
        return 1
    failures = 0
    for (*_, digest), resp in zip(records, responses):
        if resp.get("ok", {}).get("digest_display") != digest:
            failures += 1
            print(f"FAIL sighash.json record {resp.get('id')}: {json.dumps(resp)[:200]}")
    print(f"sighash.json: {len(records)} records, {failures} failures")
    return failures


def check_tx_corpus(oracle: str) -> int:
    failures = 0
    for name in ("tx_valid.json", "tx_invalid.json"):
        records = json.loads((ROOT / "tests/transaction/corpus" / name).read_text())
        # Base mode: the byte after the version is not the zero marker of the extended format (issue #22).
        txs = [r[1] for r in records if len(r) == 3 and r[1][8:10] != "00"]
        requests = [{"id": i, "op": "tx.decode_base", "bytes_hex": tx} for i, tx in enumerate(txs)]
        responses = run_requests(oracle, name, requests)
        if responses is None:
            failures += 1
            continue
        bad = 0
        for tx, resp in zip(txs, responses):
            ok = resp.get("ok", {})
            txid = sha256d(bytes.fromhex(tx))
            if (ok.get("serialized_hex") != tx.lower() or ok.get("txid_hex") != txid.hex()
                    or ok.get("txid_display") != txid[::-1].hex()):
                bad += 1
                print(f"FAIL {name} base record {resp.get('id')}: {json.dumps(resp)[:200]}")
        print(f"{name}: {len(txs)} base-mode records, {bad} failures")
        failures += bad
    return failures


def witness_corpus_fields(raw: bytes) -> tuple[bytes, list[list[str]]]:
    """Separate base bytes and stacks in a known corpus record, by D4's field layout."""
    def count(pos):
        first = raw[pos]
        size = {253: 2, 254: 4, 255: 8}.get(first, 0)
        return ((int.from_bytes(raw[pos + 1:pos + 1 + size], "little"), pos + 1 + size)
                if size else (first, pos + 1))

    extended = raw[4] == 0
    if extended:
        assert raw[5] == 1, "corpus witness records must use flag 01"
    start = 6 if extended else 4
    inputs, pos = count(start)
    for _ in range(inputs):
        length, pos = count(pos + 36)
        pos += length + 4
    outputs, pos = count(pos)
    for _ in range(outputs):
        length, pos = count(pos + 8)
        pos += length
    end = pos
    stacks = []
    for _ in range(inputs):
        stack = []
        if extended:
            items, pos = count(pos)
            for _ in range(items):
                length, pos = count(pos)
                stack.append(raw[pos:pos + length].hex())
                pos += length
        stacks.append(stack)
    if pos + 4 != len(raw):
        raise ValueError("corpus record does not match D4's layout")
    return raw[:4] + raw[start:end] + raw[pos:], stacks


def check_witness_corpus(oracle: str) -> int:
    """Check both witness operations against corpus bytes and Python's hashlib."""
    failures = 0
    for name in ("tx_valid.json", "tx_invalid.json"):
        records = json.loads((ROOT / "tests/transaction/corpus" / name).read_text())
        txs = [bytes.fromhex(r[1]) for r in records if len(r) == 3]
        requests = [{"id": f"{i}-{op}", "op": op, "bytes_hex": tx.hex()}
                    for i, tx in enumerate(txs) for op in ("tx.read_witness", "tx.decode_witness")]
        responses = run_requests(oracle, name + " witness", requests)
        if responses is None:
            failures += 1
            continue
        bad = 0
        for req, resp in zip(requests, responses):
            raw = bytes.fromhex(req["bytes_hex"])
            base, stacks = witness_corpus_fields(raw)
            has_witness = any(stacks)
            encoded = raw if has_witness else base
            txid, wtxid = sha256d(base), sha256d(encoded)
            expected = {"serialized_hex": encoded.hex(), "witnesses": stacks, "has_witness": has_witness,
                        "txid_hex": txid.hex(), "txid_display": txid[::-1].hex(),
                        "wtxid_hex": wtxid.hex(), "wtxid_display": wtxid[::-1].hex()}
            if req["op"] == "tx.read_witness":
                expected.update(consumed=len(raw), rest_hex="")
            ok = resp.get("ok", {})
            if not all(matches(ok.get(k), v) for k, v in expected.items()):
                bad += 1
                print(f"FAIL {name} witness record {req['id']}: {json.dumps(resp)[:200]}")
        print(f"{name}: {len(txs)} records through both witness operations, {bad} failures")
        failures += bad
    return failures


def check_hash_block_fixtures(oracle: str) -> int:
    failures = 0
    for name, cases in (("header fixtures", header_fixtures()), ("Merkle fixtures", merkle_fixtures()),
                        ("Merkle branch fixtures", branch_fixtures()), ("Merkle branch mutations", branch_mutations()),
                        ("hash fixtures", hash_fixtures()), ("SHA-1 fixtures", sha1_fixtures())):
        requests = [{**req, "id": i} for i, (req, _) in enumerate(cases)]
        responses = run_requests(oracle, name, requests)
        if responses is None:
            failures += 1
            continue
        bad = 0
        for i, (response, (_, expected)) in enumerate(zip(responses, cases)):
            if not matches(response, {"id": i, "ok": expected}):
                print(f"FAIL {name} {i}: {response!r}, expected {expected!r}")
                bad += 1
        print(f"{name}: {len(cases)} records, {bad} failures")
        failures += bad
    return failures


def check_script_adapter_limits(oracle: str) -> int:
    failures = 0
    cases = adapter_limit_cases()
    for i, (request, expected) in enumerate(cases):
        got = run_batch(oracle, [json.dumps({**request, "id": i})])
        if got != [{"id": i, **expected}]:
            print(f"FAIL Script adapter resource boundary {i}")
            failures += 1
    print(f"Script adapter resource limits: {len(cases)} cases, {failures} failures")
    return failures


def check_process(oracle: str) -> int:
    """Item 5: line-by-line answers from a process whose input stays open."""
    proc = subprocess.Popen([oracle], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    failures = 0

    def read_line() -> dict | None:
        result: list[str] = []
        reader = threading.Thread(target=lambda: result.append(proc.stdout.readline()), daemon=True)
        reader.start()
        reader.join(TIMEOUT)
        return json.loads(result[0]) if result and result[0] else None

    def expect(step: str, send: str, check) -> None:
        nonlocal failures
        proc.stdin.write(send)
        proc.stdin.flush()
        resp = read_line()
        if resp is None or not check(resp):
            failures += 1
            print(f"FAIL process, {step}: {resp}")

    expect("one request, input open", '{"id":1,"op":"oracle.version"}\n',
           lambda r: r == {"id": 1, "ok": {"format": "dogelib-oracle/1"}})
    expect("malformed line", '{"id":2,\n', lambda r: r["id"] is None and r["error"]["kind"] == "request")
    # Lean core's JSON parser rejects a repeated key, at the top level and in a nested object (docs/oracle.md).
    for step, line in (("repeated key", '{"id":3,"op":"oracle.version","op":"oracle.version"}\n'),
                       ("repeated nested key", '{"id":{"k":1,"k":2},"op":"oracle.version"}\n')):
        expect(step, line, lambda r: r["id"] is None and r["error"]["kind"] == "request"
               and r["error"]["message"].startswith("invalid JSON"))
    expect("blank lines, then a request", '\n  \n{"id":"three","op":"oracle.version"}\n',
           lambda r: r == {"id": "three", "ok": {"format": "dogelib-oracle/1"}})
    proc.stdin.write('{"id":null,"op":"oracle.version"}')
    proc.stdin.close()
    resp = read_line()
    if resp != {"id": None, "ok": {"format": "dogelib-oracle/1"}}:
        failures += 1
        print(f"FAIL process, final line without newline: {resp}")
    if proc.wait(TIMEOUT) != 0 or proc.stdout.read() != "":
        failures += 1
        print("FAIL process: exit status or output after the last response")
    version = subprocess.run([oracle, "--version"], capture_output=True, text=True, timeout=TIMEOUT)
    if version.returncode != 0 or json.loads(version.stdout) != {"format": "dogelib-oracle/1"}:
        failures += 1
        print(f"FAIL --version: {version.stdout!r}")
    print(f"process: {failures} failures")
    return failures


def check_header_pow(oracle):
    """Check independently committed digests/verdicts and strict argument boundaries."""
    cases = fixture_cases()
    header_pow_sets()  # Register independently stated activation-boundary expectations.
    for name, requests in header_pow_sets():
        if name == "header version boundaries":
            cases += [(r, EXPECTATIONS[key(r)]) for r in requests]
    failures = 0
    requests = [{**r, "id": f"header-pow-{i}"} for i, (r, _) in enumerate(cases)]
    responses = run_requests(oracle, "header PoW fixtures", requests)
    if responses is None:
        return 1
    for request, (_, expected), response in zip(requests, cases, responses):
        ok = dict(response.get("ok", {}))
        if request["op"] in ("auxpow.check", "block.check_pow", "block.check_version"):
            if "diagnostic" not in ok:
                failures += 1
            ok.pop("diagnostic", None)
        if not matches(ok, expected):
            print(f"FAIL header PoW fixture {request['id']}: {response}")
            failures += 1
    bad = [{"op": "scrypt.hash", "bytes_hex": "00" * n} for n in (0, 79, 81)]
    base = {"op": "block.header.read", "mode": "base", "bytes_hex": ""}
    bad += [{**base, "mode": "unknown"}, {**base, "extra": 1}]
    bad += [{"op": "block.check_version", "bytes_hex": "00" * n, "network": "mainnet", "selection_height": 0} for n in (79, 81)]
    split = {"op": "block.check_pow", "bytes_hex": "00" * 80, "payload_hex": None,
             "mode": "allow_witness", "network": "regtest", "selection_height": 0}
    bad += [{**split, "bytes_hex": "00" * n} for n in (79, 81)]
    bad += [{**split, "payload_hex": True}, {**split, "selection_height": -1},
            {**split, "selection_height": 2147483648}]
    for response in run_batch(oracle, [json.dumps(r) for r in bad]):
        if response.get("error", {}).get("kind") != "request":
            failures += 1
    print(f"header PoW fixtures: {len(cases)} expectations, {len(bad)} request errors, {failures} failures")
    return failures


def check_contextual(oracle):
    from oracle_contextual import contextual_sets, EXPECTATIONS, key, change
    contextual_sets()
    requests = []
    expected = []
    for stream, cases in contextual_sets()[:2]:
        for req in cases:
            requests.append({**req, "id": len(requests)})
            expected.append({"ok": EXPECTATIONS[key(req)]})
    sample = requests[0]
    for req, error in [
        (change(sample, known_checkpoints=[1]), {"kind":"request"}),
        (change(sample, known_checkpoints=[1], checkpoints_enabled=False), {"kind":"request"}),
        (change(sample, adjusted_time=2**63-7200), {"kind":"request"}),
        (change(sample, adjusted_time=-2**63-1), {"kind":"request"}),
        (change(sample, bytes_hex="00"), {"kind":"request"}),
        (change(sample, chain=[]), {"kind":"work_view","reason":"empty_view"}),
        (change(sample, chain=[dict(height=100,time=0,bits=0)]), {"kind":"work_view","reason":"short_view"}),
        (change(sample, chain=[dict(height=2,time=0,bits=0),dict(height=0,time=0,bits=0)]),
         {"kind":"work_view","reason":"inconsistent_heights"}),
    ]:
        requests.append({**req,"id":len(requests)})
        expected.append({"error":error})
    got = run_requests(oracle, "contextual", requests)
    if got is None:
        return 1
    failures = 0
    for req, response, want in zip(requests, got, expected):
        response = {k:v for k,v in response.items() if k != "id"}
        if "ok" in response:
            response["ok"].pop("diagnostic", None)
        if not matches(response, want):
            failures += 1
            print(f"FAIL contextual {req['id']}: {response} != {want}")
    print(f"contextual oracle: {len(requests)} cases, {failures} failures")
    return failures


def check_header_sequences(oracle):
    from oracle_header_sequence import sequence_sets, EXPECTATIONS, key, digest
    sequence_sets()
    requests = [r for _, cases in sequence_sets()[:3] for r in cases]
    expected = [EXPECTATIONS[key(r)] for r in requests]
    import copy
    sample = requests[0]
    for field, value in [('index', sample['index'] * 2),
                         ('failed_blocks', ['00' * 32]), ('headers', ['00']),
                         ('adjusted_time', 2**63-7200), ('adjusted_time', -2**63-1),
                         ('headers', [''] * 4097),
                         ('headers', ['00' * 1048577]), ('headers', ['00' * 1048576] * 17)]:
        req = copy.deepcopy(sample)
        req[field] = value
        requests.append(req)
        expected.append({'error': {'kind': 'read', 'reason': 'truncated'}} if field == 'headers' and value == ['00'] else {'error': {'kind': 'request'}})
    # Exceed each state-array cap with an otherwise well-formed index and list.
    req = copy.deepcopy(sample)
    req['index'][0]['failed_valid'] = True
    req['failed_blocks'] = [digest(req['index'][0]['header_hex'])] * 4097
    requests.append(req); expected.append({'error': {'kind': 'request'}})
    req = copy.deepcopy(sample)
    base = bytes.fromhex(req['index'][0]['header_hex'])
    req['index'] = [dict(req['index'][0], header_hex=(base[:76] + n.to_bytes(4, 'little')).hex(),
                         height=1, anchor=True) for n in range(4097)]
    assert len({digest(e['header_hex']) for e in req['index']}) == 4097
    req['headers'] = []
    requests.append(req); expected.append({'error': {'kind': 'request'}})
    for field, value in [('height', 2147483647), ('chain_work', '00'), ('unknown', False),
                         ('height', 1), ('failed_valid', 'true')]:
        req = copy.deepcopy(sample); req['index'][0][field] = value
        # Height 1 is an anchor only when explicitly requested, so this link is missing.
        requests.append(req); expected.append({'error': {'kind': 'request'}})
    requests = [{**r, 'id': i} for i, r in enumerate(requests)]
    got = run_requests(oracle, 'header sequence', requests)
    if got is None: return 1
    failures = 0
    for req, response, want in zip(requests, got, expected):
        if 'error' in want:
            actual = response.get('error', {})
            ok = all(actual.get(k) == v for k, v in want['error'].items())
        else:
            actual = dict(response.get('ok', {}))
            diagnostic = actual.pop('diagnostic', False)
            ok = (diagnostic is None or isinstance(diagnostic, str)) and actual == want
        if not ok:
            print(f"FAIL header sequence {req['id']}: {response} != {want}")
            failures += 1
    print(f'header sequence oracle: {len(requests)} cases, {failures} failures')
    return failures


def check_subsidy(oracle):
    """The fixed schedule, Core's recorded random subsidies, and the argument rules of block.subsidy."""
    from oracle_subsidy import schedule_request, core_values_request, case, request, MAX_CASES
    schedule, schedule_expected = schedule_request()
    values, values_expected = core_values_request()
    zero = bytes(32)
    requests = [schedule, values, request([])]
    expected = [{"ok": {"subsidies": schedule_expected}}, {"ok": {"subsidies": values_expected}},
                {"ok": {"subsidies": []}}]
    for bad in [
        {"op": "block.subsidy"},
        {"op": "block.subsidy", "cases": {}},
        {"op": "block.subsidy", "cases": [1]},
        {"op": "block.subsidy", "cases": [], "network": "mainnet"},
        request([{"height": 1}]),
        request([{"prev_hash_hex": zero.hex()}]),
        request([{**case(1, zero), "fuel": 1}]),
        request([case(-1, zero)]),
        request([case(2147483648, zero)]),
        request([{"height": 1.5, "prev_hash_hex": zero.hex()}]),
        request([case(1, bytes(31))]),
        request([case(1, bytes(33))]),
        request([case(600000, zero)] * (MAX_CASES + 1)),
    ]:
        requests.append(bad)
        expected.append({"error": {"kind": "request"}})
    # The largest batch, and the largest height.
    requests.append(request([case(2147483647, zero)] * MAX_CASES))
    expected.append({"ok": {"subsidies": ["1000000000000"] * MAX_CASES}})
    got = run_requests(oracle, "subsidy", [{**req, "id": i} for i, req in enumerate(requests)])
    if got is None:
        return 1
    failures = 0
    for i, (response, want) in enumerate(zip(got, expected)):
        response = {k: v for k, v in response.items() if k != "id"}
        if "ok" in response:
            # `redraws` is a Lean diagnostic with no independent expectation. Only its form is checked.
            redraws = response["ok"].pop("redraws", None)
            heights = [entry["height"] for entry in requests[i]["cases"]]
            if (not isinstance(redraws, list) or len(redraws) != len(heights) or
                    any((r is None) != (h >= 145000) or (r is not None and (type(r) is not int or r < 0))
                        for r, h in zip(redraws, heights))):
                failures += 1
                print(f"FAIL subsidy {i}: malformed redraws")
        if not matches(response, want):
            failures += 1
            print(f"FAIL subsidy {i}: {json.dumps(response)[:300]} != {json.dumps(want)[:300]}")
    print(f"subsidy oracle: {len(requests)} requests, {failures} failures")
    return failures


def check_block_check(oracle):
    """The known answers and the argument rules of tx.check and block.check.

    Every expected verdict is in scripts/oracle_block_check.py, beside the lines of Core's
    text that fix it. It is a reject reason of CheckTransaction or CheckBlock
    (src/validation.cpp, lines 527 to 574 and 2927 to 3000), or none.
    The expected signature operation counts follow GetSigOpCount (src/script/script.cpp, lines 156 to 177).
    The expected sizes are lengths of the request bytes, and the expected hashes come from hashlib.
    The score, the code and the corruption flag of each reason are in TX_REASONS and BLOCK_REASONS.
    `diagnostic` is a Lean value with no independent expectation. Only its form is checked."""
    from oracle_block_check import block_check_sets, tx_request, block_request, genesis_block, EXPECTATIONS, key, malformed, unexpected
    requests = [req for _, reqs in block_check_sets() for req in reqs if key(req) in EXPECTATIONS]
    known = len(requests)
    genesis = genesis_block()
    tx, block = tx_request(genesis[81:]), block_request(genesis)
    # Each operation takes exactly its own arguments: two modes, Boolean flags and whole bytes in hexadecimal.
    for bad in [
        {"op": "tx.check"},
        {k: v for k, v in tx.items() if k != "mode"},
        {k: v for k, v in tx.items() if k != "check_duplicate_inputs"},
        {k: v for k, v in tx.items() if k != "tx_hex"},
        {**tx, "check_pow": False},
        {**tx, "mode": "witness"},
        {**tx, "mode": 0},
        {**tx, "check_duplicate_inputs": 1},
        {**tx, "check_duplicate_inputs": "true"},
        {**tx, "check_duplicate_inputs": None},
        {**tx, "tx_hex": tx["tx_hex"][:-1]},
        {**tx, "tx_hex": "zz"},
        {**tx, "tx_hex": 1},
        {"op": "block.check"},
        {k: v for k, v in block.items() if k != "mode"},
        {k: v for k, v in block.items() if k != "check_pow"},
        {k: v for k, v in block.items() if k != "check_merkle_root"},
        {k: v for k, v in block.items() if k != "block_hex"},
        {**block, "network": "mainnet"},
        {**block, "mode": "allow-witness"},
        {**block, "check_pow": 0},
        {**block, "check_merkle_root": "false"},
        {**block, "block_hex": block["block_hex"][:-1]},
        {**block, "block_hex": "0g"},
        {**block, "block_hex": []},
    ]:
        requests.append(bad)
    got = run_requests(oracle, "block check", [{**req, "id": i} for i, req in enumerate(requests)])
    if got is None:
        return 1
    failures = 0
    for i, (req, response) in enumerate(zip(requests, got)):
        if i >= known:
            fault = None if matches({k: v for k, v in response.items() if k != "id"}, {"error": {"kind": "request"}}) else "expected a request error"
        else:
            fault = malformed(req, response["ok"], True) if "ok" in response else None
            fault = fault or unexpected(response, EXPECTATIONS[key(req)])
        if fault:
            failures += 1
            print(f"FAIL block check {i}: {fault}: {json.dumps(req)[:200]} -> {json.dumps(response)[:300]}")
    print(f"block check oracle: {known} known answers and {len(requests) - known} argument cases, {failures} failures")
    return failures


def check_contextual_body(oracle):
    """The expected verdicts and argument rules of block.contextual_check_body.

    Every expected verdict is in scripts/oracle_contextual_body.py, beside the lines of Core's
    text that fix it (src/validation.cpp, lines 3121 to 3203). It is a reject reason of
    ContextualCheckBlock, or none. The score and the code of each reason are in BODY_REASONS."""
    from oracle_contextual_body import contextual_body_sets, body_request, EXPECTATIONS, key, malformed
    from oracle_block_check import genesis_block
    requests = [req for _, reqs in contextual_body_sets() for req in reqs if key(req) in EXPECTATIONS]
    known = len(requests)
    example = body_request(genesis_block(), [])
    for bad in [
        {"op": "block.contextual_check_body"},
        {k: v for k, v in example.items() if k != "mode"},
        {k: v for k, v in example.items() if k != "chain"},
        {k: v for k, v in example.items() if k != "block_hex"},
        {**example, "mode": "witness"},
        {**example, "chain": "x"},
        {**example, "block_hex": example["block_hex"][:-1]},
        {**example, "block_hex": "zz"},
    ]:
        requests.append(bad)
    got = run_requests(oracle, "contextual body", [{**req, "id": i} for i, req in enumerate(requests)])
    if got is None:
        return 1
    failures = 0
    for i, (req, response) in enumerate(zip(requests, got)):
        if i >= known:
            fault = None if matches({k: v for k, v in response.items() if k != "id"}, {"error": {"kind": "request"}}) else "expected a request error"
        elif "ok" not in response:
            fault = f"expected a verdict, got {json.dumps(response)[:200]}"
        else:
            ok = response["ok"]
            fault = malformed(ok, True)
            if not fault:
                expected = EXPECTATIONS[key(req)]
                got_verdict = None if ok["valid"] else ok["reject_reason"]
                fault = None if got_verdict == expected else f"expected {expected!r}, got {got_verdict!r}"
        if fault:
            failures += 1
            print(f"FAIL contextual body {i}: {fault}")
    print(f"contextual body oracle: {known} known answers and {len(requests) - known} argument cases, {failures} failures")
    return failures


def check_block_validate(oracle):
    """The expected block records, digests and argument rules of block.validate.

    Every expectation is in scripts/oracle_block_validate.py: the reject reason of each block from
    Core's text (src/validation.cpp, lines 1415 to 1518 and 1783 to 2009), and each digest from a
    separate model of the coin set that follows the definition in docs/oracle.md."""
    from oracle_block_validate import (block_validate_sets, request, EXPECTATIONS, key, malformed, unexpected,
                                       Base, Coins, coin_id, TRUE, OP_RETURN)
    from oracle_block_check import genesis_block
    requests = [req for _, reqs in block_validate_sets() for req in reqs]
    known = len(requests)
    example = request([genesis_block()])
    base = Base(1034384)
    above = base.request([base.block([base.coinbase()])])

    def with_coins(*entries):
        return {**example, "coins": list(entries)}

    entry = {"txid_hex": coin_id(1).hex(), "coinbase": False, "height": 5,
             "outputs": [{"n": 0, "value": "1", "script_hex": TRUE.hex()}]}
    for bad in [
        {"op": "block.validate"},
        *({k: v for k, v in example.items() if k != field} for field in example if field != "op"),
        {**example, "mode": "witness"},
        {**example, "check_pow": 1},
        {**example, "adjusted_time": "0"},
        {**example, "chain": "x"},
        {**example, "blocks_hex": "x"},
        {**example, "blocks_hex": ["zz"]},
        {**example, "coins": "x"},
        # The ancestor hash is present exactly when the predecessor is at or above height 1,034,383,
        # and at that height it is the previous hash of the first block.
        {**example, "bip34_ancestor_hex": "00" * 32},
        {**above, "bip34_ancestor_hex": None},
        {**above, "bip34_ancestor_hex": "00" * 32},
        with_coins(entry, entry),
        with_coins({**entry, "outputs": []}),
        with_coins({**entry, "outputs": entry["outputs"] * 2}),
        with_coins({**entry, "outputs": [{**entry["outputs"][0], "value": 1}]}),
        with_coins({**entry, "outputs": [{**entry["outputs"][0], "n": 1048576}]}),
        with_coins({**entry, "outputs": [{**entry["outputs"][0], "script_hex": bytes([OP_RETURN]).hex()}]}),
        with_coins({**entry, "outputs": [{**entry["outputs"][0], "script_hex": (TRUE * 10001).hex()}]}),
        with_coins({**entry, "extra": 1}),
    ]:
        requests.append(bad)
    got = run_requests(oracle, "block validate", [{**req, "id": i} for i, req in enumerate(requests)])
    if got is None:
        return 1
    failures = 0
    for i, (req, response) in enumerate(zip(requests, got)):
        if i >= known:
            fault = None if matches({k: v for k, v in response.items() if k != "id"}, {"error": {"kind": "request"}}) else f"expected a request error, got {json.dumps(response)[:200]}"
        else:
            fault = malformed(req, response["ok"], True) if "ok" in response else None
            fault = fault or unexpected(req, response, EXPECTATIONS[key(req)])
        if fault:
            failures += 1
            print(f"FAIL block validate {i}: {fault}")
    print(f"block validate oracle: {known} known answers and {len(requests) - known} argument cases, {failures} failures")
    return (failures + check_block_validate_file(oracle, requests[:known], got[:known])
            + check_block_validate_snapshot(oracle, requests[:known], got[:known]))


def check_block_validate_file(oracle, requests, responses):
    """`block.validate` with `blocks_file`: the same result as with `blocks_hex`, and the errors of a faulty file.

    Each known answer with one record for each block runs again with its blocks in a file, and the
    `ok` object must be the one that `check_block_validate` checked against its expectation."""
    import tempfile
    from oracle_block_validate import file_twins, file_faults
    failures = 0
    with tempfile.TemporaryDirectory() as directory:
        twins = file_twins(requests, responses, directory)
        faults = file_faults(directory)
        if len(twins) < 30:
            failures += 1
            print(f"FAIL block validate file: only {len(twins)} known answers have a file twin")
        sent = [req for req, _ in twins] + [req for req, _ in faults]
        got = run_requests(oracle, "block validate file", [{**req, "id": i} for i, req in enumerate(sent)])
    if got is None:
        return failures + 1
    for i, (response, (_, ok)) in enumerate(zip(got, twins)):
        if response.get("ok") != ok:
            failures += 1
            print(f"FAIL block validate file twin {i}: the file gives {json.dumps(response)[:300]}")
    for i, (response, (_, error)) in enumerate(zip(got[len(twins):], faults)):
        if not matches({k: v for k, v in response.items() if k != "id"}, {"error": error}):
            failures += 1
            print(f"FAIL block validate file fault {i}: expected {json.dumps(error)}, got {json.dumps(response)[:300]}")
    print(f"block validate file oracle: {len(twins)} file twins and {len(faults)} faulty requests, {failures} failures")
    return failures



def check_block_validate_snapshot(oracle, requests, responses):
    """`block.validate` with `coins_file`: the result of the same request with `coins`, and the errors of a faulty snapshot.

    Each known answer with one record for each block runs again with its coins in a snapshot file
    and its blocks in a file, once on the coins that its blocks name and once with
    `coins_in_memory`. Both must give the `ok` object that `check_block_validate` checked, without
    the digests of the whole set in the block records, and with the digest of the snapshot that
    `Model` computes."""
    import tempfile
    from oracle_block_validate import snapshot_twins, snapshot_faults
    failures = 0
    with tempfile.TemporaryDirectory() as directory:
        twins = snapshot_twins(requests, responses, directory)
        twins += [({**req, "coins_in_memory": True}, ok) for req, ok in twins]
        faults = snapshot_faults(directory)
        if len(twins) < 60:
            failures += 1
            print(f"FAIL block validate snapshot: only {len(twins)} requests have a snapshot twin")
        sent = [req for req, _ in twins] + [req for req, _, _ in faults]
        got = run_requests(oracle, "block validate snapshot", [{**req, "id": i} for i, req in enumerate(sent)])
    if got is None:
        return failures + 1
    for i, (response, (_, ok)) in enumerate(zip(got, twins)):
        if response.get("ok") != ok:
            failures += 1
            print(f"FAIL block validate snapshot twin {i}: the snapshot gives {json.dumps(response)[:300]}")
    for i, (response, (_, error, digest)) in enumerate(zip(got[len(twins):], faults)):
        if error is None:
            good = isinstance(response.get("ok"), dict) and response["ok"].get("start_set_digest_hex") == digest
        else:
            good = matches({k: v for k, v in response.items() if k != "id"}, {"error": error})
        if not good:
            failures += 1
            print(f"FAIL block validate snapshot fault {i}: expected {json.dumps(error)}, got {json.dumps(response)[:300]}")
    print(f"block validate snapshot oracle: {len(twins)} snapshot twins and {len(faults)} changed snapshots or requests, "
          f"{failures} failures")
    return failures


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    oracle = sys.argv[1]
    failures = (check_fixtures(oracle) + check_sighash_corpus(oracle) + check_tx_corpus(oracle)
                + check_header_sequences(oracle) + check_contextual(oracle) + check_header_pow(oracle) + check_witness_corpus(oracle) + check_hash_block_fixtures(oracle) + check_partial_merkle_tree(oracle) + check_process(oracle) + check_script_adapter_limits(oracle) + check_subsidy(oracle) + check_block_check(oracle) + check_contextual_body(oracle) + check_block_validate(oracle))
    print("PASS" if failures == 0 else f"FAIL: {failures} failures")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
