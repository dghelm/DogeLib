"""Self-test of scripts/compare_core.py. It needs the oracle, not Dogecoin Core.

Usage: python3 -I scripts/test_compare_core.py [--jobs N] <dogelib-oracle>

A wrapper around the oracle stands in for the Core harness. With no change it
answers the harness's projection of each response, and the comparison must
pass on the full request stream. Each mutation then changes one response or
the wrapper's behaviour, and the comparison must fail with the failure code
that the mutation targets.

Two cases run the full stream: the positive control, and the run with one
request dropped, which must fail the request count. Every other case runs
`compare_core.py --quick` or one of the two separate modes. A --quick run has
a reduced stream, the composition of a few corpus records, and the version and
AuxPoW reconstruction calls. A mutation changes one response of that run, or
the wrapper's behaviour as a process. A response mutation that finds no
response to change fails its case.

The cases run N at a time, 4 by default or the number of CPUs when that is
smaller. Each full-stream case holds about 3.5 GB of memory.

The script also runs as that wrapper:
    test_compare_core.py --wrap <mode> <role> <dogelib-oracle> [--version]
The role `third` is the stand-in third program of scripts/test_third_program.py.
"""

import concurrent.futures
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
COMPARE = ROOT / "scripts" / "compare_core.py"
sys.path.insert(0, str(ROOT / "scripts"))
from oracle_script import harness_refused, refused_set, refusal_precedence_set, tx_spend_sets, locktime_sets, spend_tx

# mode: (role of the wrapper, expected failure code). The role "core" stands
# in for the harness, "oracle" for dogelib-oracle.
MUTATIONS = {
    **{f"sequence_{field}": ("core", "HEADER_SEQUENCE") for field in
       ("valid", "failed_at", "reject_reason", "dos", "reject_code", "last_hash", "added", "marked_failed_child", "height", "chain_work", "hash")},
    "sequence_projected": ("core", "HEADER_SEQUENCE"),
    "contextual_valid": ("core", "CONTEXTUAL_HEADER"),
    "contextual_reason": ("core", "CONTEXTUAL_HEADER"),
    "contextual_reason_value": ("core", "CONTEXTUAL_HEADER"),
    "pow_reconstruction": ("core", "AUXPOW_RECONSTRUCTION"),
    "pow_mined_reconstruction": ("core", "AUXPOW_POW_RECONSTRUCTION"),
    "pow_scrypt": ("core", "SCRYPT_DIGEST"),
    "pow_reader": ("core", "FULL_HEADER"),
    "pow_auxpow": ("core", "AUXPOW_VERDICT"),
    "pow_verdict": ("core", "HEADER_POW"),
    "pow_split": ("core", "HEADER_POW"),
    "pow_version": ("core", "HEADER_VERSION"),
    "pubkey_valid": ("core", "PUBKEY_VALID"),
    "subsidy_value": ("core", "SUBSIDY"),
    "subsidy_boost": ("core", "SUBSIDY"),
    "subsidy_redraws": ("oracle", "SUBSIDY"),
    **{f"check_tx_{field}": ("core", "TX_CHECK") for field in ("reason", "dos", "sigops", "size", "error")},
    "check_tx_diagnostic": ("oracle", "TX_CHECK"),
    **{f"check_block_{field}": ("core", "BLOCK_CHECK") for field in
       ("reason", "dos", "sigops", "transactions", "corruption", "hash", "error", "core_diagnostic")},
    "check_block_diagnostic": ("oracle", "BLOCK_CHECK"),
    **{f"validate_{field}": ("core", "BLOCK_VALIDATE") for field in
       ("reason", "dos", "changes_digest", "spent", "set_digest", "block_set_digest", "set_coins", "set_value",
        "block_set_value", "hash", "records",
        "out_of_domain", "core_diagnostic", "error")},
    "validate_diagnostic": ("oracle", "BLOCK_VALIDATE"),
    "validate_hidden_domain": ("oracle", "BLOCK_VALIDATE"),
    "signature_verdict": ("core", "SIGNATURE_VERDICT"),
    "targeted_early_error": ("both", "TARGETED_OPCODE"),
    "tx_valid_core_rejection": ("core", "TX_VALID_CORE"),
    "refused_core_verdict": ("core", "HARNESS_REFUSAL"),
    "refused_oracle_verdict": ("oracle", "ORACLE_REFUSAL"),
    "legacy_class": ("core", "MISMATCH"),
    "legacy_rejection": ("core", "MISMATCH"),
    "legacy_stack": ("core", "SCRIPT_RESULT"),
    "legacy_core_unsupported": ("core", "SCRIPT_RESULT"),
    "legacy_base_verifier": ("oracle", "SCRIPT_RESULT"),
    "legacy_locktime_unsupported": ("oracle", "SCRIPT_RESULT"),
    **{name: ("core", "MISMATCH") for name in (
        "script_cursor", "script_opcode", "script_bytes", "script_pushed", "script_part", "script_read_class",
        "script_eval_class", "script_stack", "script_rejection")},
    **{name: ("oracle", "SCRIPT_RESULT") for name in (
        "script_unsupported_reason", "script_unsupported_bits", "script_unsupported_opcode", "script_unsupported_extra", "script_unsupported_absent")},
    "script_core_unsupported": ("core", "SCRIPT_RESULT"),
    "script_success_error": ("core", "SCRIPT_RESULT"),
    "composition_stack": ("core", "MISMATCH"),
    **{name: ("core", "MISMATCH") for name in (
        "hash_ripemd160", "hash_hash160", "hash_sha1", "header_version", "header_time", "header_bits",
        "header_nonce", "header_prev_block_hex", "header_prev_block_display", "header_merkle_root_hex",
        "header_merkle_root_display", "header_bytes", "header_hash_hex", "header_hash_display",
        "header_consumed", "header_rest", "header_truncated", "merkle_root_hex", "merkle_root_display", "merkle_mutated",
        "merkle_branch_branch_hex", "merkle_root_from_branch_root_hex", "merkle_root_from_branch_root_display",
        "merkle_partial_tree_build_tree_hex", "merkle_partial_tree_extract_extracted",
        "merkle_partial_tree_extract_root_hex", "merkle_partial_tree_extract_root_display",
        "merkle_partial_tree_extract_matches")},
    "merkle_partial_tree_extract_diagnostic": ("oracle", "MISMATCH"),
    **{name: ("core", "MISMATCH") for name in
       ("work_value", "work_negative", "work_overflow", "work_compact", "work_calculate_bits", "work_next_bits")},
    "wtxid": ("core", "MISMATCH"),
    "witnesses": ("core", "MISMATCH"),
    "has_witness": ("core", "MISMATCH"),
    "digest_display": ("core", "MISMATCH"),
    "digest_hex": ("core", "PREIMAGE"),
    "plan": ("core", "MISMATCH"),
    "reason": ("core", "MISMATCH"),
    "ok_to_error": ("core", "MISMATCH"),
    "consumed": ("core", "MISMATCH"),
    "consumed_bool": ("core", "MISMATCH"),
    "rest_hex": ("core", "MISMATCH"),
    "error_to_ok": ("core", "MISMATCH"),
    "request_error": ("core", "REQUEST_ERROR"),
    "core_preimage": ("core", "PROJECTION"),
    "drop": ("core", "COUNT"),
    "extra": ("core", "COUNT"),
    "id": ("core", "ID"),
    "malformed": ("core", "MALFORMED"),
    "exit": ("core", "EXIT"),
    "hang": ("core", "TIMEOUT"),
    "version": ("core", "VERSION"),
    "oracle_no_preimage": ("oracle", "PREIMAGE"),
    "oracle_fixed_preimage": ("oracle", "PREIMAGE"),
    "oracle_preimage_bytes": ("oracle", "PREIMAGE"),
    "oracle_preimage_malformed": ("oracle", "PREIMAGE"),
}


STRICT = True


def mutate_first(responses: list[dict], test, change) -> None:
    for resp in responses:
        if test(resp):
            change(resp)
            return
    # A third program runs on several streams, and the mutation applies to the one that has its target.
    if STRICT:
        raise SystemExit("wrapper: no response to mutate")


def replace_ok(resp: dict, error: dict) -> None:
    del resp["ok"]
    resp["error"] = error


def is_plan(plan):
    return lambda r: r.get("ok", {}).get("plan") == plan


def wrap(mode: str, role: str, oracle: str, args: list[str]) -> int:
    if mode == "exit":
        sys.stdin.read()
        return 5
    if mode == "hang":
        pidfile = os.environ["COMPARE_SELFTEST_PIDFILE"]
        child = subprocess.Popen(["sleep", "1000"])
        pathlib.Path(pidfile).write_text(str(child.pid))
        time.sleep(1000)
        return 0
    oracle_format = json.loads(subprocess.run([oracle, "--version"], capture_output=True,
                                              text=True, check=True).stdout)["format"]
    projected_format = oracle_format + {"core": "-core-projection", "rust": "-rust-compactsize", "oracle": "",
                                        "third": "-third-stub"}[role]
    if mode == "version" and role in ("core", "rust", "third"):
        projected_format = oracle_format
    if role == "rust":
        if args[:2] != ["--oracle-format", oracle_format]:
            return 2
        args = args[2:]
    if args == ["--auxpow-pow-fixtures"]:
        from oracle_header_pow import mined_fixture
        document = {k: v for k, v in mined_fixture().items() if k not in ("generator", "capture_date")}
        if mode == "pow_mined_reconstruction":
            document["cases"][0]["bytes_hex"] = "00" * 80
        print(json.dumps(document))
        return 0
    if args == ["--check-auxpow-fixtures"]:
        from oracle_header_pow import payload_cases
        rows = [{**{k: c[k] for k in ("line", "payload_hex", "hash_aux_block_hex", "chain_id", "strict_chain_id", "expected")},
                 "valid": c["expected"]} for c in payload_cases()[:26]]
        if mode == "pow_reconstruction":
            rows[0]["payload_hex"] = "00"
        print(json.dumps(rows))
        return 0
    if args == ["--version"]:
        print(json.dumps({"format": projected_format}, separators=(",", ":")))
        return 0
    data = sys.stdin.read()
    requests = [json.loads(line) for line in data.splitlines()]
    global STRICT
    STRICT = role != "third"
    if role == "third":
        # The stand-in third program declares the operations of THIRD_STUB_OPS and refuses any other.
        declared = os.environ.get("THIRD_STUB_OPS")
        undeclared = sorted({r["op"] for r in requests if r["op"] != "oracle.version"} - set(declared.split(","))) if declared else []
        if os.environ.get("THIRD_STUB_LOG"):
            with open(os.environ["THIRD_STUB_LOG"], "a") as log:
                log.write(data)
        if undeclared:
            print(f"third stub: undeclared operations {undeclared}", file=sys.stderr)
            return 3
    if role == "core" and os.environ.get("CORE_STUB_LOG"):
        with open(os.environ["CORE_STUB_LOG"], "a") as log:
            log.write(data)
    out = subprocess.run([oracle], input=data, capture_output=True, text=True, check=True).stdout
    responses = [json.loads(line) for line in out.splitlines()]
    for request, resp in zip(requests, responses):
        ok = resp.get("ok", {})
        if "format" in ok:
            ok["format"] = projected_format
        if role == "third":
            third_projection(mode, request, resp)
            continue
        if role == "core" and mode != "core_preimage":
            ok.pop("preimage_hex", None)
            # The harness has no Lean diagnostic. One mutation keeps it in block.check.
            if not (mode == "check_block_core_diagnostic" and request["op"] == "block.check"):
                ok.pop("diagnostic", None)
            # Each block record of block.validate has its own diagnostic. One mutation keeps them.
            if request["op"] == "block.validate" and mode != "validate_core_diagnostic":
                for record in ok.get("blocks", []):
                    record.pop("diagnostic", None)
        if role == "core" and request["op"] == "block.subsidy" and "redraws" in ok:
            # The harness names its Boost release and reports no rejected words.
            del ok["redraws"]
            ok["boost_version"] = "1.70.0"
        if role == "core" and request["op"] == "block.header_sequence" and resp.get("error", {}).get("kind") == "work_view":
            from oracle_header_sequence import core_refusal
            resp["error"] = core_refusal(resp["error"])
        if (role == "core" and request["op"] == "block.header_sequence" and
                resp.get("error", {}).get("message", "").endswith("heightOutOfRange")):
            resp["error"]["message"] = "heightOutOfRange"
        if role == "core" and harness_refused(request):
            resp.pop("ok", None)
            resp["error"] = {"kind": "request", "message": "Core VerifyScript flag dependencies are not satisfied"}
            continue
        if role == "core" and ok.get("result") == "unsupported":
            # An informational Core outcome can differ from an unsupported oracle.
            resp["ok"] = {"result": "accepted", "script_error": "OK"}
            if request["op"] == "script.eval":
                resp["ok"]["stack_hex"] = []

    # Data mutations preserve the version handshake so they reach the comparison.
    if responses and all("format" in r.get("ok", {}) for r in responses):
        print("\n".join(json.dumps(r, separators=(",", ":")) for r in responses))
        return 0

    def set_ok(field, value):
        return lambda r: r["ok"].__setitem__(field, value)

    if mode.startswith("third_bad_"):
        third_fault(mode, requests, responses)
    elif mode == "third_extra_field":
        mutate_first(responses, lambda r: "ok" in r and "format" not in r["ok"],
                     lambda r: r["ok"].__setitem__("extra", 1))

    if mode == "targeted_early_error":
        target = locktime_sets()[0][1][0]
        ids = {r["id"] for r in requests if {k: v for k, v in r.items() if k != "id"} == target}
        # Auxiliary adapter-limit and composition calls contain no targeted request.
        if ids:
            mutate_first(responses, lambda r: r["id"] in ids,
                         lambda r: r.update(ok={"result": "rejected", "script_error": "BAD_OPCODE"}))
    elif mode == "pubkey_valid":
        mutate_first(responses, lambda r: "valid" in r.get("ok", {}),
                     lambda r: r["ok"].__setitem__("valid", not r["ok"]["valid"]))
    elif mode in ("snapshot_fault_end", "snapshot_fault_start_only", "snapshot_fault_message"):
        # The changed synthetic snapshots of scripts/snapshot_range.py, which all name one empty
        # blocks file. Only their responses change.
        synthetic = {r["id"] for r in requests if r["op"] == "block.validate"
                     and str(r.get("blocks_file", "")).endswith("snapshot-fault-blocks.bin")}
        for resp in responses:
            if resp.get("id") not in synthetic:
                continue
            ok, error = resp.get("ok"), resp.get("error")
            if mode == "snapshot_fault_end" and isinstance(ok, dict):
                ok["set_digest_hex"] = "11" * 32
            elif mode == "snapshot_fault_start_only" and isinstance(ok, dict):
                resp["ok"] = {"start_set_digest_hex": ok["start_set_digest_hex"]}
            elif mode == "snapshot_fault_message" and isinstance(error, dict) and error.get("kind") == "request":
                error["message"] = "another message"
    elif mode == "version_bits_csv":
        # Another known state, so that only the comparison can find it.
        mutate_first(responses, lambda r: "csv" in r.get("ok", {}),
                     lambda r: r["ok"].__setitem__("csv", "active" if r["ok"]["csv"] != "active" else "failed"))
    elif mode == "subsidy_value":
        # One coin more at a random-subsidy height stays inside Core's range.
        mutate_first(responses, lambda r: (r.get("ok", {}).get("subsidies") or [None])[0] == "6841600000000",
                     lambda r: r["ok"]["subsidies"].__setitem__(0, "6841700000000"))
    elif mode == "subsidy_boost":
        mutate_first(responses, lambda r: "boost_version" in r.get("ok", {}),
                     lambda r: r["ok"].pop("boost_version"))
    elif mode == "subsidy_redraws":
        mutate_first(responses, lambda r: "redraws" in r.get("ok", {}),
                     lambda r: r["ok"].pop("redraws"))
    elif mode.startswith("check_") and mode != "check_block_core_diagnostic":
        op, field = ("tx.check", mode[9:]) if mode.startswith("check_tx_") else ("block.check", mode[12:])
        ids = {r["id"] for r in requests if r["op"] == op}

        def verdict(r):
            return r["id"] in ids and "ok" in r

        def rejected(r):
            return verdict(r) and r["ok"]["valid"] is False

        def plain(r):
            # A rejection with score 100 and no corruption flag, so another such reason keeps the form valid.
            return rejected(r) and r["ok"]["dos"] == 100 and r["ok"].get("corruption_possible") is not True

        def other_reason(r):
            negative = "bad-txns-vout-negative"
            r["ok"]["reject_reason"] = "bad-txns-vout-toolarge" if r["ok"]["reject_reason"] == negative else negative

        def add(name, amount):
            return lambda r: r["ok"].__setitem__(name, r["ok"][name] + amount)

        test, change = {
            "reason": (plain, other_reason),
            "dos": (rejected, add("dos", 1)),
            "sigops": (verdict, add("legacy_sigops", 1)),
            "size": (verdict, add("base_size", -1)),
            "transactions": (verdict, add("transactions", 1)),
            "corruption": (rejected, lambda r: r["ok"].__setitem__("corruption_possible", not r["ok"]["corruption_possible"])),
            "hash": (verdict, lambda r: r["ok"].update(hash_hex=r["ok"]["hash_display"], hash_display=r["ok"]["hash_hex"])),
            "diagnostic": (rejected, lambda r: r["ok"].pop("diagnostic")),
            "error": (lambda r: r["id"] in ids and r.get("error", {}).get("reason") == "truncated",
                      lambda r: r["error"].__setitem__("reason", "non_canonical")),
        }[field]
        # The version handshake and the auxiliary calls hold no request of the operation.
        if ids:
            mutate_first(responses, test, change)
    elif mode.startswith("validate_") and mode != "validate_core_diagnostic":
        ids = {r["id"] for r in requests if r["op"] == "block.validate"}

        def records(r, valid):
            return [b for b in r.get("ok", {}).get("blocks", []) if b["valid"] is valid] if r["id"] in ids else []

        def first(valid, change, test=lambda b: True):
            return (lambda r: any(test(b) for b in records(r, valid)),
                    lambda r: change(next(b for b in records(r, valid) if test(b))))

        def other_reason(b):
            b["reject_reason"] = "bad-cb-amount" if b["reject_reason"] != "bad-cb-amount" else "bad-blk-sigops"

        test, change = {
            "reason": first(False, other_reason, lambda b: b["dos"] == 100 and b["reject_code"] == 16),
            "dos": first(False, lambda b: b.__setitem__("dos", b["dos"] + 1)),
            # The genesis block has the digest of no change, 32 zero bytes, so the new value is another one.
            "changes_digest": first(True, lambda b: b.__setitem__("changes_digest_hex", "11" * 32)),
            "spent": first(True, lambda b: b.__setitem__("spent", b["spent"] + 1)),
            "block_set_digest": first(True, lambda b: b.__setitem__("set_digest_hex", "11" * 32),
                                      lambda b: b["set_digest_hex"] is not None),
            "block_set_value": first(True, lambda b: b.__setitem__("set_value", str(int(b["set_value"]) + 1)),
                                     lambda b: b["set_value"] is not None),
            "hash": first(True, lambda b: b.update(hash_hex=b["hash_display"], hash_display=b["hash_hex"])),
            "diagnostic": first(False, lambda b: b.pop("diagnostic")),
            "set_digest": (lambda r: r["id"] in ids and "ok" in r, set_ok("set_digest_hex", "11" * 32)),
            "set_coins": (lambda r: r["id"] in ids and "ok" in r,
                          lambda r: r["ok"].__setitem__("set_coins", r["ok"]["set_coins"] + 1)),
            "set_value": (lambda r: r["id"] in ids and "ok" in r,
                          lambda r: r["ok"].__setitem__("set_value", str(int(r["ok"]["set_value"]) + 1))),
            "records": (lambda r: r["id"] in ids and r.get("ok", {}).get("blocks"), lambda r: r["ok"]["blocks"].pop()),
            "out_of_domain": (lambda r: r["id"] in ids and "ok" in r, set_ok("out_of_domain_at", 0)),
            # The oracle hides the block outside the int64 range, so the harness gets it.
            "hidden_domain": (lambda r: r["id"] in ids and r.get("ok", {}).get("out_of_domain_at") is not None,
                              set_ok("out_of_domain_at", None)),
            "error": (lambda r: r["id"] in ids and r.get("error", {}).get("reason") == "not_linked",
                      lambda r: r["error"].__setitem__("reason", "no_predecessor")),
        }[mode[9:]]
        # The version handshake and the auxiliary calls hold no request of the operation.
        if ids:
            mutate_first(responses, test, change)
    elif mode == "signature_verdict":
        from oracle_pubkey import signature_spends
        ids = {r["id"] for r in requests if {k: v for k, v in r.items() if k != "id"} in signature_spends()}
        mutate_first(responses, lambda r: r["id"] in ids,
                     lambda r: r.update(ok={"result": "rejected", "script_error": "EVAL_FALSE"}))
    elif mode == "tx_valid_core_rejection":
        eligible = tx_spend_sets()[2][1]
        ids = {r["id"] for r in requests if any({k: v for k, v in r.items() if k != "id"} == q for q in eligible)}
        mutate_first(responses, lambda r: r["id"] in ids,
                     lambda r: r.update(ok={"result": "rejected", "script_error": "EVAL_FALSE"}))
    elif mode.startswith("refused_"):
        ids = {max((r["id"] for r in requests if harness_refused(r)), key=lambda value: int(value[1:]))}
        def alter_refused(r):
            r.pop("error", None)
            r["ok"] = {"result": "accepted", "script_error": "OK"}
        mutate_first(responses, lambda r: r["id"] in ids, alter_refused)
    elif mode.startswith("legacy_"):
        by_id = {r["id"]: r for r in requests}
        def eligible(r):
            req = by_id[r["id"]]
            if req["op"] != "script.verify_legacy":
                return False
            value = r.get("ok", {})
            if mode == "legacy_base_verifier":
                return req["checker"] == "base" and "ok" in r
            return value.get("result") == ("rejected" if mode == "legacy_rejection" else "accepted")
        def alter(r):
            if mode == "legacy_class":
                r["ok"] = {"result": "rejected", "script_error": "OP_RETURN"}
            elif mode == "legacy_rejection":
                r["ok"]["script_error"] = "VERIFY" if r["ok"]["script_error"] != "VERIFY" else "OP_RETURN"
            elif mode == "legacy_stack":
                r["ok"]["stack_hex"] = []
            elif mode == "legacy_locktime_unsupported":
                r["ok"] = {"result": "unsupported", "reason": "check_lock_time_verify"}
            elif mode in ("legacy_base_verifier", "legacy_core_unsupported"):
                r["ok"] = {"result": "unsupported", "reason": "removed_verifier_reason", "opcode": 172}
            else:
                r["ok"]["extra"] = 1
        mutate_first(responses, eligible, alter)
    elif mode == "composition_stack":
        requests = [json.loads(line) for line in data.splitlines()]
        ids = {r["id"] for r in requests if str(r["id"]).startswith("composition-") and r.get("stack_hex")}
        if any(r["id"] in ids and r.get("ok", {}).get("result") == "accepted" for r in responses):
            mutate_first(responses, lambda r: r["id"] in ids and r.get("ok", {}).get("result") == "accepted",
                         lambda r: r["ok"]["stack_hex"].append("ff"))
    elif mode.startswith("script_"):
        requests = [json.loads(line) for line in data.splitlines()]
        by_id = {r["id"]: r for r in requests}
        field = {"script_cursor": "cursor", "script_opcode": "opcode", "script_bytes": "bytes_hex",
                 "script_pushed": "pushed_hex", "script_part": "part", "script_read_class": "result"}.get(mode)
        def eligible(r):
            value = r.get("ok", {})
            if field:
                return by_id[r["id"]]["op"] == "script.read_op" and field in value
            if mode.startswith("script_unsupported"):
                extra = "bits" if mode.endswith("bits") else "opcode" if mode.endswith(("opcode", "absent")) else "reason"
                return value.get("result") == "unsupported" and extra in value
            target = "rejected" if mode == "script_rejection" else "accepted"
            return by_id[r["id"]]["op"] == "script.eval" and value.get("result") == target
        def alter(r):
            value = r["ok"]
            if field:
                old = value[field]
                value[field] = old + 1 if type(old) is int else old + "00" if field.endswith("hex") else "changed"
            elif mode == "script_eval_class":
                r["ok"] = {"result": "rejected", "script_error": "OP_RETURN"}
            elif mode == "script_stack":
                value["stack_hex"].append("ff")
            elif mode == "script_rejection":
                value["script_error"] = "VERIFY" if value["script_error"] != "VERIFY" else "OP_RETURN"
            elif mode == "script_success_error":
                value["script_error"] = "OP_RETURN"
            elif mode == "script_core_unsupported":
                r["ok"] = {"result": "unsupported", "reason": "signature_opcode", "opcode": 172}
            else:
                if mode == "script_unsupported_absent":
                    # An absent opcode cannot identify an executed capability.
                    value["opcode"] = next(op for op in range(256) if f"{op:02x}" not in by_id[r["id"]]["bytes_hex"])
                    return
                key = mode.removeprefix("script_unsupported_")
                value[key] = "changed" if key == "reason" else True if key == "opcode" else 0
        mutate_first(responses, eligible, alter)
    elif mode.startswith("merkle_partial_tree_"):
        # Design record 0015, stage 7: one planted fault for each result field of the two operations of the
        # partial Merkle tree, and one for the Lean-only diagnostic of the oracle.
        requests = [json.loads(line) for line in data.splitlines()]
        if mode == "merkle_partial_tree_build_tree_hex":
            op, field = "merkle.partial_tree_build", "tree_hex"
        else:
            op, field = "merkle.partial_tree_extract", mode.removeprefix("merkle_partial_tree_extract_")
        ids = {r["id"] for r in requests if r["op"] == op}
        def alter(r):
            ok = r["ok"]
            if field == "diagnostic":
                # The oracle loses its Lean-only field.
                del ok[field]
            elif field == "extracted":
                # A success becomes a failure with the root and the matches kept.
                ok[field] = False
            elif field == "matches":
                # The last match is lost.
                ok[field] = ok[field][:-1]
            else:
                # A tree or a root gets another first byte.
                ok[field] = ("01" if ok[field][:2] != "01" else "00") + ok[field][2:]
        mutate_first(responses, lambda r: r["id"] in ids and bool(r.get("ok", {}).get("matches" if field in
                     ("extracted", "matches", "root_hex", "root_display") else "tree_hex" if field == "tree_hex"
                     else "extracted")), alter)
    elif mode in ("merkle_branch_branch_hex", "merkle_root_from_branch_root_hex", "merkle_root_from_branch_root_display"):
        # Design record 0015, stage 4, exit condition 2: one planted fault for each result field of the
        # two branch operations.
        requests = [json.loads(line) for line in data.splitlines()]
        if mode == "merkle_branch_branch_hex":
            op, field = "merkle.branch", "branch_hex"
        else:
            op, field = "merkle.root_from_branch", mode.removeprefix("merkle_root_from_branch_")
        ids = {r["id"] for r in requests if r["op"] == op}
        def alter(r):
            value = r["ok"][field]
            # A branch loses its last hash. A root gets another first byte.
            r["ok"][field] = value[:-1] if field == "branch_hex" else ("01" if value[:2] != "01" else "00") + value[2:]
        mutate_first(responses, lambda r: r["id"] in ids and bool(r.get("ok", {}).get(field)), alter)
    elif mode.startswith(("hash_", "header_", "merkle_")):
        requests = [json.loads(line) for line in data.splitlines()]
        if mode.startswith("hash_"):
            op, field = "hash." + mode[5:], "digest_hex"
        elif mode.startswith("merkle_"):
            op, field = "merkle.compute", mode[7:]
        elif mode == "header_bytes":
            op, field = "header.encode", "bytes_hex"
        elif mode.startswith("header_hash_"):
            op, field = "header.hash", mode[7:]
        else:
            op, field = "header.read", mode[7:]
        field = {"rest": "rest_hex", "truncated": "reason"}.get(field, field)
        ids = {r["id"] for r in requests if r["op"] == op}
        def eligible(r):
            if r["id"] not in ids:
                return False
            if field == "reason":
                return r.get("error", {}).get("reason") == "truncated"
            ok = r.get("ok", {})
            return "header" in ok or field in ok
        def alter(r):
            obj = r.get("error") if field == "reason" else r["ok"].get("header", r["ok"])
            if field not in obj:
                obj = r["ok"]
            value = obj[field]
            obj[field] = (not value if type(value) is bool else value ^ 1 if type(value) is int else
                          "too_large" if field == "reason" else ("01" if value[:2] != "01" else "00") + value[2:])
        mutate_first(responses, eligible, alter)
    elif mode in ("work_value", "work_negative", "work_overflow", "work_compact"):
        field = {"work_value": "value_hex", "work_negative": "negative",
                 "work_overflow": "overflow", "work_compact": "compact"}[mode]
        def alter(r):
            value = r["ok"][field]
            r["ok"][field] = (not value if type(value) is bool else
                              value ^ 1 if type(value) is int else "f" * 64)
        mutate_first(responses, lambda r: field in r.get("ok", {}), alter)
    elif mode in ("work_calculate_bits", "work_next_bits"):
        requests = [json.loads(line) for line in data.splitlines()]
        op = "work.calculate_next" if mode == "work_calculate_bits" else "work.next"
        ids = {r["id"] for r in requests if r["op"] == op}
        mutate_first(responses, lambda r: r["id"] in ids and "bits" in r.get("ok", {}),
                     lambda r: r["ok"].__setitem__("bits", r["ok"]["bits"] ^ 1))
    elif mode == "wtxid":
        mutate_first(responses, lambda r: "wtxid_hex" in r.get("ok", {}), set_ok("wtxid_hex", "00" * 32))
    elif mode == "witnesses":
        mutate_first(responses, lambda r: r.get("ok", {}).get("has_witness") is True,
                     lambda r: r["ok"]["witnesses"][0].append("ff"))
    elif mode == "has_witness":
        mutate_first(responses, lambda r: "has_witness" in r.get("ok", {}),
                     lambda r: r["ok"].__setitem__("has_witness", not r["ok"]["has_witness"]))
    elif mode == "digest_display":
        mutate_first(responses, is_plan("hash_bytes"), set_ok("digest_display", "00" * 32))
    elif mode == "digest_hex":
        mutate_first(responses, is_plan("hash_bytes"), set_ok("digest_hex", "00" * 32))
    elif mode == "plan":
        mutate_first(responses, is_plan("fixed_digest"), set_ok("plan", "hash_bytes"))
    elif mode == "reason":
        mutate_first(responses, lambda r: r.get("error", {}).get("reason") == "truncated",
                     lambda r: r["error"].__setitem__("reason", "too_large"))
    elif mode == "ok_to_error":
        mutate_first(responses, lambda r: "consumed" in r.get("ok", {}),
                     lambda r: replace_ok(r, {"kind": "read", "reason": "truncated"}))
    elif mode == "consumed":
        mutate_first(responses, lambda r: "consumed" in r.get("ok", {}),
                     lambda r: r["ok"].__setitem__("consumed", r["ok"]["consumed"] + 1))
    elif mode == "consumed_bool":
        # Python's == treats True as 1; the comparison must not.
        mutate_first(responses, lambda r: r.get("ok", {}).get("consumed") == 1, set_ok("consumed", True))
    elif mode == "rest_hex":
        mutate_first(responses, lambda r: r.get("ok", {}).get("rest_hex"),
                     lambda r: r["ok"].__setitem__("rest_hex", r["ok"]["rest_hex"][:-2]))
    elif mode == "error_to_ok":
        mutate_first(responses, lambda r: r.get("error", {}).get("kind") == "read",
                     lambda r: (r.pop("error"), r.__setitem__("ok", {"value": "0", "consumed": 1, "rest_hex": ""})))
    elif mode == "request_error":
        mutate_first(responses, lambda r: "ok" in r and "format" not in r["ok"],
                     lambda r: replace_ok(r, {"kind": "request", "message": "test"}))
    elif mode == "core_preimage":
        pass
    elif mode == "drop":
        responses.pop(len(responses) // 2)
    elif mode == "extra":
        responses.append(dict(responses[-1]))
    elif mode == "id":
        responses[len(responses) // 2]["id"] = "wrong"
    elif mode == "oracle_no_preimage":
        mutate_first(responses, is_plan("hash_bytes"), lambda r: r["ok"].pop("preimage_hex"))
    elif mode == "oracle_fixed_preimage":
        mutate_first(responses, is_plan("fixed_digest"), set_ok("preimage_hex", "00"))
    elif mode == "oracle_preimage_bytes":
        def flip_last(r):
            p = r["ok"]["preimage_hex"]
            r["ok"]["preimage_hex"] = p[:-2] + ("00" if p[-2:] != "00" else "01")
        mutate_first(responses, is_plan("hash_bytes"), flip_last)
    elif mode == "oracle_preimage_malformed":
        mutate_first(responses, is_plan("hash_bytes"), set_ok("preimage_hex", "zz"))
    if mode.startswith("sequence_") and mode != "sequence_projected":
        field = mode[len("sequence_"):]
        for request, response in zip(requests, responses):
            if request["op"] == "block.header_sequence" and response.get("ok", {}).get("added"):
                ok = response["ok"]
                if field in ("height", "chain_work", "hash"):
                    ok['added'][0][field] = 999 if field == 'height' else '00' * 32
                else:
                    ok[field] = {'valid': False, 'failed_at': 0, 'reject_reason': 'planted',
                                 'dos': 123, 'reject_code': 123, 'last_hash': '00' * 32,
                                 'added': [], 'marked_failed_child': ['00' * 32]}[field]
                break
        else:
            raise SystemExit("wrapper: no sequence response to mutate")
    if mode == "sequence_projected":
        from oracle_header_sequence import sequence_sets, EXPECTATIONS, key
        sequence_sets()
        for request, response in zip(requests, responses):
            if (request['op'] == 'block.header_sequence' and key(request) not in EXPECTATIONS
                    and response.get('ok', {}).get('added')):
                value = response['ok']['added'][0]['chain_work']
                response['ok']['added'][0]['chain_work'] = '00' * 32 if value != '00' * 32 else '01' * 32
                break
        else:
            if any(request['op'] == 'block.header_sequence' for request in requests):
                raise SystemExit("wrapper: no sequence insertion without an independent expectation")
    if mode in ("contextual_valid", "contextual_reason"):
        for request, response in zip(requests, responses):
            if request["op"] == "block.contextual_check" and "ok" in response:
                if mode == "contextual_valid":
                    response["ok"]["valid"] = not response["ok"]["valid"]
                else:
                    response["ok"]["reject_reason"] = "wrong-order"
                break
        else:
            raise SystemExit("wrapper: no contextual response to mutate")
    if mode == "contextual_reason_value":
        from oracle_contextual import EXPECTATIONS, key, contextual_sets
        contextual_sets()
        for request, response in zip(requests, responses):
            if (request["op"] == "block.contextual_check" and "ok" in response
                    and response["ok"]["valid"] is False and key(request) not in EXPECTATIONS):
                reason = response["ok"]["reject_reason"]
                response["ok"]["reject_reason"] = "time-too-new" if reason == "time-too-old" else "time-too-old"
                break
        else:
            if any(request["op"] == "block.contextual_check" for request in requests):
                raise SystemExit("wrapper: no contextual rejection without an independent expectation")
    if mode.startswith("pow_") and mode not in ("pow_reconstruction", "pow_mined_reconstruction"):
        op, field = {"pow_scrypt": ("scrypt.hash", "digest_hex"),
                     "pow_reader": ("block.header.read", "consumed"),
                     "pow_auxpow": ("auxpow.check", "valid"),
                     "pow_verdict": ("block.check_pow", "valid"),
                     "pow_split": ("block.check_pow", "valid"),
                     "pow_version": ("block.check_version", "valid")}[mode]
        for request, response in zip(requests, responses):
            if request["op"] == op and "ok" in response and (mode != "pow_split" or "payload_hex" in request):
                value = response["ok"][field]
                response["ok"][field] = (not value) if type(value) is bool else (value + 1 if type(value) is int else "00" * 32)
                break
        else:
            raise SystemExit("wrapper: no header PoW response to mutate")
    lines = [json.dumps(r, separators=(",", ":")) for r in responses]
    if mode == "malformed":
        lines[len(lines) // 2] = "{"
    if lines:
        print("\n".join(lines))
    return 0


def third_projection(mode: str, request: dict, resp: dict) -> None:
    """The stand-in third program: the Core projection of the oracle's response under another format.

    By default it omits every optional field: the Lean diagnostics, the redraw counts and the
    preimages. Mode `third_metadata` keeps them, `third_boost` adds a Boost label to each subsidy
    response, the modes `third_bad_*` supply one malformed optional field, and the modes
    `third_declines*` decline requests (`decline`)."""
    if mode.startswith("third_declines") and request["op"] in declined_operations() and decline(mode, request, resp):
        return
    ok = resp.get("ok")
    if not isinstance(ok, dict):
        return
    keep = mode == "third_metadata" or mode.startswith("third_bad_")
    if not keep:
        ok.pop("diagnostic", None)
        ok.pop("preimage_hex", None)
        ok.pop("redraws", None)
        for record in ok.get("blocks", []) if request["op"] == "block.validate" else []:
            record.pop("diagnostic", None)
    if mode == "third_boost" and request["op"] == "block.subsidy":
        ok["boost_version"] = "1.70.0"
    if mode == "third_core_unsupported" and ok.get("result") == "unsupported":
        # Core's verdict where Lean is unsupported, as the stand-in harness gives it.
        resp["ok"] = {"result": "accepted", "script_error": "OK"}
        if request["op"] == "script.eval":
            resp["ok"]["stack_hex"] = []
    if mode == "third_subsidy" and request["op"] == "block.subsidy" and ok.get("subsidies"):
        # One coin more or less in the first case, which stays in Core's range.
        value = int(ok["subsidies"][0])
        ok["subsidies"][0] = str(value - 100000000 if value > 200000000 else value + 100000000)


# The number of requests of each operation that the modes `third_declines*` have seen in this run.
SEEN = {}


def declined_operations() -> list[str]:
    """The operations whose requests the modes `third_declines*` decline: THIRD_DECLINE_OPS, or by
    default three operations that are not Script operations."""
    names = os.environ.get("THIRD_DECLINE_OPS")
    return names.split(",") if names else ["block.check", "block.subsidy", "compactsize.read"]


def decline(mode: str, request: dict, resp: dict) -> bool:
    """Replace the response, also an error, with an unsupported answer, as a third program narrower
    than the references gives it.

    `third_declines` declines every second request of each operation of `declined_operations`, with
    a reason on `compactsize.read` and without one on the others. `third_declines_all` declines each
    of their requests. `third_declines_bad_reason` and `third_declines_extra` decline the first request
    of `compactsize.read`, or of THIRD_BAD_DECLINE_OP, with a reason that is not a string, or with
    another field. Returns whether it declined the request."""
    op = request["op"]
    seen = SEEN[op] = SEEN.get(op, 0) + 1
    ok = {"result": "unsupported"}
    if mode == "third_declines":
        if seen % 2:
            return False
        if op == "compactsize.read":
            ok["reason"] = "outside the input domain of the third program"
    elif mode in ("third_declines_bad_reason", "third_declines_extra"):
        if op != os.environ.get("THIRD_BAD_DECLINE_OP", "compactsize.read") or seen != 1:
            return False
        ok.update({"reason": 5} if mode == "third_declines_bad_reason" else {"cursor": 0})
    resp.clear()
    resp.update({"id": request["id"], "ok": ok})
    return True


def third_fault(mode: str, requests: list[dict], responses: list[dict]) -> None:
    """One malformed optional field in the first response that has the field."""
    by_id = {r["id"]: r for r in requests}
    field, value = {"third_bad_diagnostic": ("diagnostic", 5),
                    "third_bad_extract_diagnostic": ("diagnostic", None),
                    "third_bad_preimage": ("preimage_hex", "00"),
                    "third_bad_redraws": ("redraws", []),
                    "third_bad_boost": ("boost_version", 1)}[mode]
    for resp in responses:
        ok = resp.get("ok")
        if not isinstance(ok, dict):
            continue
        op = by_id[resp["id"]]["op"]
        if mode == "third_bad_extract_diagnostic":
            if op == "merkle.partial_tree_extract" and ok.get("extracted") is True:
                ok["diagnostic"] = "a diagnostic on a success"
                return
        elif mode == "third_bad_boost":
            if op == "block.subsidy":
                ok[field] = value
                return
        elif field in ok:
            ok[field] = value
            return


def wrapper(tmp: pathlib.Path, mode: str, role: str, oracle: str) -> str:
    path = tmp / f"{role}-{mode}"
    path.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I "{__file__}" --wrap {mode} {role} "{oracle}" "$@"\n')
    path.chmod(0o755)
    return str(path)


def compare(oracle: str, harness: str, extra: list[str], env=None, driver=COMPARE) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-I", str(driver), *extra, oracle, harness],
                          capture_output=True, text=True, env=env, timeout=900)


def check_sequence_comparison():
    """Check mark exclusions, other compared fields and case-insensitive hash identity."""
    from compare_core import compare as compare_response
    import copy
    from oracle_header_sequence import sequence_sets, EXPECTATIONS as sequence_expected, key as sequence_key, exclude_marks
    sequence_sets()
    sequence_requests = sequence_sets()[0][1]
    assert sum(exclude_marks(r, sequence_expected[sequence_key(r)]) for r in sequence_requests
               if 'error' not in sequence_expected[sequence_key(r)]) == 2
    for req in sequence_requests:
        expected = sequence_expected[sequence_key(req)]
        if 'error' in expected: continue
        excluded = exclude_marks(req, expected)
        upper = copy.deepcopy(req)
        upper['failed_blocks'] = [h.upper() for h in req['failed_blocks']]
        assert exclude_marks(upper, expected) == excluded
        core = {'id': 1, 'ok': copy.deepcopy(expected)}
        lean = {'id': 1, 'ok': dict(expected, diagnostic=None)}
        assert compare_response(req, lean, core) is None
        core['ok']['marked_failed_child'] = ['00' * 32]
        result = compare_response(req, lean, core)
        assert (result is None) == excluded
        if excluded:
            core['ok']['dos'] = 999
            assert compare_response(req, lean, core)[0] == 'HEADER_SEQUENCE'
    # Duplicate failed-list members do not create two distinct failed ancestors.
    original = next(r for r in sequence_requests if len(r['failed_blocks']) == 1)
    req = copy.deepcopy(original)
    req['failed_blocks'] += [req['failed_blocks'][0].upper()]
    assert not exclude_marks(req, sequence_expected[sequence_key(original)])
    from oracle_header_sequence import acceptance, core_refusal
    req = copy.deepcopy(next(r for r in sequence_requests if len(set(r['failed_blocks'])) == 2))
    for variant in ('scripts_valid', 'failed_child', 'earlier_rejection'):
        trial = copy.deepcopy(req)
        prev = bytes.fromhex(trial['headers'][0])[4:36][::-1].hex()
        from oracle_header_sequence import digest
        parent = next(e for e in trial['index'] if digest(e['header_hex']) == prev)
        if variant == 'scripts_valid':
            parent['scripts_valid'] = True
            expected = acceptance(trial)
        else:
            expected = dict(valid=False, failed_at=0, reject_reason='bad-prevblk', dos=100,
                            reject_code=16, last_hash=None, added=[], marked_failed_child=[])
            if variant == 'failed_child':
                parent['failed_child'] = True
            else:
                # A high-hash failure stops before a later header with two failed ancestors.
                trial['headers'].insert(0, '00' * 80)
                expected.update(reject_reason='high-hash', dos=50)
        assert sequence_key(trial) not in sequence_expected
        assert not exclude_marks(trial, expected)
        lean = {'id': 1, 'ok': dict(expected, diagnostic=None)}
        core = {'id': 1, 'ok': copy.deepcopy(expected)}
        assert compare_response(trial, lean, core) is None
        core['ok']['marked_failed_child'] = ['00' * 32]
        assert compare_response(trial, lean, core)[0] == 'HEADER_SEQUENCE'
    # Refusal reasons are part of the adapter comparison, even with the right kind.
    for _, cases in sequence_sets()[:3]:
        for req in cases:
            expected = sequence_expected[sequence_key(req)]
            if 'error' not in expected: continue
            lean = {'id': 1, **expected}
            core = {'id': 1, 'error': core_refusal(expected['error'])}
            assert compare_response(req, lean, core) is None
            core['error']['message'] = 'unrelated refusal'
            assert compare_response(req, lean, core)[0] == 'HEADER_SEQUENCE'


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--compare-sanity-gap":
        # Move one required acceptance into the actual refusal path, without a verdict error.
        import compare_core
        original_sets = compare_core.request_sets

        def fewer_checks(*args):
            sets, excluded = original_sets(*args)
            for name, requests in sets:
                if name == "Script tx spends accept transaction":
                    requests[0] = {**requests[0], "flags": 256}
            return sets, excluded

        compare_core.request_sets = fewer_checks
        del sys.argv[1]
        return compare_core.main()
    if len(sys.argv) > 1 and sys.argv[1] == "--compare-count-gap":
        # Drop one request, so that one operation has fewer requests than the expected table gives.
        import compare_core
        original_sets = compare_core.request_sets

        def one_fewer(*args):
            sets, excluded = original_sets(*args)
            for name, requests in sets:
                if name == "compactsize":
                    dropped = next(i for i, r in enumerate(requests) if r["op"] == "compactsize.encode")
                    del requests[dropped]
            return sets, excluded

        compare_core.request_sets = one_fewer
        del sys.argv[1]
        return compare_core.main()
    if len(sys.argv) >= 5 and sys.argv[1] == "--wrap":
        return wrap(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
    arguments = sys.argv[1:]
    jobs = min(4, os.cpu_count() or 1)
    if len(arguments) == 3 and arguments[0] == "--jobs" and arguments[1].isdecimal() and int(arguments[1]) > 0:
        jobs = int(arguments[1])
        arguments = arguments[2:]
    if len(arguments) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    oracle = str(pathlib.Path(arguments[0]).resolve())
    failures = 0
    from compare_core import compare as compare_response
    check_sequence_comparison()
    from oracle_contextual import contextual_sets
    contextual_sets()
    contextual = {"op": "block.contextual_check"}
    accepted = {"id": 1, "ok": {"valid": True, "reject_reason": None}}
    lean = {"id": 1, "ok": {"valid": True, "reject_reason": None, "diagnostic": "Lean only"}}
    assert compare_response(contextual, lean, accepted) is None
    for bad in [dict(valid=1, reject_reason=None), dict(valid=True),
                dict(valid=True, reject_reason="wrong"), dict(valid=False, reject_reason=None),
                dict(valid=True, reject_reason=None, diagnostic="stray")]:
        assert compare_response(contextual, lean, {"id": 1, "ok": bad})[0] == "CONTEXTUAL_HEADER"
    rejected = {"id": 1, "ok": {"valid": False, "reject_reason": "time-too-old", "diagnostic": None}}
    assert compare_response(contextual, rejected,
                            {"id": 1, "ok": {"valid": False, "reject_reason": "time-too-new"}})[0] == "CONTEXTUAL_HEADER"
    request = {"op": "auxpow.check"}
    assert compare_response(request, {"id": 1, "ok": {"valid": True, "diagnostic": "Lean only"}},
                            {"id": 1, "ok": {"valid": True}}) is None
    assert compare_response(request, {"id": 1, "ok": {"valid": True, "diagnostic": None}},
                            {"id": 1, "ok": {"valid": 1}})[0] == "AUXPOW_VERDICT"
    assert compare_response({"op": "block.header.read"},
                            {"id": 1, "ok": {"consumed": 80, "diagnostic": "stray"}},
                            {"id": 1, "ok": {"consumed": 80}})[0] == "FULL_HEADER"
    assert all(harness_refused(r) for r in refused_set())
    assert not any(harness_refused(r) for r in refusal_precedence_set())
    # Empty-input base transactions and script bounds precede the flag refusal.
    valid = refused_set()[0]
    assert not harness_refused({**valid, "tx_hex": valid["tx_hex"] + "00"})
    assert not harness_refused({**valid, "tx_hex": "01000000000000000000"})
    assert not harness_refused({**valid, "prevout_script_hex": "00" * 1048577})
    assert harness_refused({**valid, "tx_hex": spend_tx(bytes(1048576))})
    assert not harness_refused({**valid, "tx_hex": spend_tx(bytes(1048577))})
    assert not harness_refused({**valid, "extra": 1})
    assert not harness_refused({**valid, "input_index": False})
    assert not harness_refused({**valid, "input_index": 0.0})
    assert not harness_refused({k: v for k, v in valid.items() if k != "checker"})
    assert harness_refused({**valid, "id": "optional-id"})
    # Each stream names its target and constructs one push before that opcode.
    for name, requests in locktime_sets():
        op = 177 if "CLTV" in name else 178
        assert requests
        for r in requests:
            script = bytes.fromhex(r["prevout_script_hex"])
            assert script[0] <= 5 and script[1 + script[0]:] == bytes([op, 117, 81])
            assert r["checker"] == "transaction" and not harness_refused(r)
    print("ok   refusal precedence and reached timelock constructions")
    cases = []

    def case(function):
        cases.append(function)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        unchanged = wrapper(tmp, "none", "core", oracle)

        def fail_codes(result):
            return {line.split()[1] for line in result.stdout.splitlines() if line.startswith("FAIL ")}

        def tail(result, length=2000):
            return f"exit {result.returncode}\n{result.stdout[-length:]}{result.stderr[-length:]}"

        # Each case returns None and a summary when it passes, or a description of the failure.
        @case
        def positive_control():
            # The full stream, whose input and output exceed a pipe's capacity.
            result = compare(oracle, unchanged, [])
            total = [line for line in result.stdout.splitlines() if line.startswith("total:")]
            if result.returncode != 0 or not total or not total[0].endswith(" 0 failures"):
                return f"positive control: {tail(result)}", None
            return None, f"positive control: {total[0]}"

        @case
        def operation_request_count():
            # The full stream with one request dropped. --quick does not check the counts.
            result = compare(oracle, unchanged, ["--compare-count-gap"], driver=__file__)
            if (result.returncode != 1 or fail_codes(result) != {"REQUEST_COUNT"} or
                    "FAIL REQUEST_COUNT compactsize.encode: 25 requests, expected 26" not in result.stdout):
                return f"operation request count: {tail(result)}", None
            return None, "operation request count: FAIL REQUEST_COUNT"

        @case
        def acceptance_check_count():
            result = compare(oracle, unchanged, ["--compare-sanity-gap", "--quick"], driver=__file__)
            if (result.returncode != 1 or fail_codes(result) != {"TX_VALID_CORE_COUNT"} or
                    "FAIL TX_VALID_CORE_COUNT 90 acceptance checks, expected 91" not in result.stdout):
                return f"acceptance check count: {tail(result)}", None
            return None, "acceptance check count: FAIL TX_VALID_CORE_COUNT"

        # --mainnet-blocks: a directory without the fixtures, and a fixture that is
        # consistent with its own SHA256SUMS but not with the committed hashes.
        absent = tmp / "no-blocks"
        absent.mkdir()
        other = tmp / "other-blocks"
        release = json.loads((ROOT / "tests/block/mainnet-blocks/release.json").read_text())
        shutil.copytree(ROOT / "tests/block/mainnet-blocks/rule-changes", other / release["ranges"][0]["name"])

        def mainnet_blocks(label, directory, message):
            def run():
                result = compare(oracle, unchanged, ["--mainnet-blocks", str(directory)])
                if result.returncode != 1 or fail_codes(result) != {"BLOCK_ASSETS"} or message not in result.stdout:
                    return f"mainnet blocks {label}: {tail(result)}", None
                return None, f"mainnet blocks {label}: FAIL BLOCK_ASSETS"
            return run

        case(mainnet_blocks("absent", absent, "cannot read the fixture"))
        case(mainnet_blocks("other", other, "SHA256SUMS does not have the committed hashes"))

        rust_modes = {"none": None, "version": "VERSION", "consumed": "MISMATCH", "reason": "MISMATCH",
                      "rest_hex": "MISMATCH", "request_error": "REQUEST_ERROR", "drop": "COUNT",
                      "id": "ID", "malformed": "MALFORMED"}

        # Each wrapper file is written here, before the first case runs. A file that one thread
        # still writes while another starts a process cannot be executed.
        def rust(mode, code):
            adapter = wrapper(tmp, mode, "rust", oracle)

            def run():
                result = compare(oracle, unchanged, ["--rust-compactsize", adapter])
                if result.returncode != (1 if code else 0) or (code and code not in fail_codes(result)):
                    return f"Rust {mode}: {tail(result, 1500)}", None
                # The legacy report: a disagreement of the adapter counts in its set and in the total,
                # with the adapter's response. A process fault of the adapter fails before the total.
                lines = result.stdout.splitlines()
                total = [line for line in lines if line.startswith("total:")]
                sets = [int(line.rsplit(" ", 2)[-2]) for line in lines
                        if line.startswith(("fixtures:", "compactsize:")) and line.endswith(" disagreements")]
                if code in (None, "MISMATCH", "REQUEST_ERROR"):
                    wanted = 0 if code is None else 1
                    if (total != [f"total: 404 stream requests, {wanted} failures"] or sum(sets) != wanted
                            or len(sets) != 2 or (wanted and not any(l.startswith("  rust:") for l in lines))
                            or (wanted and not any(l.startswith(f"FAIL {code} [fixtures] ") and "_third" not in l
                                                   for l in lines))):
                        return f"Rust {mode}: legacy counts {total} {sets}", None
                else:
                    # A failed identity check or run of the adapter ends the comparison with its old
                    # message, as the last line: no totals, no coverage table and no THIRD_EMPTY.
                    message = {"VERSION": "FAIL VERSION unexpected Rust projection format",
                               "COUNT": f"FAIL COUNT {adapter}: 403 responses to 404 requests",
                               "ID": f"FAIL ID {adapter}: expected id ",
                               "MALFORMED": f"FAIL MALFORMED {adapter}: response to "}[code]
                    fails = [line for line in lines if line.startswith("FAIL")]
                    if (len(fails) != 1 or not fails[0].startswith(message) or lines[-1] != fails[0]
                            or total or any("THIRD_EMPTY" in line or "coverage" in line.lower() for line in lines)):
                        return f"Rust {mode}: legacy failure output {fails} {lines[-3:]}", None
                return None, f"Rust {mode}: {code or 'positive control'}"
            return run

        for mode, code in rust_modes.items():
            case(rust(mode, code))

        def mutation(mode, role, code):
            if role == "both":
                oracle_side, harness_side = wrapper(tmp, mode, "oracle", oracle), wrapper(tmp, mode, "core", oracle)
            else:
                w = wrapper(tmp, mode, role, oracle)
                oracle_side, harness_side = (w, unchanged) if role == "oracle" else (oracle, w)

            def run():
                env = dict(os.environ)
                pidfile = tmp / f"{mode}.pid"
                env["COMPARE_SELFTEST_PIDFILE"] = str(pidfile)
                # Each of these mutations runs with --quick, which reaches the response or the behaviour that it changes.
                result = compare(oracle_side, harness_side, ["--quick", "--timeout", "5" if mode == "hang" else "120"], env)
                codes = fail_codes(result)
                if result.returncode != 1 or code not in codes:
                    return (f"{mode}: expected exit 1 with FAIL {code}, got exit {result.returncode}, codes {sorted(codes)}\n"
                            f"{result.stdout[-1500:]}{result.stderr[-1500:]}"), None
                if mode in ("contextual_reason_value", "sequence_projected") and (codes != {code} or "first difference at" not in result.stdout):
                    return f"{mode}: did not reach result-value comparison: {result.stdout[-1500:]}", None
                if mode == "targeted_early_error" and codes != {"TARGETED_OPCODE"}:
                    return f"{mode}: expected matching early errors, got failure codes {sorted(codes)}", None
                if mode == "composition_stack" and "FAIL MISMATCH Script corpus composition" not in result.stdout:
                    return f"{mode}: the failure is not in the composition path: {result.stdout[-1500:]}", None
                if mode.startswith("refused_"):
                    summaries = [line for line in result.stdout.splitlines() if line.startswith("Script harness refusal domain:")]
                    if not summaries or "8 requests, 0 compared, 0 unsupported, 8 harness-refused, 1 disagreements" not in summaries[0]:
                        return f"{mode}: failed refusal counted as compared: {summaries}", None
                if mode == "hang":
                    # The wrapper's child must be gone with it.
                    pid = int(pidfile.read_text())
                    time.sleep(0.2)
                    try:
                        os.kill(pid, 0)
                        os.kill(pid, 9)
                        return f"hang: child {pid} of the wrapper still runs", None
                    except ProcessLookupError:
                        pass
                return None, f"{mode}: FAIL {code}"
            return run

        for mode, (role, code) in MUTATIONS.items():
            case(mutation(mode, role, code))

        def timed(function):
            started = time.monotonic()
            failure, summary = function()
            return failure, summary, time.monotonic() - started

        # The cases are independent runs of the comparator. The two full-stream cases come
        # first, so that they run beside the short cases. The results print in case order.
        started = time.monotonic()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            for failure, summary, seconds in pool.map(timed, cases):
                if failure:
                    failures += 1
                    print(f"FAIL {failure}", flush=True)
                else:
                    print(f"ok   {summary} ({seconds:.1f} s)", flush=True)
        elapsed = time.monotonic() - started
    assert len(cases) == len(MUTATIONS) + len(rust_modes) + 5
    print(f"{len(cases) + 1} cases, {failures} failures, {elapsed:.0f} s with {jobs} parallel cases")
    return 1 if failures else 0

if __name__ == "__main__":
    sys.exit(main())
