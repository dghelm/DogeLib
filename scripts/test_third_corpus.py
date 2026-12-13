#!/usr/bin/env python3
"""Self-test of the third-program mode of `conformance.py compare` and `negative_corpus.py compare`.

Usage:
  python3 -I scripts/test_third_corpus.py

The test needs no oracle, no harness and no download. Stand-in programs answer for the oracle, the
Core harness and the third program, with made responses in the form of each. The range is three
made blocks at heights 9,001 to 9,003, in the place of the short range. The groups are a group of
block cases and a group of header cases, with made expectations of their sites.

- `conformance.py compare`: a correct third program passes with complete coverage, also on the
  records of a recorded run. A changed block record and a changed start digest fail and name the
  third program, and the results checker fails on the changed record. Without `block.validate`
  the run fails with no compared result. `--write-expected` with a third program is an error.
  SIGTERM to the command while the third program or a reference stalls ends the run with the
  summary, and no stand-in remains. A declined range request counts as `unsupported_capability`,
  its checks are unavailable and the run is partial. A declined request of another form fails.
- `negative_corpus.py compare`: a correct third program passes with complete coverage. A changed
  reason fails the site and the ordinary checker, and the checker with `--verdict-only` passes.
  A changed change digest, a changed number of coins at the end and a missing block record fail
  both modes. A changed rejected position of a header case fails the site and the checker. Without
  `block.validate` the block group is listed as omitted and the run is partial. Without either
  operation the run fails with no compared result. A declined case counts as
  `unsupported_capability`, its site and the checkers of its group are unavailable and the run is
  partial. A declined case of another form fails. A third program that does not answer fails at
  the time limit, and no stand-in remains.

The comparison of the groups also checks that every site of the corpus has a case (section 8.4 of
design record 0013). The made groups have only three sites, so the driver of this test replaces
that check with an empty list. scripts/test_negative_corpus.py tests the check.
"""

import hashlib
import json
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LABEL = "made-third/1"
HEIGHTS = (9001, 9002, 9003)
FAILURES = []

STAND_IN = r'''#!/usr/bin/env python3
import json, sys, time
ROLE, MODE, ANSWERS = %r, %r, %r
if "--version" in sys.argv[1:]:
    print(json.dumps({"format": "%s"}))
    sys.exit(0)

def range_answer(request):
    heights = []
    with open(request["blocks_file"], "rb") as stream:
        while head := stream.read(8):
            heights.append(int.from_bytes(head[:4], "little"))
            stream.seek(int.from_bytes(head[4:], "little"), 1)
    blocks = [{"height": h, "hash_hex": "%%064x" %% h, "hash_display": "%%064x" %% h, "valid": True,
               "reject_reason": None, "dos": None, "reject_code": None, "changes_digest_hex": "11" * 32,
               "spent": 0, "created": 1, "set_digest_hex": None, "set_value": None} for h in heights]
    digest = "22" * 32 if blocks else "44" * 32
    if MODE == "record" and blocks:
        blocks[-1]["changes_digest_hex"] = "33" * 32
    if MODE == "start" and not blocks:
        digest = "55" * 32
    return {"blocks": blocks, "out_of_domain_at": None, "set_digest_hex": digest, "set_coins": 7 + len(blocks),
            "set_value": "0"}

def group_answer(request):
    ok = json.loads(json.dumps(json.load(open(ANSWERS))[request["op"]][int(request["id"].split("-")[1])]))
    case = int(request["id"].split("-")[1])
    if request["op"] == "block.validate":
        if MODE == "reason" and case == 1:
            ok["blocks"][0]["reject_reason"] = "bad-other"
        if MODE == "digest" and case == 0:
            ok["blocks"][0]["changes_digest_hex"] = "66" * 32
        if MODE == "set" and case == 0:
            ok["set_coins"] += 1
        if MODE == "count" and case == 1:
            ok["blocks"] = ok["blocks"][:1]
    elif MODE == "position" and case == 1:
        ok["failed_at"] = 0
    return ok

for line in sys.stdin:
    request = json.loads(line)
    if request["op"] == "oracle.version":
        print(json.dumps({"id": request["id"], "ok": {"format": "%s"}}), flush=True)
        continue
    if MODE == "stall":
        time.sleep(120)
    if ROLE == "third" and MODE in ("decline", "decline-bad") and request["op"] == "block.validate" and (
            request["id"] == "range" or request["id"].split("-")[1:2] == ["1"]):
        ok = {"result": "unsupported", "reason": "made" if MODE == "decline" else 5}
        print(json.dumps({"id": request["id"], "ok": ok}), flush=True)
        continue
    ok = range_answer(request) if "blocks_file" in request else group_answer(request)
    if ROLE == "oracle":
        if request["op"] == "block.header_sequence":
            ok["diagnostic"] = None if ok["valid"] else "made"
        else:
            for record in ok["blocks"]:
                record["diagnostic"] = None if record["valid"] else "made"
    print(json.dumps({"id": request["id"], "ok": ok}), flush=True)
'''

# The comparison of the groups with the coverage check of section 8.4 replaced by an empty list.
NEGATIVE_DRIVER = (f"import sys; sys.path.insert(0, {str(ROOT / 'scripts')!r}); import negative_corpus as nc; "
                   "nc.cover = lambda work: []; sys.exit(nc.main(sys.argv[1:]))")

H = [hashlib.sha256(bytes([i])).hexdigest() for i in range(16)]
SEED_REQUEST = {"op": "block.validate", "mode": "allow_witness", "check_pow": False, "check_merkle_root": True,
                "adjusted_time": 4102444800, "chain": [{"height": 100, "time": 1, "bits": 1}],
                "bip34_ancestor_hex": None, "coins": []}
BLOCK_GROUP = {
    "format": "dogelib-block-cases/1", "group": "made-blocks",
    "seed": {"source": "made-blocks", "height": 101, "hash_display": H[0]}, "request": SEED_REQUEST,
    "cases": [
        {"case": "control", "class": "Control", "site": None, "replace": {}, "blocks_hex": ["00"]},
        {"case": "cb-amount", "class": "Subsidy and coinbase amount", "site": "src/validation.cpp:2001",
         "replace": {}, "blocks_hex": ["01", "00"]},
        {"case": "missing-coin", "class": "Supplied state", "site": "src/validation.cpp:1946",
         "replace": {"coins": []}, "blocks_hex": ["00"]},
    ],
}
HEADER_GROUP = {
    "format": "dogelib-block-cases/1", "group": "made-headers",
    "seed": {"source": "made-headers", "height": None, "hash_display": None},
    "request": {"op": "block.header_sequence", "network": "mainnet", "mode": "base", "adjusted_time": 4102444800,
                "checkpoints_enabled": False, "index": [], "failed_blocks": []},
    "cases": [
        {"case": "control", "class": "Control", "site": None, "replace": {}, "headers": ["00"]},
        {"case": "time-too-new", "class": "Header fields", "site": "src/validation.cpp:3108",
         "replace": {"adjusted_time": 0}, "headers": ["00", "01"]},
    ],
}


def record(i: int, valid: bool, reason: str | None = None) -> dict:
    return {"height": 101, "hash_hex": H[i], "hash_display": H[i], "valid": valid, "reject_reason": reason,
            "dos": None if valid else 100, "reject_code": None if valid else 16,
            "changes_digest_hex": H[i + 8] if valid else None, "spent": 1 if valid else None,
            "created": 2 if valid else None, "set_digest_hex": None, "set_value": None}


def answers() -> dict:
    """The made responses of the harness, by operation and case."""
    def ok(blocks, digest, coins):
        return {"blocks": blocks, "out_of_domain_at": None, "set_digest_hex": digest, "set_coins": coins,
                "set_value": "0"}
    header = {"last_hash": None, "added": [], "marked_failed_child": []}
    return {
        "block.validate": [ok([record(1, True)], H[3], 5),
                           ok([record(2, False, "bad-cb-amount"), record(1, True)], H[3], 5),
                           ok([record(1, False, "bad-txns-inputs-missingorspent")], H[4], 0)],
        "block.header_sequence": [
            {"valid": True, "failed_at": None, "reject_reason": None, "dos": None, "reject_code": None, **header},
            {"valid": False, "failed_at": 1, "reject_reason": "time-too-new", "dos": 0, "reject_code": 16, **header}],
    }


EXPECT = {
    "made-blocks": {"control": {"expected": None},
                    "cb-amount": {"expected": {"site": "bad-cb-amount@2001", "condition": None, "block": 0,
                                               "reason": "bad-cb-amount", "dos": 100, "code": 16}},
                    "missing-coin": {"expected": {"site": "bad-txns-inputs-missingorspent@1946", "condition": None,
                                                  "block": 0, "reason": "bad-txns-inputs-missingorspent",
                                                  "dos": 100, "code": 16}}},
    "made-headers": {"control": {"expected": None},
                     "time-too-new": {"expected": {"site": "time-too-new@3108", "position": 1,
                                                   "reason": "time-too-new", "dos": 0, "code": 16}}},
}


def check(condition: bool, message: str) -> None:
    if not condition:
        FAILURES.append(message)


def stand_in(scratch: Path, role: str, mode: str = "none") -> str:
    path = scratch / f"stand-in-{role}-{mode}.py"
    path.write_text(STAND_IN % (role, mode, str(scratch / "answers.json"), LABEL, LABEL))
    path.chmod(0o755)
    return str(path)


def alive(scratch: Path) -> list[str]:
    """The command lines of the stand-ins of `scratch` that still run."""
    left = []
    for entry in Path("/proc").iterdir():
        if entry.name.isdigit():
            try:
                words = (entry / "cmdline").read_bytes().decode(errors="replace").split("\0")
            except OSError:
                continue
            # The program or the script of the interpreter, not an argument of a driver such as --third.
            if any(word.startswith(str(scratch / "stand-in-")) for word in words[:2]):
                left.append(" ".join(words))
    return left


def third_args(scratch: Path, mode: str, ops: str, summary: Path) -> list[str]:
    return ["--third", stand_in(scratch, "third", mode), "--third-format", LABEL, "--third-ops", ops,
            "--third-summary", str(summary)]


def run(command: list[str], timeout: float = 120) -> tuple[int, str]:
    done = subprocess.run(command, capture_output=True, text=True, timeout=timeout, cwd=ROOT)
    return done.returncode, done.stdout + done.stderr


def read_summary(path: Path) -> dict:
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError):
        return {}


def prop(summary: dict, name: str) -> dict:
    """The counts of property `name` by state."""
    counts = {}
    for entry in summary.get("properties", []):
        if entry["name"] == name:
            counts[entry["state"]] = counts.get(entry["state"], 0) + entry["count"]
    return counts


def codes(summary: dict) -> set[str]:
    return {failure["code"] for failure in summary.get("failures", [])}


# ---------------------------------------------------------------------------
# conformance.py compare


def made_range(directory: Path) -> Path:
    """A range directory with a range request and three made blocks, and a recorded run of its records."""
    (directory / "fixture").mkdir(parents=True, exist_ok=True)
    (directory / "request.json").write_text(json.dumps({"op": "block.validate", "coins": []}))
    (directory / "fixture" / "blocks.bin").write_bytes(
        b"".join(h.to_bytes(4, "little") + (1).to_bytes(4, "little") + b"\0" for h in HEIGHTS))
    recorded = directory.parent / "recorded.json"
    blocks = [{"height": h, "hash_hex": "%064x" % h, "hash_display": "%064x" % h, "valid": True,
               "reject_reason": None, "dos": None, "reject_code": None, "changes_digest_hex": "11" * 32,
               "spent": 0, "created": 1, "set_digest_hex": "77" * 32, "set_value": "5", "diagnostic": None}
              for h in (9000, *HEIGHTS)]
    recorded.write_text(json.dumps({"id": "range", "ok": {"blocks": blocks}}))
    return recorded


def conformance_command(scratch: Path, directory: Path, recorded: Path | None, third: list[str],
                        core: str = "none") -> list[str]:
    command = [sys.executable, "-I", str(ROOT / "scripts/conformance.py"), "compare", "--range", "short",
               "--dir", str(directory)]
    if recorded is not None:
        command += ["--recorded", str(recorded)]
    return command + third + [stand_in(scratch, "oracle"), stand_in(scratch, "core", core)]


def test_conformance(scratch: Path) -> None:
    directory = scratch / "range"
    recorded = made_range(directory)
    summary = scratch / "conformance-summary.json"

    def case(name, mode, ops, want, check_summary, use_recorded=True):
        summary.unlink(missing_ok=True)
        status, output = run(conformance_command(scratch, directory, recorded if use_recorded else None,
                                                 third_args(scratch, mode, ops, summary)))
        got = read_summary(summary)
        check(status == want, f"conformance, {name}: status {status}, expected {want}: {output[-800:]}")
        check(check_summary(got), f"conformance, {name}: summary {json.dumps(got)[:1500]}")
        print(f"conformance, {name}: status {status}")

    case("a correct third program", "none", "block.validate", 0,
         lambda s: s.get("status") == "complete" and s.get("compared") == 2
         and prop(s, "results checker") == {"passed": 1} and prop(s, "records of the recorded run") == {"passed": 1}
         and (directory / "third-results.jsonl").read_text() == (directory / "core-results.jsonl").read_text())
    case("a changed block record", "record", "block.validate", 1,
         lambda s: s.get("status") == "failed" and {"BLOCK_VALIDATE", "RESULTS", "RANGE"} <= codes(s)
         and prop(s, "results checker") == {"failed": 1} and prop(s, "records of the recorded run") == {"failed": 1}
         and any("third" in f["message"] for f in s["failures"]))
    case("a changed start digest", "start", "block.validate", 1,
         lambda s: s.get("status") == "failed" and {"BLOCK_VALIDATE", "RESULTS"} <= codes(s)
         and prop(s, "results checker") == {"failed": 1}, use_recorded=False)
    case("a declined range request", "decline", "block.validate", 0,
         lambda s: s.get("status") == "partial" and s.get("compared") == 1 and not codes(s)
         and s["operations"]["block.validate"]["unsupported_capability"] == 1
         and prop(s, "results checker") == {"unavailable": 1} and prop(s, "records of the recorded run") == {"unavailable": 1})
    case("a declined range request of another form", "decline-bad", "block.validate", 1,
         lambda s: s.get("status") == "failed" and "UNSUPPORTED" in codes(s))
    case("no block.validate", "none", "header.hash", 1,
         lambda s: "THIRD_EMPTY" in codes(s)
         and s["operations"]["block.validate"]["unsupported_operation"] == 2
         and prop(s, "results checker") == {"unavailable": 1})
    status, output = run(conformance_command(scratch, directory, None, third_args(scratch, "none", "block.validate", summary))
                         [:-2] + ["--write-expected", stand_in(scratch, "oracle"), stand_in(scratch, "core")])
    check(status == 2 and "--write-expected" in output, f"conformance, --write-expected with --third: status {status}")
    print(f"conformance, --write-expected with a third program: status {status}")
    for name, third_mode, core_mode in (("the third program stalls", "stall", "none"),
                                        ("the harness stalls", "none", "stall")):
        summary.unlink(missing_ok=True)
        command = conformance_command(scratch, directory, None, third_args(scratch, third_mode, "block.validate", summary),
                                      core_mode)
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=ROOT)
        stalled = f"stand-in-{'third' if third_mode == 'stall' else 'core'}-stall"
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline and not any(stalled in c for c in alive(scratch)):
            time.sleep(0.2)
        began = time.monotonic()
        process.send_signal(signal.SIGTERM)
        try:
            process.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            process.kill()
            process.communicate()
        got = read_summary(summary)
        check(process.returncode == 1 and time.monotonic() - began < 20,
              f"conformance, SIGTERM when {name}: status {process.returncode}")
        check(got.get("status") == "failed" and "INTERRUPTED" in codes(got),
              f"conformance, SIGTERM when {name}: summary {json.dumps(got)[:600]}")
        check(not alive(scratch), f"conformance, SIGTERM when {name}: a stand-in remains: {alive(scratch)}")
        print(f"conformance, SIGTERM when {name}: status {process.returncode}")


# ---------------------------------------------------------------------------
# negative_corpus.py compare


def made_work(work: Path) -> None:
    for sub in ("groups", "expect"):
        (work / sub).mkdir(parents=True, exist_ok=True)
    for group in (BLOCK_GROUP, HEADER_GROUP):
        (work / "groups" / f"{group['group']}.json").write_text(json.dumps(group))
        (work / "expect" / f"{group['group']}.json").write_text(json.dumps(EXPECT[group["group"]]))


def test_negative(scratch: Path) -> None:
    work = scratch / "negative"
    made_work(work)
    summary = scratch / "negative-summary.json"
    both = "block.validate,block.header_sequence"

    def case(name, mode, ops, want, check_summary, timeout=None):
        summary.unlink(missing_ok=True)
        command = [sys.executable, "-I", "-c", NEGATIVE_DRIVER, "compare", "--work", str(work)]
        if timeout is not None:
            command += ["--timeout", str(timeout)]
        command += third_args(scratch, mode, ops, summary) + [stand_in(scratch, "oracle"), stand_in(scratch, "core")]
        status, output = run(command)
        got = read_summary(summary)
        check(status == want, f"negative corpus, {name}: status {status}, expected {want}: {output[-800:]}")
        check(check_summary(got), f"negative corpus, {name}: summary {json.dumps(got)[:1500]}")
        check(not alive(scratch), f"negative corpus, {name}: a stand-in remains: {alive(scratch)}")
        print(f"negative corpus, {name}: status {status}")

    case("a correct third program", "none", both, 0,
         lambda s: s.get("status") == "complete" and s.get("compared") == 5
         and prop(s, "sites of the cases") == {"passed": 5} and prop(s, "case checker") == {"passed": 2}
         and prop(s, "case checker, verdict only") == {"passed": 2})
    case("a changed reason", "reason", both, 1,
         lambda s: {"BLOCK_VALIDATE", "SITE", "RESULTS"} <= codes(s)
         and prop(s, "sites of the cases") == {"passed": 4, "failed": 1}
         and prop(s, "case checker") == {"passed": 1, "failed": 1}
         and prop(s, "case checker, verdict only") == {"passed": 2})
    for name, mode in (("a changed change digest", "digest"), ("a changed number of coins", "set"),
                       ("a missing block record", "count")):
        case(name, mode, both, 1,
             lambda s: "BLOCK_VALIDATE" in codes(s) and prop(s, "case checker").get("failed") == 1
             and prop(s, "case checker, verdict only").get("failed") == 1 if mode != "count" else
             "BLOCK_VALIDATE" in codes(s) and "RESULTS" in codes(s))
    case("a changed rejected position", "position", both, 1,
         lambda s: {"SITE", "RESULTS"} <= codes(s) and prop(s, "sites of the cases").get("failed") == 1
         and prop(s, "case checker").get("failed") == 1)
    case("a declined case", "decline", both, 0,
         lambda s: s.get("status") == "partial" and s.get("compared") == 4 and not codes(s)
         and s["operations"]["block.validate"]["unsupported_capability"] == 1
         and prop(s, "sites of the cases") == {"passed": 4, "unavailable": 1}
         and prop(s, "case checker") == {"passed": 1, "unavailable": 1})
    case("a declined case of another form", "decline-bad", both, 1,
         lambda s: s.get("status") == "failed" and "UNSUPPORTED" in codes(s))
    case("no block.validate", "none", "block.header_sequence", 0,
         lambda s: s.get("status") == "partial" and s["workload"].get("omitted_groups") == ["made-blocks"]
         and s["operations"]["block.validate"]["unsupported_operation"] == 3
         and prop(s, "case checker") == {"passed": 1, "unavailable": 1})
    case("neither operation", "none", "header.hash", 1,
         lambda s: "THIRD_EMPTY" in codes(s)
         and s["workload"].get("omitted_groups") == ["made-blocks", "made-headers"])
    case("a third program that does not answer", "stall", both, 1,
         lambda s: "TIMEOUT" in codes(s) and s["operations"]["block.validate"]["not_run"] == 3
         and prop(s, "case checker") == {"unavailable": 2}, timeout=5)


def main() -> int:
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        (scratch / "answers.json").write_text(json.dumps(answers()))
        test_conformance(scratch)
        test_negative(scratch)
        left = alive(scratch)
    for failure in FAILURES:
        print(f"FAIL: {failure}")
    if FAILURES or left:
        print(f"FAIL: {len(FAILURES)} failures; stand-ins left: {left}")
        return 1
    print("PASS: the third-program mode of the conformance and negative-corpus comparisons")
    return 0


if __name__ == "__main__":
    sys.exit(main())
