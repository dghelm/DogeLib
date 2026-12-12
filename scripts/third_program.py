"""The third program of the comparison drivers: arguments, identity, projection and coverage.

A comparison driver runs the Lean oracle and the Core harness as references, and can add one
third program that answers some operations of the protocol of docs/oracle.md. The caller declares
those operations with --third-ops. The driver keeps every check of the two references, sends the
third program only requests of the declared operations, and compares each third response with the
references. This module holds the parts that every driver shares:

- `add_arguments` and `from_arguments`: the four arguments --third, --third-format, --third-ops
  and --third-summary, which a caller gives together or not at all;
- `Third.handshake`: the identity of the third program, through --version and `oracle.version`;
- `Third.run`: one bounded run of the third program on a list of requests;
- `project` and `judge`: the projection of a third response onto the Core comparison fields,
  and its comparison with the two references;
- `Coverage` and `Third.finish`: per-operation coverage, the machine summary and the exit status.

docs/core-harness.md, "The third program", gives the contract. No expected value comes from
this module: every comparison uses the references or an independent expectation of a driver.
"""

import hashlib
import json
import os
import pathlib
import select
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import children  # noqa: E402

SUMMARY_FORMAT = "dogelib-third-comparison/1"

# The operations of the table "Operations" in docs/oracle.md. scripts/test_third_program.py
# checks that the two lists are equal.
OPERATIONS = frozenset({
    "auxpow.check", "block.check", "block.check_pow", "block.check_version", "block.contextual_check",
    "block.contextual_check_body", "block.header.read", "block.header_sequence", "block.subsidy",
    "block.validate", "block.version_bits_state", "compactsize.encode", "compactsize.read",
    "hash.hash160", "hash.ripemd160", "hash.sha1", "header.encode", "header.hash", "header.read",
    "merkle.branch", "merkle.compute", "merkle.partial_tree_build", "merkle.partial_tree_extract",
    "merkle.root_from_branch", "oracle.version", "pubkey.verify", "script.eval", "script.read_op",
    "script.verify_legacy", "scrypt.hash", "sighash.legacy", "tx.check", "tx.decode_base",
    "tx.decode_witness", "tx.read_base", "tx.read_witness", "work.calculate_next", "work.get_compact",
    "work.next", "work.set_compact",
})

# The outcomes of one third request. They partition the requests of an operation and a phase.
OUTCOMES = ("unsupported_operation", "reference_excluded", "not_run", "unsupported_capability", "compared")
PAIRS = ("lean_core", "lean_third", "core_third")

# Operations whose `ok` object has a Lean-only `diagnostic`. The value says how it relates to the verdict.
DIAGNOSTICS = {
    "tx.check": "null_when_valid",
    "block.check": "null_when_valid",
    "block.contextual_check_body": "string_when_rejected",
    "block.contextual_check": "any",
    "auxpow.check": "any",
    "block.check_pow": "any",
    "block.check_version": "any",
    "block.header_sequence": "any",
    "merkle.partial_tree_extract": "null_when_extracted",
}

# The number of failure lines that a run prints in full. The summary counts every failure.
MAX_REPORTS = 10
# The number of failures that the summary lists one by one.
MAX_LISTED = 200


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def is_hex(value) -> bool:
    return isinstance(value, str) and len(value) % 2 == 0 and all(c in "0123456789abcdefABCDEF" for c in value)


def json_equal(a, b) -> bool:
    """Equality of JSON values. Unlike Python's `==`, `true` is not `1` and `1.0` is not `1`."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(json_equal(x, y) for x, y in zip(a, b))
    return a == b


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


# ---------------------------------------------------------------------------
# Arguments


class Usage(Exception):
    """An invalid invocation, operation declaration or configuration: exit status 2."""


def add_arguments(parser) -> None:
    group = parser.add_argument_group(
        "third program",
        "Compare a third program with both references on the operations that it declares. "
        "Give the four arguments together (docs/core-harness.md, \"The third program\").")
    group.add_argument("--third", metavar="PATH", help="the executable of the third program, not shell text")
    group.add_argument("--third-format", metavar="LABEL",
                       help="the format that the third program reports for --version and oracle.version")
    group.add_argument("--third-ops", metavar="OP[,OP...]",
                       help="the operations of docs/oracle.md that the third program implements")
    group.add_argument("--third-summary", metavar="FILE", help="the file of the machine summary")


def parse_operations(text: str) -> list[str]:
    """The declared operations, in the order given. Raises Usage for an empty, repeated or unknown name."""
    names = text.split(",")
    for name in names:
        if not name:
            raise Usage("--third-ops has an empty operation name")
        if name not in OPERATIONS:
            raise Usage(f"--third-ops names {name!r}, which is not an operation of docs/oracle.md")
    repeated = sorted({name for name in names if names.count(name) > 1})
    if repeated:
        raise Usage(f"--third-ops repeats {', '.join(repeated)}")
    return names


def from_arguments(parser, args, driver: str, workload: dict | None = None, legacy: bool = False):
    """The `Third` of the parsed arguments, or None when the caller gave none of the four.

    An invalid combination ends the program with status 2 through `parser.error`. `legacy` is true
    when the driver also received a legacy third-program flag, which cannot combine with --third."""
    given = [args.third, args.third_format, args.third_ops, args.third_summary]
    if not any(v is not None for v in given):
        return None
    try:
        if legacy:
            raise Usage("--third cannot combine with a legacy third-program flag such as --rust-compactsize")
        if not all(v is not None for v in given):
            raise Usage("--third, --third-format, --third-ops and --third-summary go together")
        # An absolute path, so that `./peer` does not become `peer`, which Popen looks up in PATH.
        program = pathlib.Path(os.path.abspath(args.third))
        if not program.is_file() or not os.access(program, os.X_OK):
            raise Usage(f"--third {args.third} is not an executable file")
        if not args.third_format:
            raise Usage("--third-format is empty")
        operations = parse_operations(args.third_ops)
        summary = pathlib.Path(args.third_summary)
        if not summary.parent.is_dir():
            raise Usage(f"--third-summary {args.third_summary}: the directory does not exist")
    except Usage as error:
        parser.error(str(error))
    return Third(str(program), args.third_format, operations, summary, driver=driver, workload=workload)


# ---------------------------------------------------------------------------
# Processes


class ProcessFailure(Exception):
    def __init__(self, code: str, message: str):
        super().__init__(message)
        self.code = code


def run_program(program: str, args: list[str], data: str, timeout: float) -> str:
    """Run `program` with `data` on standard input and return its standard output.

    The program starts through `children.spawn`, in a session of its own, so the caller runs inside
    `children.guard`. On every exit path `children.run` kills its process group and reaps it, so no
    child that it started remains. A recorded signal raises `children.Stopped` at a checkpoint."""
    try:
        done = children.run([program, *args], data=data, timeout=timeout, text=True)
    except subprocess.TimeoutExpired:
        raise ProcessFailure("TIMEOUT", f"{program} did not finish within {timeout} seconds")
    except OSError as error:
        raise ProcessFailure("EXIT", f"{program} did not start: {type(error).__name__}: {error}")
    if done.returncode != 0:
        raise ProcessFailure("EXIT", f"{program} exited with status {done.returncode}: {done.stderr.strip()[:500]}")
    return done.stdout


def run_stream(program: str, requests: list[dict], timeout: float, args: list[str] | None = None) -> list[dict]:
    """The responses of `program` to `requests`, one per request, with the ids checked in order."""
    data = "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n" for r in requests)
    lines = run_program(program, args or [], data, timeout).splitlines()
    if len(lines) != len(requests):
        raise ProcessFailure("COUNT", f"{program}: {len(lines)} responses to {len(requests)} requests")
    responses = []
    for req, line in zip(requests, lines):
        try:
            resp = json.loads(line)
        except json.JSONDecodeError:
            raise ProcessFailure("MALFORMED", f"{program}: response to {req['id']} is not JSON: {line[:200]}")
        if not isinstance(resp, dict):
            raise ProcessFailure("MALFORMED", f"{program}: response to {req['id']} is not an object: {line[:200]}")
        if not json_equal(resp.get("id"), req["id"]):
            raise ProcessFailure("ID", f"{program}: expected id {json.dumps(req['id'])}, got {json.dumps(resp.get('id'))}")
        responses.append(resp)
    return responses


class Session:
    """One persistent process of a program that answers one request per line, as the subsidy-seed
    driver keeps its references. It starts through `children.spawn`, in a session of its own, so the
    caller runs inside `children.guard`. Each answer has its own time limit, and every read waits in
    slices with a checkpoint, and so does every write. `close` kills the process group and reaps
    the process. Output after the last answer is a fault, which `close` records in `trailing`."""

    def __init__(self, program: str, args: list[str] | None = None):
        self.program = program
        try:
            self.child = children.spawn([program, *(args or [])], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL)
        except OSError as error:
            raise ProcessFailure("EXIT", f"{program} did not start: {type(error).__name__}: {error}")
        self.buffer = b""
        self.trailing = None
        # Writes go straight to the pipe, without blocking, so that a program that stops reading
        # cannot hold the driver past its time limit or a signal.
        os.set_blocking(self.child.stdin.fileno(), False)

    def write(self, data: bytes, end: float, timeout: float) -> None:
        """Write `data` to the program by `end`, in slices with a checkpoint."""
        descriptor = self.child.stdin.fileno()
        while data:
            children.checkpoint()
            left = end - time.monotonic()
            if left <= 0:
                raise ProcessFailure("TIMEOUT", f"{self.program} did not read its request within {timeout} seconds")
            _, ready, _ = select.select([], [descriptor], [], min(children.SLICE, left))
            if not ready:
                continue
            try:
                data = data[os.write(descriptor, data):]
            except BlockingIOError:
                continue
            except OSError:
                raise ProcessFailure("EXIT", f"{self.program} ended with status {self.child.poll()} "
                                             f"before it read its request")

    def ask(self, request: dict, timeout: float) -> dict:
        """The response to `request`, with its id checked. The write and the answer share `timeout`."""
        end = time.monotonic() + timeout
        self.write((json.dumps(request, sort_keys=True, separators=(",", ":")) + "\n").encode(), end, timeout)
        descriptor = self.child.stdout.fileno()
        while b"\n" not in self.buffer:
            children.checkpoint()
            left = end - time.monotonic()
            if left <= 0:
                raise ProcessFailure("TIMEOUT", f"{self.program} did not answer within {timeout} seconds")
            ready, _, _ = select.select([descriptor], [], [], min(children.SLICE, left))
            if ready:
                chunk = os.read(descriptor, 1 << 20)
                if not chunk:
                    status = children.wait(self.child, 5)
                    raise ProcessFailure("EXIT", f"{self.program} ended with status {status} before it answered")
                self.buffer += chunk
        line, self.buffer = self.buffer.split(b"\n", 1)
        try:
            response = json.loads(line)
        except ValueError:
            raise ProcessFailure("MALFORMED", f"{self.program}: response to {request['id']} is not JSON: {line[:200]!r}")
        if not isinstance(response, dict):
            raise ProcessFailure("MALFORMED", f"{self.program}: response to {request['id']} is not an object")
        if not json_equal(response.get("id"), request["id"]):
            raise ProcessFailure("ID", f"{self.program}: expected id {json.dumps(request['id'])}, "
                                       f"got {json.dumps(response.get('id'))}")
        return response

    def close(self, grace: float = 5) -> int | None:
        """Close standard input, read the rest of the output for up to `grace` seconds, then kill the
        group and reap the process. Returns its exit status, or None when it had to be killed.

        Bytes after the last answer, even part of a line, set `trailing` to a message. A run that
        reads `trailing` treats it as a fault of the program."""
        status = None
        try:
            self.child.stdin.close()
        except OSError:
            pass
        try:
            # After a recorded signal the process is killed at once. The signal still stops the run
            # at the caller's next checkpoint.
            if not children.stopped():
                rest = self.drain(time.monotonic() + grace)
                if rest is not None:
                    status = children.wait(self.child, max(0.0, grace))
                surplus = self.buffer + (rest or b"")
                if surplus.strip():
                    self.trailing = f"{self.program} wrote output after its last answer: {surplus[:200]!r}"
        except (subprocess.TimeoutExpired, children.Stopped):
            status = None
        finally:
            children.reap(self.child)
        return status

    def drain(self, end: float) -> bytes | None:
        """The output until its end, read in slices with a checkpoint, or None at `end`."""
        descriptor, rest = self.child.stdout.fileno(), b""
        while True:
            children.checkpoint()
            left = end - time.monotonic()
            if left <= 0:
                return None
            ready, _, _ = select.select([descriptor], [], [], min(children.SLICE, left))
            if ready:
                chunk = os.read(descriptor, 1 << 20)
                if not chunk:
                    return rest
                rest += chunk


# ---------------------------------------------------------------------------
# Projection


def diagnostic_fault(rule: str, ok: dict, value) -> str | None:
    """A fault of a supplied diagnostic, or None. `rule` is a value of DIAGNOSTICS."""
    if value is not None and not isinstance(value, str):
        return "diagnostic must be a string or null"
    if rule == "null_when_valid" and (value is None) != (ok.get("valid") is True):
        return "diagnostic must be null exactly when the verdict is valid"
    if rule == "string_when_rejected" and ok.get("valid") is False and value is None:
        return "diagnostic must be a string on a rejection"
    if rule == "null_when_extracted" and (value is None) != (ok.get("extracted") is True):
        return "diagnostic must be null exactly when extracted is true"
    return None


def redraws_fault(req: dict, redraws) -> str | None:
    """The rule of `oracle_subsidy.compare` for the Lean redraw counts, on a supplied list."""
    from oracle_subsidy import FIRST_SIMPLIFIED
    cases = req["cases"]
    if not isinstance(redraws, list) or len(redraws) != len(cases):
        return "redraws must have one entry for each case"
    for entry, count in zip(cases, redraws):
        fixed = entry["height"] >= FIRST_SIMPLIFIED
        if (count is not None) == fixed or (not fixed and (type(count) is not int or count < 0)):
            return f"malformed redraw count {count!r} at height {entry['height']}"
    return None


def project(req: dict, resp: dict) -> tuple[dict, str | None, dict]:
    """The third response with its optional metadata checked and removed, a fault or None, and notes.

    The projection is the Core comparison projection of docs/core-harness.md. A supplied Lean-only
    `diagnostic` (also in the block records of `block.validate`), `redraws` and `boost_version` of
    `block.subsidy` and `preimage_hex` of `sighash.legacy` are checked before their removal. Every
    other field stays, so an unknown field fails the comparison that follows."""
    notes = {}
    ok = resp.get("ok")
    if not isinstance(ok, dict):
        return resp, None, notes
    op = req["op"]
    ok = dict(ok)
    if op in DIAGNOSTICS and "diagnostic" in ok:
        fault = diagnostic_fault(DIAGNOSTICS[op], ok, ok["diagnostic"])
        if fault:
            return resp, fault, notes
        notes["diagnostics"] = 1
        notes["diagnostic_values"] = [ok.pop("diagnostic")]
    elif op == "block.validate" and isinstance(ok.get("blocks"), list):
        records, values = [], []
        for record in ok["blocks"]:
            if isinstance(record, dict) and "diagnostic" in record:
                rule = "string_when_rejected"
                fault = diagnostic_fault(rule, record, record["diagnostic"])
                if fault:
                    return resp, f"block record at height {record.get('height')}: {fault}", notes
                values.append(record["diagnostic"])
                record = {k: v for k, v in record.items() if k != "diagnostic"}
            records.append(record)
        ok["blocks"] = records
        if values:
            notes["diagnostics"] = len(values)
            notes["diagnostic_values"] = values
    elif op == "block.subsidy":
        if "redraws" in ok:
            fault = redraws_fault(req, ok["redraws"])
            if fault:
                return resp, fault, notes
            notes["redraws"] = ok.pop("redraws")
        if "boost_version" in ok:
            if not isinstance(ok["boost_version"], str):
                return resp, "boost_version must be a string", notes
            notes["boost_version"] = ok.pop("boost_version")
    elif op == "sighash.legacy" and "preimage_hex" in ok:
        preimage = ok.pop("preimage_hex")
        if ok.get("plan") != "hash_bytes":
            return resp, "preimage_hex is only for plan hash_bytes", notes
        if not is_hex(preimage):
            return resp, "preimage_hex is not a string of hexadecimal digits", notes
        if not isinstance(ok.get("digest_hex"), str) or sha256d(bytes.fromhex(preimage)).hex() != ok["digest_hex"]:
            return resp, "preimage_hex does not hash to the digest", notes
        notes["preimages"] = 1
    return {**resp, "ok": ok}, None, notes


# ---------------------------------------------------------------------------
# Comparison


class Judgement:
    """The outcome of one third response: `outcome` is a value of OUTCOMES, `pairs` maps each
    compared pair to whether it passed, and `failure` is a code and a message or None."""

    def __init__(self, outcome: str, pairs: dict | None = None, failure: tuple[str, str] | None = None,
                 notes: dict | None = None):
        self.outcome = outcome
        self.pairs = pairs or {}
        self.failure = failure
        self.notes = notes or {}


def compare_subsidy(req: dict, lean: dict, core: dict, third: dict, name: str) -> Judgement:
    """`block.subsidy` with the third program's metadata already removed: the subsidies only."""
    from oracle_subsidy import in_range, EXPECTATIONS, key
    ok = third.get("ok")
    if set(third) != {"id", "ok"} or not isinstance(ok, dict) or set(ok) != {"subsidies"}:
        return Judgement("compared", {"lean_third": False, "core_third": False},
                         ("SUBSIDY", f"{name} must return subsidies, with optional redraws and boost_version"))
    subsidies = ok["subsidies"]
    if not isinstance(subsidies, list) or len(subsidies) != len(req["cases"]):
        return Judgement("compared", {"lean_third": False, "core_third": False},
                         ("SUBSIDY", f"{name} must return one subsidy for each case"))
    for entry, subsidy in zip(req["cases"], subsidies):
        if not in_range(entry["height"], subsidy):
            return Judgement("compared", {"lean_third": False, "core_third": False},
                             ("SUBSIDY", f"{name} returned {subsidy!r} at height {entry['height']}, outside Core's range"))
    pairs = {}
    for pair, reference in (("lean_third", lean), ("core_third", core)):
        values = reference.get("ok", {}).get("subsidies") if isinstance(reference.get("ok"), dict) else None
        if isinstance(values, list):
            pairs[pair] = json_equal(values, subsidies)
    failure = None
    for pair, passed in pairs.items():
        if not passed:
            reference = lean if pair == "lean_third" else core
            index = next((i for i, (a, b) in enumerate(zip(reference["ok"]["subsidies"], subsidies)) if a != b), 0)
            failure = ("SUBSIDY", f"{pair}: case {index}, height {req['cases'][index]['height']}: "
                                  f"{pair.split('_')[0]} {reference['ok']['subsidies'][index]}, {name} {subsidies[index]}")
            break
    expected = EXPECTATIONS.get(key(req))
    if failure is None and expected is not None and subsidies != expected:
        failure = ("SUBSIDY", f"{name} disagrees with the independent expectation")
        pairs = {pair: False for pair in pairs}
    if not pairs:
        return Judgement("reference_excluded")
    return Judgement("compared", pairs, failure)


def core_equal(req: dict, core: dict, third: dict) -> tuple[str, str] | None:
    """Compare two responses in the Core projection: equal JSON values, with the exclusions of the
    reference comparison. Both responses are already projected."""
    if req["op"] == "block.header_sequence" and isinstance(core.get("ok"), dict) and isinstance(third.get("ok"), dict):
        from oracle_header_sequence import exclude_marks, well_shaped
        if not well_shaped(third["ok"]):
            return "HEADER_SEQUENCE", "malformed sequence verdict"
        if exclude_marks(req, core["ok"]):
            def without_marks(r):
                return {**r, "ok": {k: v for k, v in r["ok"].items() if k != "marked_failed_child"}}
            core, third = without_marks(core), without_marks(third)
    if not json_equal(core, third):
        code = {"block.header_sequence": "HEADER_SEQUENCE"}.get(req["op"], "MISMATCH")
        return code, f"first difference at {first_difference(core, third)}"
    return None


def is_unsupported(resp: dict) -> bool:
    return isinstance(resp.get("ok"), dict) and resp["ok"].get("result") == "unsupported"


# The operations whose unsupported answer has the reasons and fields of the Script adapter.
SCRIPT_OPERATIONS = ("script.eval", "script.verify_legacy")


def declined(req: dict, resp: dict) -> tuple[bool, str | None]:
    """Whether a third response declines `req`, and the fault of its form or None.

    A third program can decline one request of any declared operation with an `ok` object whose
    `result` is `unsupported`. For `script.eval` and `script.verify_legacy` the answer has the
    reasons and fields of the Script adapter (`oracle_script.validate_eval`). For every other
    operation the response is `{"id": ..., "ok": {"result": "unsupported"}}`, with an optional
    string `reason` in `ok`. A well-formed answer counts as `unsupported_capability`: no pair is
    compared, and it shows nothing about the third program on that request."""
    if not is_unsupported(resp):
        return False, None
    if req["op"] in SCRIPT_OPERATIONS:
        from oracle_script import validate_eval
        return True, validate_eval(req, resp, True)
    ok = resp["ok"]
    if set(resp) != {"id", "ok"}:
        return True, "an unsupported answer has the fields id and ok only"
    if not set(ok) <= {"result", "reason"}:
        return True, "an unsupported answer has the fields result and reason only in ok"
    if "reason" in ok and not isinstance(ok["reason"], str):
        return True, "the reason of an unsupported answer must be a string"
    return True, None


def is_outside_model(resp: dict) -> bool:
    """True for the oracle's documented error `outside_model` of `block.validate` (docs/oracle.md)."""
    error = resp.get("error")
    return isinstance(error, dict) and error.get("kind") == "block_validate" and error.get("reason") == "outside_model"


def reference_compare(req: dict, lean: dict, other: dict, name: str) -> tuple[str, str] | None:
    """The reference comparison of scripts/compare_core.py: an oracle response against a response in
    the Core projection, with every independent expectation that the driver registered."""
    import compare_core
    return compare_core.compare(req, lean, other, name)


def judge(req: dict, lean: dict, core: dict, third: dict, compare, name: str = "third") -> Judgement:
    """Compare the third response to `req` with the responses of the two references.

    `compare` is `compare_core.compare`, the reference comparison of an oracle response with a
    response in the Core projection. `core` is the harness's response to the request that the third
    program also received. Returns a Judgement.

    An unsupported answer (`declined`) of a well-formed shape is `unsupported_capability`, and one
    of another shape fails. The form is checked on the response as the third program wrote it,
    before the projection removes any optional metadata."""
    unsupported, fault = declined(req, third)
    if unsupported:
        if fault:
            code = "SCRIPT_RESULT" if req["op"] in SCRIPT_OPERATIONS else "UNSUPPORTED"
            return Judgement("compared", {"lean_third": False, "core_third": False}, (code, f"{name}: {fault}"))
        return Judgement("unsupported_capability")
    projected, fault, notes = project(req, third)
    if fault:
        return Judgement("compared", {"lean_third": False, "core_third": False}, ("THIRD_PROJECTION", fault), notes)
    if isinstance(projected.get("error"), dict) and projected["error"].get("kind") == "request":
        return Judgement("compared", {"lean_third": False, "core_third": False},
                         ("REQUEST_ERROR", f"{name} rejected the request: {projected['error'].get('message')}"), notes)
    if req["op"] == "block.subsidy":
        judgement = compare_subsidy(req, lean, core, projected, name)
        judgement.notes = notes
        return judgement
    if req["op"] in SCRIPT_OPERATIONS:
        from oracle_script import validate_eval
        if is_unsupported(lean):
            # Lean supplies no verdict, so only Core and the third program are compared.
            error = validate_eval(req, projected, False) if "ok" in projected else None
            failure = ("SCRIPT_RESULT", f"{name}: {error}") if error else core_equal(req, core, projected)
            notes = {**notes, "lean_no_verdict": 1}
            return Judgement("compared", {"core_third": failure is None}, failure, notes)
    if req["op"] == "block.validate" and is_outside_model(lean):
        # The oracle documents the request as outside its model and gives no verdict, so only Core
        # and the third program are compared.
        failure = core_equal(req, core, projected)
        if failure:
            failure = (failure[0], f"core_third: {failure[1]}")
        return Judgement("compared", {"core_third": failure is None}, failure, {**notes, "lean_no_verdict": 1})
    pairs = {}
    failure = compare(req, lean, projected, name)
    pairs["lean_third"] = failure is None
    core_failure = core_equal(req, core, projected)
    pairs["core_third"] = core_failure is None
    if failure:
        failure = (failure[0], f"lean_third: {failure[1]}")
    elif core_failure:
        failure = (core_failure[0], f"core_third: {core_failure[1]}")
    return Judgement("compared", pairs, failure, notes)


# ---------------------------------------------------------------------------
# Coverage


def empty_counts() -> dict:
    counts = {"available": 0, **{outcome: 0 for outcome in OUTCOMES}, "passed": 0, "failed": 0}
    counts["pairs"] = {pair: {"compared": 0, "passed": 0, "failed": 0} for pair in PAIRS}
    return counts


class Coverage:
    """Counts by operation and phase. The phases include `stream` and the auxiliary phases of a
    driver, such as `composition`, `adapter_limits`, `issuance`, `property` or `twin`."""

    def __init__(self, declared: list[str]):
        self.declared = list(declared)
        self.rows = {}
        self.work = {}
        self.properties = []
        self.metadata = {}

    def row(self, op: str, phase: str) -> dict:
        return self.rows.setdefault(op, {}).setdefault(phase, empty_counts())

    def count(self, op: str, phase: str, outcome: str, pairs: dict | None = None, failed: bool = False,
              number: int = 1) -> None:
        """Count `number` requests with one outcome. A compared request passes unless `failed`."""
        row = self.row(op, phase)
        row["available"] += number
        row[outcome] += number
        if outcome == "compared":
            row["failed" if failed else "passed"] += number
        for pair, passed in (pairs or {}).items():
            entry = row["pairs"][pair]
            entry["compared"] += number
            entry["passed" if passed else "failed"] += number

    def baseline(self, op: str, phase: str, passed: bool) -> None:
        """One comparison of the two references, outside the third partition."""
        entry = self.row(op, phase)["pairs"]["lean_core"]
        entry["compared"] += 1
        entry["passed" if passed else "failed"] += 1

    def add_work(self, op: str, phase: str, name: str, number: int) -> None:
        """Nested work of a request, such as block records or seed cases."""
        work = self.work.setdefault(op, {}).setdefault(phase, {})
        work[name] = work.get(name, 0) + number

    def property(self, name: str, state: str, reason: str = "", number: int = 1) -> None:
        """A property group of a driver: `state` is `passed`, `failed` or `unavailable`."""
        for entry in self.properties:
            if entry["name"] == name and entry["state"] == state and entry["reason"] == reason:
                entry["count"] += number
                return
        self.properties.append({"name": name, "state": state, "reason": reason, "count": number})

    def note_metadata(self, op: str, notes: dict) -> None:
        """Record supplied metadata by operation, without a claim that programs agree on it."""
        if not notes:
            return
        entry = self.metadata.setdefault(op, {})
        for key in ("diagnostics", "preimages", "lean_no_verdict"):
            if key in notes:
                entry[key] = entry.get(key, 0) + notes[key]
        if "redraws" in notes:
            values = [v for v in notes["redraws"] if isinstance(v, int)]
            entry["redraw_cases"] = entry.get("redraw_cases", 0) + len(values)
            entry["largest_redraws"] = max([entry.get("largest_redraws", 0), *values])
        if "boost_version" in notes:
            labels = set(entry.get("boost_versions", []))
            labels.add(notes["boost_version"])
            entry["boost_versions"] = sorted(labels)

    def operations(self) -> dict:
        """One entry per operation of the workload and per declared operation, with its phases."""
        result = {}
        for op in sorted(set(self.rows) | set(self.declared)):
            total = empty_counts()
            phases = {}
            for phase, row in sorted(self.rows.get(op, {}).items()):
                phases[phase] = {**row, "pairs": {k: dict(v) for k, v in row["pairs"].items()}}
                if op in self.work and phase in self.work[op]:
                    phases[phase]["work"] = dict(self.work[op][phase])
                for key in ("available", *OUTCOMES, "passed", "failed"):
                    total[key] += row[key]
                for pair in PAIRS:
                    for key in ("compared", "passed", "failed"):
                        total["pairs"][pair][key] += row["pairs"][pair][key]
            result[op] = {**total, "declared": op in self.declared, "phases": phases}
            if op in self.metadata:
                result[op]["metadata"] = dict(self.metadata[op])
        return result

    def compared(self) -> int:
        return sum(row["compared"] for phases in self.rows.values() for row in phases.values())

    def table(self, reasons: bool = True) -> list[str]:
        """The human coverage table: one line per operation and phase. Without `reasons`, each
        property line gives its name, count and state only, and the reasons stay in the summary."""
        lines = ["third program coverage by operation and phase:",
                 f"  {'operation':30} {'phase':14} {'available':>9} {'undeclared':>10} {'excluded':>8} "
                 f"{'not run':>7} {'unsupp.':>7} {'compared':>8} {'passed':>7} {'failed':>6}"]
        for op, entry in self.operations().items():
            phases = entry["phases"] or {"-": empty_counts()}
            for phase, row in phases.items():
                lines.append(f"  {op:30} {phase:14} {row['available']:9} {row['unsupported_operation']:10} "
                             f"{row['reference_excluded']:8} {row['not_run']:7} {row['unsupported_capability']:7} "
                             f"{row['compared']:8} {row['passed']:7} {row['failed']:6}")
        for entry in self.properties:
            reason = f" ({entry['reason']})" if entry["reason"] and reasons else ""
            lines.append(f"  property {entry['name']}: {entry['count']} {entry['state']}{reason}")
        return lines


# ---------------------------------------------------------------------------
# The third program


def source_revision() -> dict:
    """The DogeLib revision of the working tree, inside `children.guard`."""
    revision = children.run(["git", "rev-parse", "HEAD"], cwd=ROOT, timeout=60, text=True)
    dirty = children.run(["git", "status", "--porcelain"], cwd=ROOT, timeout=60, text=True)
    return {"revision": revision.stdout.strip() or None, "dirty": bool(dirty.stdout)}


class Third:
    """One third program of a driver run, with its coverage and failures.

    `args` are arguments that every run of the program gets, as the legacy CompactSize adapter
    gets --oracle-format. `name` labels the program in failure lines."""

    def __init__(self, program: str, label: str, operations: list[str], summary: pathlib.Path | None,
                 driver: str, workload: dict | None = None, args: list[str] | None = None, name: str = "third",
                 legacy: bool = False):
        self.program = program
        self.label = label
        self.operations = list(operations)
        self.summary_path = summary
        self.driver = driver
        self.workload = dict(workload or {})
        self.args = list(args or [])
        self.name = name
        # A legacy flag of a driver, such as --rust-compactsize, which keeps the driver's old report.
        self.legacy = legacy
        self.coverage = Coverage(self.operations)
        self.failures = []
        self.failure_count = 0
        self.reported = 0
        self.references = {}
        self.status_override = None
        # True after a successful handshake. Requests of a third program that is not ready are not run.
        self.ready = False
        # Projected `ok` objects of `block.validate` by request id, for the issuance check of a driver.
        self.validated = {}
        # The source revision, which `guarded` reads at the start of the run.
        self.source = {"revision": None, "dirty": None}
        # True for a driver whose public output holds counts only, as the campaigns: a failure line
        # then gives its code and context, and the message stays in the summary.
        self.private = False

    def supports(self, op: str) -> bool:
        return op in self.operations

    def fail(self, code: str, context: str, message: str, details: list[str] | None = None) -> None:
        """Record and print one failure of the third program."""
        self.failure_count += 1
        if len(self.failures) < MAX_LISTED:
            self.failures.append({"code": code, "context": context, "message": message[:500]})
        if self.reported < MAX_REPORTS:
            self.reported += 1
            if self.private:
                print(f"FAIL {code} [{context}] (the message is in the summary)")
                return
            print(f"FAIL {code} [{context}] {message}")
            for line in details or []:
                print(line)

    def contain(self, context: str, function, *args):
        """Call `function(*args)` for a check of a driver on third responses, and return its result.
        A response of an unexpected shape that the check cannot read records the failure MALFORMED and
        returns None, so that the driver's own accounting of the references goes on."""
        try:
            return function(*args)
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as error:
            self.fail("MALFORMED", context, f"{self.name}: a check cannot read a response: {error!r}")
            return None

    def handshake(self, timeout: float) -> bool:
        """Check --version and `oracle.version`, outside the workload. Records a failure and returns
        False when either does not give the declared format."""
        expected = {"format": self.label}
        try:
            out = run_program(self.program, [*self.args, "--version"], "", timeout)
            try:
                version = json.loads(out)
            except json.JSONDecodeError:
                version = out.strip()
            response = run_stream(self.program, [{"id": "version", "op": "oracle.version"}], timeout, self.args)[0]
        except ProcessFailure as error:
            self.fail(error.code, f"{self.name} handshake", str(error))
            return False
        if not json_equal(version, expected):
            self.fail("VERSION", f"{self.name} handshake", f"{self.program} --version printed {json.dumps(version)[:200]}, "
                                                           f"expected format {self.label}")
            return False
        if not json_equal(response, {"id": "version", "ok": expected}):
            self.fail("VERSION", f"{self.name} handshake", f"{self.program} oracle.version answered {json.dumps(response)[:200]}")
            return False
        self.ready = True
        return True

    def run(self, requests: list[dict], timeout: float, context: str) -> list[dict] | None:
        """The third program's responses to `requests`, or None after a recorded process failure.

        Every request must be of a declared operation."""
        undeclared = sorted({r["op"] for r in requests if not self.supports(r["op"])})
        if undeclared:
            raise AssertionError(f"undeclared operations sent to the third program: {undeclared}")
        if not requests:
            return []
        try:
            return run_stream(self.program, requests, timeout, self.args)
        except ProcessFailure as error:
            self.fail(error.code, context, str(error))
            return None

    def record(self, req: dict, phase: str, judgement: Judgement, context: str, responses: dict,
               report: bool = True) -> None:
        """Count one judgement, and print and record its failure. Without `report`, the caller
        reports the failure itself, as the legacy CompactSize mode does."""
        self.coverage.count(req["op"], phase, judgement.outcome, judgement.pairs, judgement.failure is not None)
        self.coverage.note_metadata(req["op"], judgement.notes)
        if judgement.failure and not report:
            self.failure_count += 1
        elif judgement.failure:
            code, message = judgement.failure
            details = [f"  request: {json.dumps(req)[:400]}"]
            for label, response in responses.items():
                details.append(f"  {label + ':':8} {json.dumps(response)[:400]}")
            self.fail(code, context, message, details)

    def judge(self, req: dict, lean: dict, core: dict, resp: dict, phase: str, context: str,
              compare=None) -> Judgement:
        """Judge one third response against both references, and count and report it."""
        judgement = judge(req, lean, core, resp, compare or reference_compare, self.name)
        self.record(req, phase, judgement, context, {"oracle": lean, "core": core, self.name: resp})
        return judgement

    def compare_requests(self, requests: list[dict], lean: list[dict], core: list[dict], phase: str,
                         context: str, timeout: float, excluded=None, compare=None, sent=None) -> dict:
        """Run the declared requests of `requests` in one run, and judge each response.

        `lean` and `core` are the responses of the references, in the order of `requests`. A request
        that `excluded` names counts as `reference_excluded` and is not sent. `sent` are the requests
        that the harness got, in the same order, when they differ from `requests`: the third program
        gets the same ones (`harness_request`). Returns a dict from the index of each judged request
        to its Judgement and the third response."""
        excluded = excluded or (lambda req: False)
        sent = sent or requests
        chosen = [i for i, r in enumerate(requests) if self.supports(r["op"]) and not excluded(r)]
        answers = self.run([sent[i] for i in chosen], timeout, context) if self.ready else None
        judged = {}
        for i, req in enumerate(requests):
            if not self.supports(req["op"]):
                self.coverage.count(req["op"], phase, "unsupported_operation")
            elif excluded(req):
                self.coverage.count(req["op"], phase, "reference_excluded")
            elif answers is None:
                self.coverage.count(req["op"], phase, "not_run")
        for i, resp in zip(chosen, answers or []):
            judged[i] = (self.judge(requests[i], lean[i], core[i], resp, phase, context, compare), resp)
        return judged

    def issuance(self, req: dict, validated: dict | None, sent: list[dict], lean_answers: list[dict] | None,
                 core_answers: list[dict] | None, timeout: float) -> None:
        """The issuance bound of the third program on one `block.validate` request.

        `validated` is the third program's projected `ok` object of that request, or None when it was
        not compared. `sent` are the `block.subsidy` requests of the bound, and the answers are those
        of the references. The third program answers them too, each answer is judged, and the bound
        must hold on the third program's own total values. Without a declared `block.subsidy` the
        property is unavailable."""
        import oracle_block_validate as validate
        phase, op, name = "issuance", "block.subsidy", "issuance bound"
        if not self.supports(op):
            self.coverage.count(op, phase, "unsupported_operation", number=len(sent))
            self.coverage.property(name, "unavailable", f"{op} is not declared")
            return
        if lean_answers is None or core_answers is None:
            self.coverage.count(op, phase, "reference_excluded", number=len(sent))
            self.coverage.property(name, "unavailable", "a reference did not answer the subsidy requests")
            return
        answers = self.run(sent, timeout, f"issuance {req['id']}") if self.ready else None
        if answers is None:
            self.coverage.count(op, phase, "not_run", number=len(sent))
            self.coverage.property(name, "unavailable", "the third program did not answer")
            return
        self.coverage.add_work(op, phase, "seed_cases", sum(len(r["cases"]) for r in sent))
        passed, declined_any = True, False
        for s, x, y, t in zip(sent, lean_answers, core_answers, answers):
            judgement = self.judge(s, x, y, t, phase, f"issuance {req['id']}")
            passed = passed and judgement.failure is None and judgement.outcome in ("compared", "unsupported_capability")
            declined_any = declined_any or judgement.outcome == "unsupported_capability"
        if not passed:
            self.coverage.property(name, "failed", "the subsidies differ")
        elif declined_any:
            self.coverage.property(name, "unavailable", "the third program declined a subsidy request")
        elif validated is None:
            self.coverage.property(name, "unavailable", "no compared block.validate response of the third program")
        else:
            projected = [project(s, t)[0] for s, t in zip(sent, answers)]
            failure, _ = validate.issuance_bound(req, validated, sent, lean_answers, projected, self.name)
            if failure:
                self.fail(failure[0], f"issuance {req['id']}", f"{self.name}: {failure[1]}")
                self.coverage.property(name, "failed", failure[1][:200])
            else:
                self.coverage.property(name, "passed")

    def status(self, baseline_failed: int) -> str:
        if self.status_override:
            return self.status_override
        if baseline_failed or self.failure_count:
            return "failed"
        complete = all(row["unsupported_operation"] == 0 and row["not_run"] == 0 and row["unsupported_capability"] == 0
                       for phases in self.coverage.rows.values() for row in phases.values())
        complete = complete and not any(p["state"] == "unavailable" for p in self.coverage.properties)
        return "complete" if complete else "partial"

    def summary(self, baseline_failed: int) -> dict:
        return {
            "format": SUMMARY_FORMAT,
            "driver": self.driver,
            "source": self.source,
            "workload": self.workload,
            "references": self.references,
            "third": {"program": self.program, "format": self.label, "operations": self.operations},
            "status": self.status(baseline_failed),
            "baseline_failed": baseline_failed,
            "failed": self.failure_count,
            "failures": self.failures,
            "compared": self.coverage.compared(),
            "operations": self.coverage.operations(),
            "properties": self.coverage.properties,
        }

    def write_summary(self, baseline_failed: int) -> None:
        """Write the summary atomically: a temporary file in the same directory, then a rename."""
        if self.summary_path is None:
            return
        document = json.dumps(self.summary(baseline_failed), indent=2, sort_keys=True) + "\n"
        directory = self.summary_path.parent
        handle, temporary = tempfile.mkstemp(dir=directory, prefix=".third-summary-")
        try:
            with os.fdopen(handle, "w") as out:
                out.write(document)
            os.replace(temporary, self.summary_path)
        except BaseException:
            pathlib.Path(temporary).unlink(missing_ok=True)
            raise

    def finish(self, baseline_failed: int) -> int:
        """Print the coverage table, write the summary and return the driver's exit status in third mode."""
        if self.legacy:
            # A legacy mode keeps its old report, which ends with the driver's total. It has no
            # THIRD_EMPTY failure: the driver ends earlier on a failed identity check or run.
            return 1 if baseline_failed or self.failure_count else 0
        if self.coverage.compared() == 0 and self.status_override is None:
            self.fail("THIRD_EMPTY", self.name, "no third result was compared")
        for line in self.coverage.table(reasons=not self.private):
            print(line)
        print(f"third program: {self.coverage.compared()} compared, {self.failure_count} failures, "
              f"status {self.status(baseline_failed)}")
        self.write_summary(baseline_failed)
        return 1 if baseline_failed or self.failure_count else 0


def guarded(third: Third | None, run) -> int:
    """Run a driver body `run`, which returns the number of baseline failures, and finish the third program.

    Without a third program the result is the old exit status: 1 when a baseline check failed.
    With one, the body runs inside `children.guard`, so every process of the references and of the
    third program starts through children.py. SIGTERM, SIGHUP or SIGINT stops the run at the next
    checkpoint, and the guard reaps every child. The summary is then written with the status
    `failed`, and so it is when the body raises."""
    if third is None:
        return 1 if run() else 0
    baseline_failed = 0
    try:
        with children.guard():
            third.source = source_revision()
            baseline_failed = run()
            status = third.finish(baseline_failed)
        return status
    except BaseException as error:
        third.status_override = "failed"
        cause = f"signal {error.signum}" if isinstance(error, children.Stopped) else f"{type(error).__name__} {error}"
        third.fail("INTERRUPTED", third.name, f"the run ended early: {cause}")
        third.write_summary(baseline_failed)
        if isinstance(error, (children.Stopped, KeyboardInterrupt)):
            return 1
        raise
