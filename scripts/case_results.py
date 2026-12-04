#!/usr/bin/env python3
"""Run the cases of a group in a dogelib-oracle/1 program and write a dogelib-case-results/1 file.

Usage:
  python3 -I scripts/case_results.py --group FILE --output FILE [--timeout SECONDS] [--keep DIR]
      PROGRAM [ARGUMENT ...]

FILE is a group in the format `dogelib-block-cases/1` (docs/conformance.md). PROGRAM is a program
that answers `block.validate` and `block.header_sequence` requests of the `dogelib-oracle/1`
protocol on standard input and standard output, such as `build/core-harness/core-oracle` or
`.lake/build/bin/dogelib-oracle`.

The script works in three steps:

1. It reads the group and computes its SHA-256. The request of a case is the `request` of the
   group, with the values of the case's `replace`, and with the case's `blocks_hex` or `headers`.
   The script adds an `id` to each request.
2. It starts PROGRAM once and writes the request of each case to its standard input, one line of
   JSON for each case, in the order of the group. It reads one response line for each request.
3. It writes the results file: a start line, then one line for each case. A line of block cases
   takes from each block record of the response its `hash_display`, `valid`, `reject_reason`,
   `changes_digest_hex`, `spent`, `created`, `dos` and `reject_code`, and from the result
   `set_digest_hex` and `set_coins`. A line of header cases takes `valid`, `failed_at`,
   `reject_reason`, `dos` and `reject_code`.

A response with `error`, a response with another `id`, a block result whose number of records
differs from the number of blocks of the case or that ends outside the arithmetic domain, a
nonzero exit status, and a program that runs longer than `--timeout` fail the run, and the script
writes no results file. With `--keep DIR` it keeps the requests and the responses in DIR.

The script uses only the Python standard library, so it runs from a copy of this file alone.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

FORMAT = "dogelib-case-results/1"
GROUP_FORMAT = "dogelib-block-cases/1"
BLOCK_KEYS = ("hash_display", "valid", "reject_reason", "changes_digest_hex", "spent", "created", "dos", "reject_code")
HEADER_KEYS = ("valid", "failed_at", "reject_reason", "dos", "reject_code")
FIELD = {"block.validate": "blocks_hex", "block.header_sequence": "headers"}


class ResultsError(Exception):
    """A malformed group, a refused request or a malformed response."""


def load_group(path: Path) -> tuple[dict, str]:
    data = path.read_bytes()
    try:
        group = json.loads(data.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        raise ResultsError(f"{path}: the group is not JSON") from None
    if not isinstance(group, dict) or group.get("format") != GROUP_FORMAT:
        raise ResultsError(f"{path}: the group is not in the format {GROUP_FORMAT}")
    request = group.get("request")
    if not isinstance(request, dict) or request.get("op") not in FIELD:
        raise ResultsError(f"{path}: the request of the group has no known op")
    if not isinstance(group.get("cases"), list) or not group["cases"]:
        raise ResultsError(f"{path}: the group has no case")
    return group, hashlib.sha256(data).hexdigest()


def requests_of(group: dict) -> list[dict]:
    """The request of each case: the group's request, the case's `replace`, its blocks or headers."""
    field = FIELD[group["request"]["op"]]
    out = []
    for position, case in enumerate(group["cases"]):
        replace = case.get("replace", {})
        if "op" in replace or not set(replace) <= set(group["request"]):
            raise ResultsError(f"case {case.get('case')!r}: replace holds a key that the request does not have")
        request = dict(group["request"])
        request.update(replace)
        request[field] = case[field]
        request["id"] = f"case-{position}"
        out.append(request)
    return out


class Stopped(Exception):
    """A signal to the runner. `run_program` kills the program's process group, and the run fails."""


HANDLED = ("SIGTERM", "SIGHUP", "SIGINT")


def handled_signals() -> set:
    import signal
    return {getattr(signal, name) for name in HANDLED}


def stop_on_signals() -> None:
    import signal

    def handler(signum, frame):
        raise Stopped(f"signal {signum}")
    for signum in handled_signals():
        signal.signal(signum, handler)


def kill_group(pid: int) -> None:
    """Kill every process that is left in the process group `pid`."""
    import signal
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def start_in_session(program: list[str], **options) -> tuple[subprocess.Popen, set]:
    """Start `program` in a session of its own, with the handled signals blocked in this thread, so
    that no handler runs between the start of the child and the caller's cleanup. Return the child
    and the mask to restore. The caller restores the mask inside the region whose cleanup kills the
    child's process group: a signal that arrived in between then runs its handler there. The child
    gets the mask of the caller before the block. This holds in a program with one thread, because
    Python runs a handler in the main thread whichever thread the kernel chose."""
    import signal
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, handled_signals())
    try:
        child = subprocess.Popen(program, start_new_session=True,
                                 preexec_fn=lambda: signal.pthread_sigmask(signal.SIG_SETMASK, previous), **options)
    except BaseException:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)
        raise
    return child, previous


def end_session(child: subprocess.Popen, previous: set) -> None:
    """Kill what is left of the child's process group and reap the child, with the handled signals
    blocked, then restore the mask `previous`. A signal that arrived meanwhile runs its handler after
    the cleanup."""
    import signal
    signal.pthread_sigmask(signal.SIG_BLOCK, handled_signals())
    try:
        kill_group(child.pid)
        child.wait()
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)


def run_program(program: list[str], stdin, timeout: float) -> subprocess.CompletedProcess:
    """Run `program` in a session of its own. On every way out, at the deadline, on a signal or after
    the program ends, kill what is left of its process group, so that nothing it started outlives it.
    A signal from the start of the program to its cleanup waits for the cleanup to be in place."""
    import signal
    try:
        child, previous = start_in_session(program, stdin=stdin, stdout=subprocess.PIPE)
    except OSError as error:
        raise ResultsError(f"cannot run the program: {error}") from None
    try:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)
        out, _ = child.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        raise ResultsError(f"the program ran longer than {timeout} seconds") from None
    finally:
        end_session(child, previous)
    return subprocess.CompletedProcess(program, child.returncode, out)


def run(program: list[str], requests: list[dict], timeout: float, keep: Path | None) -> list[dict]:
    """Send every request to one process of `program`, and return its responses in order."""
    text = "".join(json.dumps(r, sort_keys=True) + "\n" for r in requests)
    with tempfile.TemporaryFile() as stdin:
        stdin.write(text.encode())
        stdin.seek(0)
        done = run_program(program, stdin, timeout)
    if keep is not None:
        keep.mkdir(parents=True, exist_ok=True)
        (keep / "requests.jsonl").write_text(text)
        (keep / "responses.jsonl").write_bytes(done.stdout)
    if done.returncode != 0:
        raise ResultsError(f"the program exited with status {done.returncode}")
    lines = done.stdout.decode("utf-8", "replace").splitlines()
    if len(lines) != len(requests):
        raise ResultsError(f"the program wrote {len(lines)} responses to {len(requests)} requests")
    responses = []
    for request, line in zip(requests, lines):
        try:
            response = json.loads(line)
        except ValueError:
            raise ResultsError(f"the response to {request['id']} is not JSON") from None
        if not isinstance(response, dict) or response.get("id") != request["id"]:
            raise ResultsError(f"the response to {request['id']} has another id")
        if "error" in response or not isinstance(response.get("ok"), dict):
            raise ResultsError(f"the program refused {request['id']}: {response.get('error')!r}")
        responses.append(response["ok"])
    return responses


def case_line(case: dict, op: str, result: dict) -> dict:
    name = case["case"]
    if op == "block.header_sequence":
        if any(key not in result for key in HEADER_KEYS):
            raise ResultsError(f"case {name}: the result lacks a field of {list(HEADER_KEYS)}")
        return dict({"case": name}, **{key: result[key] for key in HEADER_KEYS})
    records = result.get("blocks")
    if not isinstance(records, list) or result.get("out_of_domain_at") is not None:
        raise ResultsError(f"case {name}: the result has no block records, or ends outside the arithmetic domain")
    if len(records) != len(case["blocks_hex"]):
        raise ResultsError(f"case {name}: {len(records)} block records for {len(case['blocks_hex'])} blocks")
    blocks = []
    for record in records:
        if not isinstance(record, dict) or any(key not in record for key in BLOCK_KEYS):
            raise ResultsError(f"case {name}: a block record lacks a field of {list(BLOCK_KEYS)}")
        blocks.append({key: record[key] for key in BLOCK_KEYS})
    if "set_digest_hex" not in result or "set_coins" not in result:
        raise ResultsError(f"case {name}: the result lacks set_digest_hex or set_coins")
    return {"case": name, "blocks": blocks, "end_set_digest_hex": result["set_digest_hex"],
            "end_set_coins": result["set_coins"]}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Write the dogelib-case-results/1 file of a program on a group.")
    parser.add_argument("--group", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--timeout", type=float, default=600)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("program", nargs=argparse.REMAINDER)
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)
    if not args.program:
        parser.error("name the program")
    stop_on_signals()
    try:
        group, group_sha256 = load_group(args.group)
        requests = requests_of(group)
        responses = run(args.program, requests, args.timeout, args.keep)
        op = group["request"]["op"]
        lines = [{"format": FORMAT, "group": group["group"], "group_sha256": group_sha256}]
        lines += [case_line(case, op, result) for case, result in zip(group["cases"], responses)]
    except (OSError, KeyError, TypeError, ResultsError, Stopped) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 1
    args.output.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.output.with_name(args.output.name + ".tmp")
    temporary.write_text("".join(json.dumps(line, sort_keys=True) + "\n" for line in lines))
    os.replace(temporary, args.output)
    print(f"wrote {args.output}: group {group['group']}, {len(group['cases'])} cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
