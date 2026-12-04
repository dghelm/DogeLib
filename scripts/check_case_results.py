#!/usr/bin/env python3
"""Compare a dogelib-case-results/1 file with the expected results of its group.

Usage:
  python3 -I scripts/check_case_results.py [--verdict-only] --group GROUP RESULTS EXPECTED

GROUP is the group file, in the format `dogelib-block-cases/1`. RESULTS is the results file of a
program under test. EXPECTED is the committed expected results of the same group,
`tests/conformance/cases/<group>/expected.jsonl`. docs/conformance.md defines the three formats.

The check reads all three files strictly. A results file is a start line and then one line for
each case of the group, in the order of the group, each a JSON object with exactly the keys of its
kind. The group has exactly one case of the class `Control`, the case named `control`. The
SHA-256 of GROUP must be the `group_sha256` of both files. Each case line names the case
of the group at its position. A case of block cases has one block object for each block of its
`blocks_hex`, in order. A case of header cases has the verdict of the whole sequence.

The ordinary mode compares the verdict, the reject reason and the coin changes of each block (or
the verdict, the position and the reject reason of each header case), and the coins after the
last block. A results file may also hold the score `dos` and the code `reject_code` of each
verdict. The check then compares them too. The expected results must hold them. `--verdict-only`
leaves out the reject reason, the score and the code. A reject reason is a text of Dogecoin Core, and a program that is not Core can
state its reasons in another way. The output names the mode, so that a pass of `--verdict-only` is
not read as agreement on the reasons.

The script prints `PASS` and exits with status 0 when the files agree. Otherwise it prints the
first difference and exits with status 1. A file that does not read, or that does not fit the
group, is status 2. The script uses only the Python standard library and runs no other program.
"""

import argparse
import hashlib
import json
import sys

GROUP_FORMAT = "dogelib-block-cases/1"
FORMAT = "dogelib-case-results/1"
HEAD_KEYS = ("format", "group", "group_sha256")
BLOCK_CASE_KEYS = ("case", "blocks", "end_set_digest_hex", "end_set_coins")
HEADER_CASE_KEYS = ("case", "valid", "failed_at", "reject_reason")
BLOCK_KEYS = ("hash_display", "valid", "reject_reason", "changes_digest_hex", "spent", "created")
CONTROL = "Control"
CODE_KEYS = ("dos", "reject_code")
GROUP_KEYS = ("format", "group", "seed", "request", "cases")
CASE_KEYS = ("case", "class", "site", "replace")
BLOCK_REQUEST_KEYS = ("op", "mode", "check_pow", "check_merkle_root", "adjusted_time", "chain",
                      "bip34_ancestor_hex", "coins")
HEADER_REQUEST_KEYS = ("op", "network", "mode", "adjusted_time", "checkpoints_enabled", "index", "failed_blocks")
KINDS = {"block.validate": ("blocks_hex", BLOCK_REQUEST_KEYS), "block.header_sequence": ("headers", HEADER_REQUEST_KEYS)}


class Malformed(Exception):
    """A file that is not of its format, or that does not fit the group."""


def is_hex(value, size: int) -> bool:
    return isinstance(value, str) and len(value) == 2 * size and all(c in "0123456789abcdef" for c in value)


def is_count(value) -> bool:
    return type(value) is int and value >= 0


def is_bytes_hex(value) -> bool:
    """A nonempty string of hexadecimal digit pairs: bytes in hexadecimal."""
    return (isinstance(value, str) and value != "" and len(value) % 2 == 0
            and all(c in "0123456789abcdefABCDEF" for c in value))


def is_list_of(value, kind) -> bool:
    return isinstance(value, list) and all(isinstance(item, kind) for item in value)


def no_failure_flag(entry) -> bool:
    return isinstance(entry, dict) and entry.get("failed_valid") is False and entry.get("failed_child") is False


# The value of each key of a request, as docs/conformance.md and docs/oracle.md give it. A header
# group has no failure flag in its index and an empty `failed_blocks`.
BLOCK_VALUES = {
    "mode": lambda v: isinstance(v, str),
    "check_pow": lambda v: type(v) is bool,
    "check_merkle_root": lambda v: type(v) is bool,
    "adjusted_time": lambda v: type(v) is int,
    "chain": lambda v: is_list_of(v, dict),
    "bip34_ancestor_hex": lambda v: v is None or is_hex(v, 32),
    "coins": lambda v: is_list_of(v, dict),
}
HEADER_VALUES = {
    "network": lambda v: isinstance(v, str),
    "mode": lambda v: isinstance(v, str),
    "adjusted_time": lambda v: type(v) is int,
    "checkpoints_enabled": lambda v: type(v) is bool,
    "index": lambda v: isinstance(v, list) and all(no_failure_flag(entry) for entry in v),
    "failed_blocks": lambda v: v == [],
}


def check_seed(seed) -> None:
    if not isinstance(seed, dict) or sorted(seed) != ["hash_display", "height", "source"]:
        raise Malformed("the seed does not have exactly the keys source, height and hash_display")
    if not isinstance(seed["source"], str) or not seed["source"]:
        raise Malformed("the source of the seed is not a name")
    if not (seed["height"] is None or is_count(seed["height"])):
        raise Malformed("the height of the seed is not a count or null")
    if not (seed["hash_display"] is None or is_hex(seed["hash_display"], 32)):
        raise Malformed("the hash_display of the seed is not 64 lowercase hexadecimal digits or null")


def check_values(request: dict, values: dict, where: str) -> None:
    for key, valid in values.items():
        if key in request and not valid(request[key]):
            raise Malformed(f"{where}: the value of {key} is not of its documented type")


def read_bytes(path: str) -> bytes:
    try:
        with open(path, "rb") as stream:
            return stream.read()
    except OSError as error:
        raise Malformed(f"cannot read: {type(error).__name__}") from None


def read_group(path: str) -> tuple[dict, str]:
    """The group object and the SHA-256 of its file."""
    data = read_bytes(path)
    try:
        group = json.loads(data.decode("utf-8"))
    except (UnicodeDecodeError, ValueError):
        raise Malformed("the group is not JSON") from None
    if not isinstance(group, dict) or sorted(group) != sorted(GROUP_KEYS):
        raise Malformed(f"the group does not have exactly the keys {list(GROUP_KEYS)}")
    if group["format"] != GROUP_FORMAT:
        raise Malformed(f"the group format is not {GROUP_FORMAT}")
    if not isinstance(group["group"], str) or not group["group"]:
        raise Malformed("the group has no name")
    check_seed(group["seed"])
    request = group["request"]
    if not isinstance(request, dict) or request.get("op") not in KINDS:
        raise Malformed("the request of the group is not a block.validate or block.header_sequence request")
    field, keys = KINDS[request["op"]]
    if sorted(request) != sorted(keys):
        raise Malformed(f"the request of the group does not have exactly the keys {list(keys)}")
    values = BLOCK_VALUES if field == "blocks_hex" else HEADER_VALUES
    check_values(request, values, "the request of the group")
    cases = group["cases"]
    if not isinstance(cases, list) or not cases:
        raise Malformed("the group has no case")
    names = set()
    for position, case in enumerate(cases):
        if not isinstance(case, dict) or sorted(case) != sorted(CASE_KEYS + (field,)):
            raise Malformed(f"case {position} does not have exactly the keys {list(CASE_KEYS + (field,))}")
        if not isinstance(case["case"], str) or not case["case"] or case["case"] in names:
            raise Malformed(f"case {position} has no name, or the name of an earlier case")
        names.add(case["case"])
        if not isinstance(case["replace"], dict) or "op" in case["replace"] or not set(case["replace"]) <= set(keys):
            raise Malformed(f"case {case['case']}: replace holds a key that the request of the group does not have")
        check_values(case["replace"], values, f"case {case['case']}: replace")
        if not isinstance(case["class"], str) or not case["class"]:
            raise Malformed(f"case {case['case']}: class is not a name")
        if not (case["site"] is None or isinstance(case["site"], str) and case["site"]):
            raise Malformed(f"case {case['case']}: site is not a file and line or null")
        items = case[field]
        if not isinstance(items, list) or not items or not all(is_bytes_hex(x) for x in items):
            raise Malformed(f"case {case['case']}: {field} is not a list of hexadecimal strings")
    controls = [case["case"] for case in cases if case["class"] == CONTROL]
    if controls != ["control"]:
        raise Malformed(f"the group must have exactly one case of the class {CONTROL!r}, the case named control, "
                        f"not {controls}")
    return group, hashlib.sha256(data).hexdigest()


def check_codes(obj: dict, where: str, expected: bool) -> None:
    """`dos` and `reject_code` are both present or both absent, and expected results hold both. They are
    null for an accepted verdict."""
    present = [key in obj for key in CODE_KEYS]
    if expected and not all(present):
        raise Malformed(f"{where}: the expected results lack dos or reject_code")
    if any(present) and not all(present):
        raise Malformed(f"{where}: dos and reject_code must be present together")
    if all(present):
        if obj["valid"] and (obj["dos"] is not None or obj["reject_code"] is not None):
            raise Malformed(f"{where}: an accepted verdict has a dos or a reject_code")
        if not obj["valid"] and not (is_count(obj["dos"]) and is_count(obj["reject_code"])):
            raise Malformed(f"{where}: a rejected verdict lacks its dos or reject_code")


def check_block(block, where: str, expected: bool) -> None:
    if not isinstance(block, dict):
        raise Malformed(f"{where}: a block object is not a JSON object")
    keys = set(block) - set(CODE_KEYS)
    if sorted(keys) != sorted(BLOCK_KEYS):
        raise Malformed(f"{where}: a block object does not have the keys {list(BLOCK_KEYS)}: {sorted(block)}")
    if not is_hex(block["hash_display"], 32) or type(block["valid"]) is not bool:
        raise Malformed(f"{where}: malformed hash_display or valid")
    if block["valid"]:
        if block["reject_reason"] is not None:
            raise Malformed(f"{where}: an accepted block has a reject_reason")
        if not (is_hex(block["changes_digest_hex"], 32) and is_count(block["spent"]) and is_count(block["created"])):
            raise Malformed(f"{where}: an accepted block lacks its changes_digest_hex, spent or created")
    else:
        if not isinstance(block["reject_reason"], str):
            raise Malformed(f"{where}: a rejected block has no reject_reason")
        if any(block[key] is not None for key in ("changes_digest_hex", "spent", "created")):
            raise Malformed(f"{where}: a rejected block has changes")
    check_codes(block, where, expected)


def check_header_case(line: dict, where: str, expected: bool) -> None:
    if type(line["valid"]) is not bool:
        raise Malformed(f"{where}: valid is not a Boolean")
    if line["valid"]:
        if line["failed_at"] is not None or line["reject_reason"] is not None:
            raise Malformed(f"{where}: an accepted sequence has a failed_at or a reject_reason")
    elif not is_count(line["failed_at"]) or not isinstance(line["reject_reason"], str):
        raise Malformed(f"{where}: a rejected sequence lacks its failed_at or reject_reason")
    check_codes(line, where, expected)


def read_results(path: str, group: dict, expected: bool = False) -> tuple[dict, list[dict]]:
    """The start line and the case lines of a results file, checked against the group. Expected results
    must hold `dos` and `reject_code` for every verdict."""
    try:
        text = read_bytes(path).decode("utf-8")
    except UnicodeDecodeError:
        raise Malformed("the file is not UTF-8") from None
    if not text.endswith("\n"):
        raise Malformed("the file does not end with a newline")
    lines = []
    for number, raw in enumerate(text[:-1].split("\n"), 1):
        try:
            value = json.loads(raw)
        except ValueError:
            raise Malformed(f"line {number} is not JSON") from None
        if not isinstance(value, dict):
            raise Malformed(f"line {number} is not a JSON object")
        lines.append(value)
    head, cases = lines[0], lines[1:]
    if sorted(head) != sorted(HEAD_KEYS):
        raise Malformed(f"line 1 does not have the keys of a start line: {sorted(head)}")
    if head["format"] != FORMAT:
        raise Malformed(f"the format is not {FORMAT}")
    if head["group"] != group["group"]:
        raise Malformed(f"the group is {head['group']!r}, not {group['group']!r}")
    if not is_hex(head["group_sha256"], 32):
        raise Malformed("group_sha256 is not 64 lowercase hexadecimal digits")
    header = group["request"]["op"] == "block.header_sequence"
    keys = HEADER_CASE_KEYS if header else BLOCK_CASE_KEYS
    for number, line in enumerate(cases, 2):
        where = f"line {number}"
        if sorted(set(line) - (set(CODE_KEYS) if header else set())) != sorted(keys):
            raise Malformed(f"{where} does not have the keys of a case line: {sorted(line)}")
        if not isinstance(line["case"], str):
            raise Malformed(f"{where}: case is not a name")
        if header:
            check_header_case(line, where, expected)
            continue
        if not isinstance(line["blocks"], list):
            raise Malformed(f"{where}: blocks is not a list")
        for block in line["blocks"]:
            check_block(block, where, expected)
        if not is_hex(line["end_set_digest_hex"], 32) or not is_count(line["end_set_coins"]):
            raise Malformed(f"{where}: malformed end_set_digest_hex or end_set_coins")
    return head, cases


def fit(path: str, parsed, group: dict, group_sha256: str) -> None:
    """Require the hash of the group, one line for each case in the order of the group, and one block
    object for each block of a case."""
    head, cases = parsed
    if head["group_sha256"] != group_sha256:
        raise Malformed(f"group_sha256 {head['group_sha256']} is not the SHA-256 of the group, {group_sha256}")
    names = [case["case"] for case in group["cases"]]
    got = [line["case"] for line in cases]
    if got != names:
        seen = set()
        for name in got:
            if name in seen:
                raise Malformed(f"case {name} has two lines")
            seen.add(name)
        unknown = [name for name in got if name not in names]
        if unknown:
            raise Malformed(f"case {unknown[0]} is not a case of the group")
        missing = [name for name in names if name not in seen]
        if missing:
            raise Malformed(f"case {missing[0]} has no line")
        raise Malformed("the cases are not in the order of the group")
    if group["request"]["op"] == "block.validate":
        for case, line in zip(group["cases"], cases):
            if len(line["blocks"]) != len(case["blocks_hex"]):
                raise Malformed(f"case {case['case']}: {len(line['blocks'])} block objects for "
                                f"{len(case['blocks_hex'])} blocks")
    else:
        for case, line in zip(group["cases"], cases):
            if line["failed_at"] is not None and line["failed_at"] >= len(case["headers"]):
                raise Malformed(f"case {case['case']}: failed_at {line['failed_at']} is not a position of its "
                                f"{len(case['headers'])} headers")


def compare(got: dict, want: dict, keys, where: str, verdict_only: bool) -> str | None:
    for key in keys:
        if verdict_only and key == "reject_reason":
            continue
        if got[key] != want[key]:
            return f"{where}: {key} is {got[key]!r}, expected {want[key]!r}"
    if not verdict_only and all(key in got for key in CODE_KEYS):
        if not all(key in want for key in CODE_KEYS):
            return f"{where}: the expected results have no dos and reject_code"
        for key in CODE_KEYS:
            if got[key] != want[key]:
                return f"{where}: {key} is {got[key]!r}, expected {want[key]!r}"
    return None


def first_difference(results, expected, verdict_only: bool) -> str | None:
    for got, want in zip(results[1], expected[1]):
        name = want["case"]
        if "blocks" not in want:
            difference = compare(got, want, ("valid", "failed_at", "reject_reason"), f"case {name}", verdict_only)
            if difference:
                return difference
            continue
        for position, (block, want_block) in enumerate(zip(got["blocks"], want["blocks"])):
            difference = compare(block, want_block, BLOCK_KEYS, f"case {name}, block {position}", verdict_only)
            if difference:
                return difference
        difference = compare(got, want, ("end_set_digest_hex", "end_set_coins"), f"case {name}", verdict_only)
        if difference:
            return difference
    return None


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Compare a dogelib-case-results/1 file with its expected results.")
    parser.add_argument("--verdict-only", action="store_true",
                        help="leave out the reject reason, the score and the code")
    parser.add_argument("--group", required=True, help="the group file, dogelib-block-cases/1")
    parser.add_argument("results")
    parser.add_argument("expected")
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)
    mode = "verdict-only" if args.verdict_only else "ordinary"
    try:
        group, group_sha256 = read_group(args.group)
    except Malformed as error:
        print(f"ERROR: {args.group}: {error}")
        return 2
    parsed = []
    for path, expected in ((args.results, False), (args.expected, True)):
        try:
            results = read_results(path, group, expected)
            fit(path, results, group, group_sha256)
        except Malformed as error:
            print(f"ERROR: {path}: {error}")
            return 2
        parsed.append(results)
    difference = first_difference(parsed[0], parsed[1], args.verdict_only)
    if difference is not None:
        print(f"FAIL ({mode} mode): {args.results}: {difference}")
        return 1
    codes = all(all(key in b for key in CODE_KEYS) for line in parsed[0][1] for b in line.get("blocks", [line]))
    compared = "verdicts and coin changes" if args.verdict_only else (
        "verdicts, reject reasons" + (", scores, codes" if codes else "") + " and coin changes")
    print(f"PASS ({mode} mode): group {group['group']}, {len(group['cases'])} cases agree with {args.expected} "
          f"in their {compared}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
