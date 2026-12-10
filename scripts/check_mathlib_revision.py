#!/usr/bin/env python3
"""
Require one Mathlib revision in the two optional packages (design record 0016, decision 4).

`Refinement/` gets Mathlib through Aeneas, and `CurveProofs/` requires it directly. The check compares
three values, and all three must be one full commit hash:

1. The revision of `mathlib` in `Refinement/lake-manifest.json`.
2. The revision of `mathlib` in `CurveProofs/lake-manifest.json`, which must be a direct requirement
   whose `inputRev` is that same hash. Lake writes `inputRev` from the active requirement of the
   lakefile. CI first runs `lake -d CurveProofs update` and requires an unchanged manifest, so the
   manifest is Lake's reading of the lakefile.
3. The revision of the active `require mathlib` statement of `CurveProofs/lakefile.lean`.

The third value comes from a small parser, so that the check also fails before a `lake update`. The
parser removes comments and then reads the code. It accepts one form of the requirement only:

    require mathlib from git "URL" @ "REVISION"

It fails on no such statement, on a second one, and on any other statement that names `mathlib`, such
as a requirement without a revision. A hash in a comment or in an unused string is not a requirement,
and the check does not read it as one. The check builds nothing.

    python3 -I scripts/check_mathlib_revision.py
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FULL_HASH = re.compile(r"[0-9a-f]{40}")
REQUIREMENT = re.compile(r'require\s+mathlib\s+from\s+git\s+"([^"\n]*)"\s*@\s*"([^"\n]*)"')


class Refused(Exception):
    """An input that the check cannot read as one Mathlib revision."""


def manifest_entry(manifest: Path) -> dict:
    """The entry of the package `mathlib` in a Lake manifest."""
    try:
        packages = json.loads(manifest.read_text())["packages"]
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Refused(f"{manifest}: not a Lake manifest ({e})")
    entries = [p for p in packages if isinstance(p, dict) and p.get("name") == "mathlib"]
    if len(entries) != 1:
        raise Refused(f"{manifest} has {len(entries)} entries for mathlib")
    if not isinstance(entries[0].get("rev"), str) or not FULL_HASH.fullmatch(entries[0]["rev"]):
        raise Refused(f"{manifest}: the revision of mathlib is not a full commit hash")
    return entries[0]


def code_of(text: str) -> str:
    """Lean source without its comments. A string literal keeps its text, and a comment mark inside one is text.

    Block comments nest, as in Lean.
    """
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/":
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise Refused("the lakefile ends inside a block comment")
    return "".join(out)


def lakefile_revision(lakefile: Path) -> str:
    """The revision of the one active `require mathlib from git "URL" @ "REVISION"` of a lakefile."""
    try:
        code = code_of(lakefile.read_text())
    except OSError as e:
        raise Refused(f"{lakefile}: {e}")
    found = REQUIREMENT.findall(code)
    if len(found) != 1:
        raise Refused(f"{lakefile} has {len(found)} requirements of the form "
                      'require mathlib from git "URL" @ "REVISION"')
    # Any other statement that requires mathlib has a form that this parser does not read.
    # It can name the package in a string, as `require "leanprover-community" / "mathlib"` does.
    rest = REQUIREMENT.sub("", code)
    strings = [m.span() for m in re.finditer(r'"(?:\\.|[^"\\])*"', rest)]
    for keyword in re.finditer(r"\brequire\b", rest):
        if any(start <= keyword.start() < end for start, end in strings):
            continue
        # The statement ends at the next blank line, or at the end of the file.
        blank = re.search(r"\n[ \t]*\n", rest[keyword.start():])
        statement = rest[keyword.start():keyword.start() + blank.start()] if blank else rest[keyword.start():]
        if "mathlib" in statement.lower():
            raise Refused(f"{lakefile} has a second requirement of mathlib, in a form that the check does not read")
    revision = found[0][1]
    if not FULL_HASH.fullmatch(revision):
        raise Refused(f"{lakefile}: the revision {revision!r} of the mathlib requirement is not a full commit hash")
    return revision


def check(root: Path) -> int:
    try:
        refinement = manifest_entry(root / "Refinement" / "lake-manifest.json")["rev"]
        entry = manifest_entry(root / "CurveProofs" / "lake-manifest.json")
        required = lakefile_revision(root / "CurveProofs" / "lakefile.lean")
    except Refused as e:
        print(f"check_mathlib_revision: {e}")
        return 1
    curve = entry["rev"]
    if refinement != curve:
        print(f"check_mathlib_revision: Refinement has Mathlib {refinement}, and CurveProofs has {curve}")
        return 1
    if entry.get("inherited") is not False or entry.get("inputRev") != curve:
        print("check_mathlib_revision: the manifest of CurveProofs does not record a direct requirement of "
              f"Mathlib at {curve} (inputRev {entry.get('inputRev')!r}, inherited {entry.get('inherited')!r})")
        return 1
    if required != curve:
        print(f"check_mathlib_revision: CurveProofs/lakefile.lean requires Mathlib {required}, "
              f"and the manifests have {curve}")
        return 1
    print(f"check_mathlib_revision: both packages have Mathlib {curve}, and CurveProofs requires it directly")
    return 0


if __name__ == "__main__":
    sys.exit(check(ROOT))
