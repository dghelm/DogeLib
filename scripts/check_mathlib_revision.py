#!/usr/bin/env python3
"""
Require one Mathlib revision in the two optional packages (design record 0016, decision 4).

`Refinement/` gets Mathlib through Aeneas, and `CurveProofs/` requires it directly. Each package has
a `lake-manifest.json` that records the revision. The check reads the two files and compares the
revisions. It also requires that `CurveProofs/lakefile.lean` names that revision. It builds nothing.

    python3 -I scripts/check_mathlib_revision.py
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def mathlib_revision(manifest: Path) -> str:
    """The revision of the package `mathlib` in a Lake manifest."""
    packages = json.loads(manifest.read_text())["packages"]
    revisions = [p["rev"] for p in packages if p.get("name") == "mathlib"]
    if len(revisions) != 1:
        raise SystemExit(f"check_mathlib_revision: {manifest} has {len(revisions)} entries for mathlib")
    return revisions[0]


def check(root: Path) -> int:
    refinement = mathlib_revision(root / "Refinement" / "lake-manifest.json")
    curve = mathlib_revision(root / "CurveProofs" / "lake-manifest.json")
    if refinement != curve:
        print(f"check_mathlib_revision: Refinement has Mathlib {refinement}, and CurveProofs has {curve}")
        return 1
    if curve not in (root / "CurveProofs" / "lakefile.lean").read_text():
        print(f"check_mathlib_revision: CurveProofs/lakefile.lean does not name the revision {curve}")
        return 1
    print(f"check_mathlib_revision: both packages have Mathlib {curve}")
    return 0


if __name__ == "__main__":
    sys.exit(check(ROOT))
