#!/usr/bin/env python3
"""
Self-test of `scripts/check_mathlib_revision.py`.

The committed packages pass. A planted tree fails when the two manifests differ, when the manifest of
`CurveProofs` records another input revision or an inherited requirement, and when the lakefile
requires another revision. The last case also fails with the expected hash in a line comment, in a
block comment, in a nested block comment or in an unused string. A lakefile with no requirement, with
two, or with a requirement in another form fails too.

    python3 -I scripts/test_check_mathlib_revision.py
"""

import contextlib
import importlib.util
import io
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("check", ROOT / "scripts/check_mathlib_revision.py")
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

GOOD = "a" * 40
OTHER = "b" * 40
URL = "https://github.com/leanprover-community/mathlib4.git"


def entry(rev: str, input_rev: str | None = None, inherited: bool = False) -> dict:
    return {"name": "mathlib", "url": URL, "type": "git", "rev": rev,
            "inputRev": rev if input_rev is None else input_rev, "inherited": inherited}


def requirement(rev: str) -> str:
    return f'require mathlib from git\n  "{URL}" @ "{rev}"\n'


def lakefile(body: str) -> str:
    return "import Lake\nopen Lake DSL\n\nrequire DogeLib from \"..\"\n" + body + "\npackage «planted» where\n"


def run(refinement: dict, curve: dict, lake: str) -> tuple[int, str]:
    """Run the check on a planted tree with the two manifest entries and the lakefile text."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, e in (("Refinement", refinement), ("CurveProofs", curve)):
            (root / name).mkdir()
            (root / name / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "other"}, e]}))
        (root / "CurveProofs" / "lakefile.lean").write_text(lake)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = c.check(root)
    return status, out.getvalue()


class Planted(unittest.TestCase):
    def test_one_revision_passes(self):
        status, out = run(entry(GOOD, "v4.36.0", True), entry(GOOD), lakefile(requirement(GOOD)))
        self.assertEqual(status, 0, out)
        self.assertIn(GOOD, out)

    def test_a_comment_or_string_beside_the_requirement_passes(self):
        body = f'-- require mathlib from git "{URL}" @ "{OTHER}"\n' + requirement(GOOD) + f'def note := "{OTHER}"\n'
        status, out = run(entry(GOOD, "v4.36.0", True), entry(GOOD), lakefile(body))
        self.assertEqual(status, 0, out)

    def test_mismatched_manifests_fail(self):
        status, out = run(entry(OTHER, "v4.36.0", True), entry(GOOD), lakefile(requirement(GOOD)))
        self.assertEqual(status, 1)
        self.assertIn(f"Refinement has Mathlib {OTHER}, and CurveProofs has {GOOD}", out)

    def test_another_input_revision_fails(self):
        for curve in (entry(GOOD, "master"), entry(GOOD, OTHER), entry(GOOD, inherited=True)):
            with self.subTest(curve=curve):
                status, out = run(entry(GOOD, "v4.36.0", True), curve, lakefile(requirement(GOOD)))
                self.assertEqual(status, 1)
                self.assertIn("does not record a direct requirement", out)

    def test_a_wrong_requirement_fails_with_the_expected_hash_elsewhere(self):
        wrong = requirement(OTHER)
        for name, body in [
            ("alone", wrong),
            ("line comment", f"-- Mathlib {GOOD}\n" + wrong),
            ("line comment with the statement", f'-- require mathlib from git "{URL}" @ "{GOOD}"\n' + wrong),
            ("block comment", f'/- require mathlib from git "{URL}" @ "{GOOD}" -/\n' + wrong),
            ("nested block comment", f'/- a /- b -/ require mathlib from git "{URL}" @ "{GOOD}" -/\n' + wrong),
            ("doc comment", wrong + f'/-- The revision {GOOD}. -/\ndef note := 0\n'),
            ("unused string", wrong + f'def unused : String := "{GOOD}"\n'),
            ("string with the statement", wrong + f'def unused := "require mathlib from git \\"u\\" @ \\"{GOOD}\\""\n'),
        ]:
            with self.subTest(case=name):
                status, out = run(entry(GOOD, "v4.36.0", True), entry(GOOD), lakefile(body))
                self.assertEqual(status, 1, out)
                self.assertIn(f"requires Mathlib {OTHER}", out)

    def test_an_unsupported_lakefile_fails(self):
        for name, body, message in [
            ("no requirement", "", "has 0 requirements"),
            ("only in a comment", f"-- {requirement(GOOD)}", "has 0 requirements"),
            ("two requirements", requirement(GOOD) + requirement(GOOD), "has 2 requirements"),
            ("no revision", f'require mathlib from git "{URL}"\n', "has 0 requirements"),
            ("a second form", requirement(GOOD) + 'require "leanprover-community" / "mathlib" @ git "master"\n',
             "a second requirement of mathlib"),
            ("a second form by path", requirement(GOOD) + 'require mathlib from "../mathlib"\n',
             "a second requirement of mathlib"),
            ("a tag", requirement("v4.36.0"), "is not a full commit hash"),
            ("an open comment", requirement(GOOD) + "/- open\n", "ends inside a block comment"),
        ]:
            with self.subTest(case=name):
                status, out = run(entry(GOOD, "v4.36.0", True), entry(GOOD), lakefile(body))
                self.assertEqual(status, 1, out)
                self.assertIn(message, out)

    def test_a_malformed_manifest_fails(self):
        for curve, message in [({"name": "mathlib", "rev": "main"}, "not a full commit hash"),
                               ({"name": "other2"}, "has 0 entries for mathlib")]:
            with self.subTest(curve=curve):
                status, out = run(entry(GOOD, "v4.36.0", True), curve, lakefile(requirement(GOOD)))
                self.assertEqual(status, 1)
                self.assertIn(message, out)


class Repository(unittest.TestCase):
    def test_the_packages_pass(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = c.check(ROOT)
        self.assertEqual(status, 0, out.getvalue())


if __name__ == "__main__":
    unittest.main()
