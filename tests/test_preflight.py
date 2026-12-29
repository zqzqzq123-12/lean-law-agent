"""Verify that bad drafts are rejected before a proof or PDF is attempted."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv('LEAN_LAW_SKILL', Path(__file__).resolve().parents[1]))


class Preflight(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name)
        self.src = self.path / "src"
        shutil.copytree(ROOT / "examples/foreign-sale", self.src)
        self.file = self.src / "brief.json"
        self.draft = json.loads(self.file.read_text(encoding="utf-8"))

    def cli(self, *args, success=False, query="", **env):
        result = subprocess.run(
            [sys.executable, "-B", ROOT / "scripts/tax_case.py", *args],
            input=query, cwd=self.path, capture_output=True, text=True, timeout=10,
            env=dict(os.environ, LEAN_LAW_BIN=str(self.path / "absent"), **env))
        self.assertNotIn("Traceback", result.stderr)
        self.assertEqual(result.returncode, 0 if success else 2, result.stderr)
        return json.loads(result.stdout) if success else result.stderr

    def lint(self, data):
        self.file.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        return self.cli("lint", self.src)

    def test_read_only_validation(self):
        before = {f.name: f.read_bytes() for f in self.src.iterdir() if f.is_file()}
        response = self.cli("lint", self.src, success=True)
        self.assertEqual(response["status"], "READY_FOR_LEAN")
        self.assertFalse(response["lean_executed"])
        self.assertEqual(len(response["claims"]), 24)
        self.assertEqual(before, {f.name: f.read_bytes() for f in self.src.iterdir() if f.is_file()})

    def test_invalid_types_fail_cleanly(self):
        d = self.draft
        for data in [[], None, dict(d, money=[]), dict(d, diagram=9),
                     dict(d, diagram=dict(type="bars", title="金额", nodes=[[]]*3)),
                     dict(d, money={"amountDue": "NaN"}), dict(d, heads="abc")]:
            with self.subTest(shape=type(data)):
                self.assertIn("未交付", self.lint(data))

    def test_missing_claim_and_dangling_link(self):
        self.draft["citations"][0]["claims"] = ["caseNotDefined"]
        self.assertIn("caseNotDefined", self.lint(self.draft))
        (self.src / "Claim.lean").unlink()
        self.assertIn("Claim.lean", self.lint(self.draft))

    def test_nonconsecutive_periods(self):
        self.draft["period"] = "2024、2026 年度"
        self.assertIn("日期", self.lint(self.draft))

    def test_absent_database(self):
        target = self.path / "missing.sqlite3"
        self.assertIn("NO_LIBRARY", self.cli("plan", "--on", "2025", query="售房", LEAN_LAW_DB=str(target)))
        self.assertFalse(target.exists())

    def test_no_silent_truncation(self):
        self.assertIn("32000", self.cli("triage", query="房"*32001))

    def test_lean_failure_has_no_packet(self):
        dest = self.path / "out"
        error = self.cli("build", self.src, "--out", dest, "--no-pdf")
        self.assertIn("LEAN_UNAVAILABLE", error)
        self.assertFalse(dest.exists())
        self.assertFalse(list(self.path.glob(".pit-*")))
