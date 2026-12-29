"""Run standalone continuing education checks against an isolated rule registry."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
SRC = ROOT / "rules/pit/Education.lean"
META = SRC.with_suffix(".json")
ID = "cn.pit.education"


class EducationTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.tmp = Path(scratch.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.tmp / "rules.sqlite3"), PYTHONDONTWRITEBYTECODE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(key, None)

    def cli(self, *args, script="lean_law.py"):
        proc = subprocess.run([sys.executable, "-B", ROOT / "scripts" / script, *args],
                              cwd=self.tmp, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def prove(self, claims, source=SRC):
        lean = self.env.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to a Lean 4 executable")
        lines = [source.read_text(encoding="utf-8"), "open CN.PIT.Education"]
        for i, claim in enumerate(claims):
            lines.extend([f"theorem replay{i} : {claim} := by decide", f"#print axioms replay{i}"])
        proc = subprocess.run([lean, "--stdin"], cwd=self.tmp, env=self.env, input="\n".join(lines),
                              text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(proc.stderr, "")
        self.assertEqual(proc.stdout.splitlines(),
                         [f"'replay{i}' does not depend on any axioms" for i in range(len(claims))])

    def test_store_export_and_official_examples(self):
        rule = json.loads(META.read_text(encoding="utf-8"))
        stored = self.cli("store", META, SRC)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["db"], self.env["LEAN_LAW_DB"])
        for term in ["继续教育", "职业资格目录", "48个月", "培训合格证"]:
            hit, = [x for x in self.cli("search", term, "--jurisdiction", "CN")["candidates"] if x["id"] == ID]
            self.assertEqual((hit["version"], hit["digest"]), ("1", stored["digest"]))
        target = self.tmp / "Replay.lean"
        shown = self.cli("show", ID, "1", "--out", target)
        self.assertEqual(target.read_bytes(), SRC.read_bytes())
        self.assertEqual(shown["metadata"], rule)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(shown["legal_review"], "PENDING")
        names = re.findall(r"^theorem (\w+)", target.read_text(encoding="utf-8"), re.M)
        self.assertEqual(rule["tests"], ["CN.PIT.Education." + name for name in names])
        checks = [rule["symbol"], *rule["tests"]]
        self.assertEqual(shown["receipt"]["checked_symbols"], checks)
        self.assertEqual(shown["receipt"]["log"].splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in checks])
        self.cli("build", script="theorems.py")
        item = self.cli("show", "CN.PIT.Education.chongqingTraining", "--module", ID, "--version", "1",
                        script="theorems.py")
        self.assertEqual(item["status"], "FOUND")
        self.assertIn("certFen 2023", item["statement"])
        # The Chongqing notice establishes only the status of one training certificate.
        self.prove(["certFen 2023 (.qualification (some 2023) (some false)) = some 0",
                    "annual 2023 none (some [.training]) = none",
                    "annual 2025 (some (.domestic 0 12)) (some [.qualification (some 2025) (some true)])"
                    " = some 840000"], target)

    def test_month_window(self):
        claims = []
        for prior in [0, 1, 35, 36, 37, 44, 47, 48, 49, 72]:
            for months in range(13):
                n = sum(prior + i <= 48 for i in range(1, months + 1))
                claims.append(f"annual 2025 (some (.domestic {prior} {months})) (some []) = some {n*40000}")
        claims.extend(["annual 2022 (some (.domestic 36 12)) (some []) = some 480000",
                       "annual 2022 (some (.domestic 37 1)) (some []) = none",
                       "annual 2025 (some (.domestic 0 13)) (some []) = none"])
        self.prove(claims)

    def test_certificates_and_uncertainty(self):
        valid = ".qualification (some 2025) (some true)"
        unknown = ".qualification (some 2025) none"
        claims = [f"annual 2025 (some .abroad) (some [{valid}, {unknown}]) = some 360000",
                  f"annual 2025 (some .parents) (some [{unknown}, {valid}, {valid}]) = some 360000",
                  f"annual 2025 (some .skip) (some [.training, {unknown}]) = none",
                  "certFen 2025 (.qualification (some 0) (some true)) = none",
                  "certFen 2025 (.qualification none (some false)) = some 0",
                  "annual 2025 (some .skip) (some [.training]) = some 0"]
        for year in range(2022, 2027):
            for issue in range(2021, 2028):
                for listed in ("none", "(some true)", "(some false)"):
                    expected = "some 0" if issue != year or "false" in listed else (
                        "some 360000" if "true" in listed else "none")
                    claims.append(f"certFen {year} (.qualification (some {issue}) {listed}) = {expected}")
        self.prove(claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
