"""Personal pension time windows, account limits and independent official example."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
RULE = ROOT / "rules/pit/Pension.lean"
META = RULE.with_suffix(".json")
CLI = ROOT / "scripts/lean_law.py"


class PensionTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        proc = subprocess.run([sys.executable, CLI, *args], cwd=self.work, env=self.env,
                              text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
        return json.loads(proc.stdout)

    def prove(self, claims, rule=RULE, extra=""):
        lean = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean)
        code = rule.read_text(encoding="utf-8") + "\n" + extra + "\nopen CN.PIT.Pension\n"
        code += "".join(f"example : {claim} := by decide\n" for claim in claims)
        proc = subprocess.run([lean, "--stdin"], cwd=self.work, env=self.env,
                              text=True, capture_output=True, input=code, timeout=90)
        self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
        self.assertNotIn("warning:", proc.stdout + proc.stderr)

    def test_registry_and_hunan_example(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        hits = self.cli("search", "个人养老金", "--jurisdiction", "CN")["candidates"]
        hit, = [r for r in hits if r["id"] == "cn.pit.pension" and r["version"] == "1"]
        export = self.work / "Pension.lean"
        shown = self.cli("show", "cn.pit.pension", "1", "--out", export)
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        self.assertEqual(stored["digest"], hit["digest"])
        self.assertEqual(stored["digest"], shown["digest"])
        self.assertEqual(shown["legal_review"], "PENDING")
        self.assertEqual(shown["receipt"]["checked_symbols"],
                         [shown["metadata"]["symbol"], *shown["metadata"]["tests"]])
        self.assertNotIn("warning:", shown["receipt"]["log"])
        # Hunan HRSS 2025-05-13: taxable 50,000 -> 38,000, tax falls by 1,200.
        # Added assumptions: 2024-12-15, qualifying account and voucher, no prior use.
        deduction = "assess 20241215 none (some true) (.contribution (some 1200000) (some true) (some 0))"
        tax = "CN.PIT.Comprehensive.taxHundredths"
        self.prove([f"{deduction} = some 1200000",
                    f"({deduction}).map (fun x => 5000000 - x) = some 3800000",
                    f"({deduction}).map (fun x => {tax} 5000000 - {tax} (5000000 - x)) = some 12000000"],
                   export, RULE.with_name("Comprehensive.lean").read_text(encoding="utf-8"))

    def test_coverage_and_access(self):
        claims = []
        for date in (20220101, 20221124, 20221125, 20231231, 20240101, 20240229, 20241214,
                     20241215, 20250101, 20261231):
            for pilot in (True, False):
                flag = str(pilot).lower()
                scope = pilot or date >= 20240101
                opened = (pilot and date >= 20221125) or date >= 20241215
                claims += [f"taxCoverage {date} (some {flag}) = some {str(scope).lower()}",
                           f"access {date} (some {flag}) = some {str(opened).lower()}",
                           f"assess {date} (some {flag}) (some true) (.withdrawal (some 10000)) = "
                           + ("some 300" if scope and opened else "none")]
        for date in (20211231, 20250229, 20240021, 20240931, 20241200, 20270101):
            claims.append(f"assess {date} (some true) (some true) (.withdrawal (some 10000)) = none")
        self.prove(claims)

    def test_limits_and_receipts(self):
        claims = []
        base = "assess 20250915 none (some true) "
        for paid in (0, 1, 800000, 1199999, 1200000, 1200001, 3600000):
            for used in (0, paid//2, paid, paid+1):
                result = f"some {paid-used}" if used <= paid <= 1200000 else "none"
                claims.append(base + f"(.contribution (some {paid}) (some true) (some {used})) = {result}")
            result = f"some {paid*3//100}" if paid and paid*3 % 100 == 0 else "none"
            claims.append(base + f"(.withdrawal (some {paid})) = {result}")
        for args in ("none (some true) (some 0)", "(some 100) none (some 0)",
                     "(some 100) (some true) none", "(some 100) (some false) (some 0)"):
            claims.append(base + f"(.contribution {args}) = none")
        claims += [base + "(.withdrawal none) = none",
                   "assess 20241214 none (some true) (.withdrawal (some 100)) = none",
                   "assess 20251214 none (some false) (.withdrawal (some 100)) = none"]
        self.prove(claims)


if __name__ == "__main__":
    unittest.main()
