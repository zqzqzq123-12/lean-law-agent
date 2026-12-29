"""Validate the annual filing rule, isolated persistence and composition with annual tax."""
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT / "scripts/lean_law.py"
PIT = ROOT / "rules/pit"
META = PIT / "Settlement.json"
RULE = PIT / "Settlement.lean"
RULE_ID = "cn.pit.settlement"


class SettlementTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        run = subprocess.run([sys.executable, "-B", CLI, *args], cwd=self.work, env=self.env,
                             text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        return json.loads(run.stdout)

    def check_lean(self, source):
        spec = importlib.util.spec_from_file_location("law", CLI)
        law = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(law)
        (self.work / "Case.lean").write_text(source, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "settlement", "Case.lean")

    def test_roundtrip_and_composition(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        found = self.cli("search", "汇算免办400元", "--jurisdiction", "CN")
        matches = [row for row in found["candidates"]
                   if row["id"] == RULE_ID and row["origin"] == "local"]
        self.assertEqual([(r["version"], r["digest"]) for r in matches], [("1", stored["digest"])])
        out = self.work / "Exported.lean"
        shown = self.cli("show", RULE_ID, "1", "--out", out)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(out.read_bytes(), RULE.read_bytes())
        meta = json.loads(META.read_text(encoding="utf-8"))
        self.assertEqual(shown["metadata"], meta)
        for name in [meta["symbol"], *meta["tests"]]:
            self.assertIn(f"'{name}' does not depend on any axioms", shown["receipt"]["log"].splitlines())

        # Only salary, 120000 CNY, no extra deductions. Annual tax 3480, relief 80,
        # prepayment 2900. The gross-income limit applies despite the 500 CNY balance.
        annual = (PIT / "Comprehensive.lean").read_text(encoding="utf-8")
        log = self.check_lean(annual + "\n" + out.read_text(encoding="utf-8") + """
open CN.PIT
theorem composedSalary :
    settlement 2025 (some true)
      ((Comprehensive.annual 12_000_000 0 0 0 0).map fun r => r.2.2)
      (some 8_000) (some 290_000) (some 12_000_000)
      (some true) (some true) (some false) none = some (50_000, .exemptBalance) := by decide
#print axioms composedSalary
""")
        self.assertIn("'composedSalary' does not depend on any axioms", log.splitlines())

    def test_one_fen_grid(self):
        examples = []
        for income, delta in itertools.product((11_999_999, 12_000_000, 12_000_001),
                                               (-1, 0, 1, 39_999, 40_000, 40_001)):
            if delta < 0:
                status = "refundChoice"
            elif delta == 0:
                status = "noDifference"
            elif income > 12_000_000 and delta > 40_000:
                status = "mustFile"
            else:
                status = "exemptBalance"
            examples.append(f"""example : CN.PIT.settlement 2025 (some true) (some 100000)
    (some 20000) (some {80000 - delta}) (some {income}) (some true) (some true)
    (some false) none = some ({delta}, .{status}) := by decide""")
        self.check_lean(RULE.read_text(encoding="utf-8") + "\n" + "\n".join(examples))

    def test_partial_evidence(self):
        self.check_lean(RULE.read_text(encoding="utf-8") + """
open CN.PIT
example : settlement 2024 none (some 0) (some 0) (some 0) none none none none none = none := by decide
example : settlement 2025 (some true) none (some 0) (some 0) none none none none none = none := by decide
example : settlement 2026 (some true) (some 0) (some 0) none none none none none none = none := by decide
example : settlement 2027 (some true) (some 50000) (some 50000) (some 1) none
    none none (some false) (some false) = some (-1, .unknown) := by decide
example : filingFor 0 none none none (some false) none = .unknown := by decide
example : filingFor 40001 (some 12000001) none none none none = .mustFile := by decide
example : filingFor 40000 none (some true) (some true) (some false) none = .exemptBalance := by decide
example : filingFor 1 none (some true) (some true) (some true) none = .mustFile := by decide
""")


if __name__ == "__main__":
    unittest.main(verbosity=2)
