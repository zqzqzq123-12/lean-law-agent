"""Offline checks for housing sale rules. No service or installed rule database required."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT / "scripts/lean_law.py"
RULE = ROOT / "rules/individual/Housing.lean"
META = RULE.with_suffix(".json")
RULE_ID = "cn.ind.housing"


class HousingTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        result = subprocess.run([sys.executable, "-B", CLI, *args], cwd=self.work, env=self.env,
                                text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def check_lean(self, extra):
        spec = importlib.util.spec_from_file_location("law", CLI)
        law = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(law)
        code = RULE.read_text(encoding="utf-8") + "\nopen CN.Ind.Housing\n" + extra
        (self.work / "Case.lean").write_text(code, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "housing", "Case.lean")

    def test_store_search_export(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        for word in ("满五唯一", "个人销售住房", "140平方米", "外籍买房"):
            found = self.cli("search", word, "--jurisdiction", "CN")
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

    def test_scope_and_evidence(self):
        self.check_lean("""
example : assess 202601 none (some true) (.sellerVAT (some 2) (some false) none none) =
    .unknown := by decide
example : assess 202601 (some true) none (.sellerVAT (some 2) (some false) none none) =
    .unknown := by decide
example : assess 202601 (some true) (some false) (.sellerPIT (some 5) (some true) none none none) =
    .outside := by decide
example : assess 202601 (some false) (some true)
    (.buyerDeed (some 0) (some 13999) (some true) none) = .outside := by decide
example : assess 202601 (some true) (some true)
    (.buyerDeed (some 0) (some 14000) (some false) none) = .unknown := by decide
example : assess 202601 (some true) (some true)
    (.buyerDeed (some 0) (some 0) (some true) none) = .invalid := by decide
example : assess 202601 (some true) (some true)
    (.buyerDeed (some 2) (some 13999) (some true) none) = .noDeedPreference := by decide
example : assess 202601 (some true) (some true)
    (.sellerVAT (some 1) (some false) none none) = .unknown := by decide
example : assess 202601 (some true) (some true)
    (.sellerVAT (some 1) (some false) (some false) none) = .exempt := by decide
example : assess 202601 (some true) (some true)
    (.sellerPIT none (some false) (some 50000000) (some 30000000) none) =
    .rate 2000 none none := by decide
""")

    def test_same_sale_different_taxpayers(self):
        # When exempt after two years, the entire 1.03m is the agreed net amount.
        # If sold before two years the 30k VAT is excluded once from both other bases.
        log = self.check_lean("""
def linked (years : Nat) : Result × Result :=
  let net := saleNet 202601 (some true) (some true) (some years) (some false)
    (some true) (some 103000000)
  (assess 202601 (some true) (some true) (.buyerDeed (some 1) (some 14001) (some true) net),
   assess 202601 (some true) (some true) (.sellerPIT (some years) (some true) net
     (some 70000000) (some 5000000)))
theorem saleYears :
    linked 1 = (.rate 200 (some 100000000) (some 2000000),
                .rate 2000 (some 25000000) (some 5000000)) ∧
    linked 2 = (.rate 200 (some 103000000) (some 2060000),
                .rate 2000 (some 28000000) (some 5600000)) ∧
    linked 5 = (.rate 200 (some 103000000) (some 2060000), .exempt) := by decide
#print axioms saleYears
""")
        self.assertIn("'saleYears' does not depend on any axioms", log.splitlines())


if __name__ == "__main__":
    unittest.main(verbosity=2)
