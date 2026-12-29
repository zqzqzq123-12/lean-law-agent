"""Offline checks for repurchase_return rules. No service or installed rule database required."""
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
RULE = ROOT / "rules/individual/RepurchaseReturn.lean"
META = RULE.with_suffix(".json")
RULE_ID = "cn.ind.repurchase_return"


class RepurchaseReturnTests(unittest.TestCase):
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
        code = RULE.read_text(encoding="utf-8") + "\nopen CN.Ind.RepurchaseReturn\n" + extra
        (self.work / "Case.lean").write_text(code, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "repurchase_return", "Case.lean")

    def test_store_search_export(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        for word in ("撤销网签", "撤销备案", "缴回退税", "次月十五日"):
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

    def test_calendar_month_ends(self):
        import calendar
        from datetime import date, timedelta
        rows = []
        for i in range(63):
            year, month0 = divmod(2022 * 12 + 9 + i, 12)
            month = month0 + 1
            end = date(year, month, calendar.monthrange(year, month)[1])
            nominal = (end + timedelta(days=15)).strftime("%Y%m%d")
            for day in (end.replace(day=1), end):
                rows.append(f"example : nominalDate {day:%Y%m%d} = {nominal} := by decide")
        self.check_lean("\n".join(rows))

    def test_trigger_and_financial_evidence(self):
        rows = [
            ("inScope := some false", ".outside"),
            ("inScope := none", ".unknown"),
            ("bought := some 20220930", ".outside"),
            ("bought := some 20280101", ".outside"),
            ("occurred := some 20260229", ".invalid"),
            ("occurred := some 20260228", ".invalid"),
            ("receivedOn := some 20260820", ".outside"),
            ("asOf := some 20260701", ".invalid"),
            ("verifiedDeadline := some 20260814", ".outside"),
            ("change := .filingCancelled", ".unknown"),
            ("change := .filingCancelled, lost := some false", ".noTrigger"),
            ("change := .voidContract, lost := none", ".unknown"),
            ("change := .revoked, lost := some false", ".noTrigger"),
            ("change := .otherConfirmed, received := none", ".receiptUnknown (some 20260815) none"),
            ("returned := some 2250001", ".invalid"),
            ("received := some 0, returned := some 1", ".invalid"),
            ("received := some 0, receivedOn := some 20260501", ".invalid"),
            ("asOf := some 20260830",
             ".due (some 2250000) (some 2250000) (some 20260815) none .unverified"),
            ("verifiedDeadline := some 20260817, asOf := some 20260817",
             ".due (some 2250000) (some 2250000) (some 20260815) (some 20260817) .throughDeadline"),
            ("returned := some 2249999, verifiedDeadline := some 20260817, asOf := some 20260818",
             ".due (some 2250000) (some 1) (some 20260815) (some 20260817) .pastDeadline"),
            ("returned := some 2250000, verifiedDeadline := some 20260817, asOf := some 20260818",
             ".due (some 2250000) (some 0) (some 20260815) (some 20260817) .settled"),
        ]
        self.check_lean("""
def exampleCase : Facts := {
  inScope := some true, bought := some 20260316, change := .released, lost := some true,
  occurred := some 20260720, received := some 2250000, returned := some 0 }
""" + "\n".join(f"example : assess {{ exampleCase with {change} }} = {expected} := by decide"
                 for change, expected in rows))

    def test_join_to_original_without_assuming_receipt(self):
        original = RULE.with_name("Repurchase.lean").read_text(encoding="utf-8")
        log = self.check_lean(original + """
def purchase : CN.Ind.Repurchase.Facts := {
  inScope := some true, sold := some 20251118, bought := some 20260316,
  sameCity := some true, owner := some true, formalities := some true,
  evidence := some true, pricesVerified := some true,
  saleNet := some 240000000, buyNet := some 300000000,
  saleShare := some (1,2), buyShare := some (3,10), paid := some 3000000 }
def afterRefund : CN.Ind.RepurchaseReturn.Facts := {
  inScope := some true, bought := purchase.bought, change := .released,
  lost := some true, occurred := some 20260720, returned := some 0 }
theorem joined :
    CN.Ind.Repurchase.assess purchase = .amount 2250000 ∧
    assess afterRefund = .receiptUnknown (some 20260815) none ∧
    assess { afterRefund with received := some 2250000, receivedOn := some 20260506 } =
      .due (some 2250000) (some 2250000) (some 20260815) none .unverified := by decide
#print axioms joined
""")
        self.assertIn("'joined' does not depend on any axioms", log.splitlines())


if __name__ == "__main__":
    unittest.main(verbosity=2)
