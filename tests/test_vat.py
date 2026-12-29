"""Boundary values, evidence gates and isolated store/readback for cn.ind.vat."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
RULE = ROOT.resolve() / "rules/individual/Vat.lean"
META = RULE.with_suffix(".json")
CLI = ROOT.resolve() / "scripts/lean_law.py"


class VatTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.lean = os.environ.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(self.lean, "Set LEAN_LAW_BIN or add Lean 4 to PATH")
        self.env = dict(os.environ, LEAN_LAW_BIN=self.lean,
                        LEAN_LAW_DB=str(self.work / "vat.sqlite3"), PYTHONDONTWRITEBYTECODE="1")
        for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(name, None)

    def run_checked(self, *args):
        run = subprocess.run(args, stdin=subprocess.DEVNULL, text=True, capture_output=True,
                             timeout=90, env=self.env, cwd=self.work)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertNotIn("warning:", run.stdout + run.stderr)
        return run.stdout

    def cli(self, *args):
        return json.loads(self.run_checked(sys.executable, "-B", CLI, *args))

    def prove(self, claims, rule=RULE):
        case = self.work / "Case.lean"
        case.write_text(rule.read_text(encoding="utf-8") + "\nopen CN.Individual.Vat\n" + claims,
                        encoding="utf-8")
        return self.run_checked(self.lean, case)

    def test_store_readback_and_reuse(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual((stored["status"], stored["legal_review"]), ("STORED", "PENDING"))
        self.assertEqual(stored["db"], self.env["LEAN_LAW_DB"])
        self.assertEqual(self.cli("store", META, RULE)["status"], "UNCHANGED")
        for phrase in ("按次起征点", "城建税", "七类服务"):
            found = self.cli("search", phrase, "--jurisdiction", "CN")["candidates"]
            self.assertEqual([(r["id"], r["version"], r["digest"]) for r in found
                              if r["origin"] == "local"], [("cn.ind.vat", "1", stored["digest"])])
        out = self.work / "FromStore.lean"
        shown = self.cli("show", "cn.ind.vat", "1", "--out", out)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(out.read_bytes(), RULE.read_bytes())
        meta = json.loads(META.read_text(encoding="utf-8"))
        self.assertEqual(shown["metadata"], meta)
        for name in [meta["symbol"], *meta["tests"]]:
            self.assertIn(f"'{name}' does not depend on any axioms", shown["receipt"]["log"].splitlines())
        # Tax authority Q25. Separate single-buyer withholding from total daily VAT.
        log = self.prove("""
theorem separateBuyers :
    withholding 2026 11 .natural .day .coveredUnpaid (.net [50_000]) = some .reportOnly ∧
    withholding 2026 11 .natural .day .coveredUnpaid (.net [80_000]) = some .reportOnly ∧
    withholding 2026 11 .natural .day .coveredUnpaid (.net [150_000]) = some .withholdAndReport ∧
    assess 2026 .natural .day (.net [50_000, 80_000, 150_000]) .ordinary =
      some (100_000, 280_000, 1, some 2_800) := by decide
#print axioms separateBuyers
#print axioms CN.Individual.Vat.withholding
#print axioms CN.Individual.Vat.cityTax
""", out)
        for name in ("separateBuyers", "CN.Individual.Vat.withholding", "CN.Individual.Vat.cityTax"):
            self.assertIn(f"'{name}' does not depend on any axioms", log.splitlines())

    def test_one_fen_grid(self):
        claims = []
        for kind, period, limit in (("natural", "day", 100_000),
                                    ("natural", "naturalMonthly", 10_000_000),
                                    ("smallBusiness", "day", 100_000),
                                    ("smallBusiness", "month", 10_000_000),
                                    ("smallBusiness", "quarter", 30_000_000)):
            for delta in (-1, 0, 1, 100):
                amount = limit + delta
                pct = 0 if delta < 0 else 1
                tax = "none" if amount * pct % 100 else f"some {amount * pct // 100}"
                claims.append(f"""example : assess 2027 .{kind} .{period} (.net [{amount}]) .ordinary =
                    some ({limit}, {amount}, {pct}, {tax}) := by decide""")
        self.prove("\n".join(claims))

    def test_stops_and_special_treatment(self):
        self.prove("""
example : assess 2026 .natural .day (.net [80_000]) .waiveExemption =
    some (100_000, 80_000, 1, some 800) := by decide
example : assess 2026 .smallBusiness .month (.net [10_000_000]) .waiveReduction =
    some (10_000_000, 10_000_000, 3, some 300_000) := by decide
example : assess 2026 .natural .day (.net [120_000]) .selfProducedFarm =
    some (100_000, 120_000, 0, some 0) := by decide
example : assess 2026 .natural .day (.net [120_000]) .waiveExemption = none := by decide
example : assess 2026 .natural .day (.net [70_000]) .waiveReduction = none := by decide
example : assess 2026 .natural .day (.net []) .ordinary = none := by decide
example : assess 2026 .natural .day .incomplete .ordinary = none := by decide
example : assess 2026 .natural .day (.net [120_000]) .mixed = none := by decide
example : assess 2026 .natural .unknown (.net [120_000]) .ordinary = none := by decide
example : assess 2026 .natural .day (.net [120_000]) .unknown = none := by decide
example : assess 2026 .overseas .day (.net [120_000]) .ordinary = none := by decide
example : assess 2026 .unknown .day (.net [120_000]) .ordinary = none := by decide
example : withholding 2027 1 .natural .naturalMonthly .coveredUnpaid (.net [500_000]) =
    some .outsideMeasure := by decide
example : withholding 2027 1 .smallBusiness .month .coveredUnpaid (.net [500_000]) =
    some .outsideMeasure := by decide
example : withholding 2027 1 .natural .day .coveredExempt (.net [500_000]) =
    some .reportOnly := by decide
example : withholding 2027 1 .natural .day .coveredUnpaid (.gross 500_000) = none := by decide
example : withholding 2027 13 .natural .day .coveredUnpaid (.net [500_000]) = none := by decide
example : withholding 2027 1 .natural .day .unknown (.net [500_000]) = none := by decide
example : cityTax 2026 .natural .city .importedGoods (some 0) = some (0, 7, some 0) := by decide
example : cityTax 2026 .natural .city .unknown (some 0) = none := by decide
example : cityTax 2026 .natural .unknown (.domestic 1000 0) (some 0) = none := by decide
example : cityTax 2026 .natural .city (.domestic 1000 0) none = none := by decide
example : cityTax 2026 .unknown .city (.domestic 1000 0) (some 0) = none := by decide
example : cityTax 2027 .natural .city (.domestic 100 0) (some 0) = some (100, 7, none) := by decide
""")


if __name__ == "__main__":
    unittest.main(verbosity=2)
