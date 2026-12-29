"""2026 personal effects, goods imports and vessel procedures. Isolated database only."""
from decimal import Decimal, ROUND_HALF_UP
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT.resolve() / "scripts/lean_law.py"
RULE = ROOT.resolve() / "rules/individual/Customs.lean"
META = RULE.with_suffix(".json")
RID = "cn.ind.customs"


class CustomsTests(unittest.TestCase):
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

    def lean(self, examples, source=RULE):
        spec = importlib.util.spec_from_file_location("law", CLI)
        law = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(law)
        code = source.read_text(encoding="utf-8") + "\nopen CN.Individual.Customs\n" + examples
        (self.work / "Case.lean").write_text(code, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "customs", "Case.lean")

    def test_roundtrip_and_foreign_visitor(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        for q in ("港澳进境行李", "进口环节增值税", "船舶吨税", "消费税"):
            rows = self.cli("search", q, "--jurisdiction", "CN")["candidates"]
            self.assertEqual([(r["version"], r["digest"]) for r in rows if r["id"] == RID],
                             [("1", stored["digest"])])
        export = self.work / "Export.lean"
        result = self.cli("show", RID, "1", "--out", export)
        self.assertEqual(result["digest"], stored["digest"])
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        meta = json.loads(META.read_text(encoding="utf-8"))
        self.assertEqual(result["metadata"], meta)
        for name in [meta["symbol"], *meta["tests"]]:
            self.assertIn(f"'{name}' does not depend on any axioms", result["receipt"]["log"].splitlines())
        # Visitor returns to their usual home abroad. HK route alone does not confer the resident quota.
        log = self.lean("""
theorem visitorViaHK : luggage 2026 ⟨some false, some .hkMacao, some 30, some 1, some false⟩
    (some .personal) (some 300000) (some true) (some 13) = .combined 300000 39000 := by decide
#print axioms visitorViaHK
""", source=export)
        self.assertIn("'visitorViaHK' does not depend on any axioms", log.splitlines())

    def test_limits_and_exception_paths(self):
        self.lean("""
def person : Traveller := ⟨some true, some .hkMacao, some 18, some 1, some false⟩
example : shopWithin 2026 person (some 1200000) (some 300001) = some false := by decide
example : shopWithin 2026 person (some 1200001) (some 1) = some false := by decide
example : allowance 2026 {person with journey := some .special} = none := by decide
example : allowance 2026 {person with entries15 := some 0} = none := by decide
example : allowance 2026 {person with crew := some true} = some .serviceNeeds := by decide
example : luggage 2026 person (some .personal) (some 1200001) none (some 13) = .review := by decide
example : luggage 2026 person (some .personal) (some 1200005) (some false) (some 20) =
    .combined 5 1 := by decide
example : luggage 2026 person none (some 100) none none = .review := by decide
example : luggage 2025 person (some .personal) (some 100) none none = .review := by decide
example : parcel 2026 (some .personal) (some 200000) none (some 13) = .combined 200000 26000 := by decide
example : parcel 2026 (some .personal) (some 200100) (some true) (some 50) =
    .combined 200100 100050 := by decide
example : parcel 2026 (some .personal) (some 200001) none (some 13) = .review := by decide
example : parcel 2026 (some .personal) (some 25001) none (some 20) = .review := by decide
example : parcel 2026 (some .personal) (some 25000) none (some 9) = .review := by decide
example : parcel 2026 (some .goods) none none none = .goodsRules := by decide
example : excisePayer 2026 none = none := by decide
example : tonnage 2026 (some true) (some .newEntry) (some false) (some 100) (some 150) =
    some (.apply 15000) := by decide
example : tonnage 2026 (some true) (some .newEntry) (some true) none none =
    some .claimExemption := by decide
example : tonnage 2026 (some true) (some .expiredInPort) none (some 100) (some 150) = none := by decide
example : tonnage 2026 (some false) (some .valid) none none none = none := by decide
""")

    def test_import_calculation(self):
        def fen(n):
            return int(n.quantize(Decimal(1), rounding=ROUND_HALF_UP))

        cases = []
        for price in (1000000, 1000005, 1123456):
            for d, c, v in ((0, 0, 900), (1000, 0, 1300), (1000, 1500, 1300), (500, 2000, 1300)):
                duty = fen(Decimal(price) * d / 10000)
                excise = fen((Decimal(price + duty) / (1 - Decimal(c) / 10000)) * c / 10000)
                vat = fen(Decimal(price + duty + excise) * v / 10000)
                cases.append(f"""example : goodsTaxes 2026 (some true) (some {price}) (some {d})
    (some {c}) (some {v}) = some ({duty}, {excise}, {vat}) := by decide""")
        self.lean("\n".join(cases) + """
example : goodsTaxes 2026 none (some 1000000) (some 1000) (some 0) (some 1300) = none := by decide
example : goodsTaxes 2026 (some true) (some 100000) (some 500) (some 0) (some 1300) = none := by decide
example : goodsTaxes 2026 (some true) (some 1000000) (some 1000) (some 10000) (some 1300) = none := by decide
example : goodsTaxes 2026 (some true) (some 1000000) (some 1000) (some 0) (some 600) = none := by decide
""")


if __name__ == "__main__":
    unittest.main(verbosity=2)
