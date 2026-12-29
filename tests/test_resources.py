"""Verify the individual resource rules in an isolated library and reuse exported Lean."""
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
RULE = ROOT / "rules/individual/Resources.lean"
META = RULE.with_suffix(".json")
RULE_ID = "cn.ind.resources"


class ResourcesTests(unittest.TestCase):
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

    def lean(self, code):
        spec = importlib.util.spec_from_file_location("law", CLI)
        law = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(law)
        (self.work / "Case.lean").write_text(code, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "resources", "Case.lean")

    def test_roundtrip_and_relief(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        for term in ("资源税", "水资源税", "耕地占用税", "环保税", "环境保护税", "烟叶税"):
            hits = self.cli("search", term, "--jurisdiction", "CN")["candidates"]
            self.assertEqual([(r["version"], r["digest"]) for r in hits
                              if r["id"] == RULE_ID and r["origin"] == "local"],
                             [("1", stored["digest"])])
        path = self.work / "Returned.lean"
        shown = self.cli("show", RULE_ID, "1", "--out", path)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(path.read_bytes(), RULE.read_bytes())
        meta = json.loads(META.read_text(encoding="utf-8"))
        self.assertEqual(shown["metadata"], meta)
        for name in [meta["symbol"], *meta["tests"]]:
            self.assertIn(f"'{name}' does not depend on any axioms", shown["receipt"]["log"].splitlines())

        # Equal amounts under three heads. Only two are covered by the additional 50% relief.
        log = self.lean(path.read_text(encoding="utf-8") + "\n" +
                        RULE.with_name("Relief.lean").read_text(encoding="utf-8") + """
open CN.Individual.Resources CN.Individual.Relief
theorem waterExcluded :
    payable 2026 .water (some true)
      (amountOnly (assess 2026 (.water (.ordinaryDirect (some 200) (some 50))))) =
      some 10000 := by decide
theorem mineralIncluded :
    payable 2026 .resource (some true)
      (amountOnly (assess 2026 (.mineral (some true) (.salesValue (some 200000) (some 500))))) =
      some 5000 := by decide
theorem farmlandIncluded :
    payable 2026 .farmland (some true)
      (amountOnly (assess 2026 (.land (.named (some true)) .ordinary (some 10) (some 1000)))) =
      some 5000 := by decide
#print axioms waterExcluded
#print axioms mineralIncluded
#print axioms farmlandIncluded
""")
        for name in ("waterExcluded", "mineralIncluded", "farmlandIncluded"):
            self.assertIn(f"'{name}' does not depend on any axioms", log.splitlines())

    def test_housing_grid(self):
        examples = []
        for area in (99, 100, 101, 119, 120, 121):
            for price in (1999, 2000):
                if area > 120:
                    result = ".review .relief"
                elif area <= 100:
                    result = ".exempt"
                else:
                    tax, remainder = divmod((area - 100) * price, 2)
                    result = ".review .rounding" if remainder else f".amountFen {tax}"
                examples.append(f"""example : assess 2026 (.land (.named (some true))
                  (.ruralNewOwnHome (some 120) (.approvedMove (some 100)))
                  (some {area}) (some {price})) = {result} := by decide""")
        self.lean(RULE.read_text(encoding="utf-8") + "\nopen CN.Individual.Resources\n" +
                  "\n".join(examples))

    def test_roles_and_unresolved_cases(self):
        self.lean(RULE.read_text(encoding="utf-8") + """
open CN.Individual.Resources
example : assess 2026 (.mineral (some false) .other) = .notTaxpayer := by decide
example : assess 2026 (.mineral (some true) (.salesValue (some 1) none)) = .review .rate := by decide
example : assess 2026 (.water (.ordinaryDirect none (some 100))) = .review .basis := by decide
example : assess 2026 (.water (.ordinaryDirect (some 100) (some 0))) = .review .rate := by decide
example : assess 2026 (.water (.farmWithinQuota (some false))) = .review .relief := by decide
example : assess 2026 (.water .ownCollectivePond) = .noLevy := by decide
example : assess 2026 (.land (.unapproved (some true)) .ordinary (some 5) (some 1000)) =
    .amountFen 5000 := by decide
example : assess 2026 (.land (.named (some true)) .farmIrrigation none none) = .noLevy := by decide
example : assess 2026 (.land (.named (some true)) (.ruralNewOwnHome none .ordinary)
    (some 100) (some 1000)) = .review .relief := by decide
example : assess 2026 (.pollution (some true) .compliantSolidStorage) = .noLevy := by decide
example : assess 2026 (.pollution (some true) .farmingExceptLargeBreeding) = .exempt := by decide
example : assess 2026 (.pollution (some true) (.solid (some 3) (some 2500))) =
    .amountFen 7500 := by decide
example : assess 2026 (.tobacco .unclear) = .review .person := by decide
example : assess 2026 .unknown = .review .activity := by decide
""")


if __name__ == "__main__":
    unittest.main(verbosity=2)
