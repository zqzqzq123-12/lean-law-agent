"""Offline checks for repurchase rules. No service or installed rule database required."""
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
RULE = ROOT / "rules/individual/Repurchase.lean"
META = RULE.with_suffix(".json")
RULE_ID = "cn.ind.repurchase"


class RepurchaseTests(unittest.TestCase):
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
        code = RULE.read_text(encoding="utf-8") + "\nopen CN.Ind.Repurchase\n" + extra
        (self.work / "Case.lean").write_text(code, encoding="utf-8")
        return law.run(law.lean_binary(), self.work, "repurchase", "Case.lean")

    def test_store_search_export(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["legal_review"], "PENDING")
        for word in ("居民换购住房", "先卖后买", "产权份额", "换房退税"):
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

    def test_dates_and_eligibility(self):
        checks = [
            ("sold := some 20220930", ".outside"),
            ("sold := some 20221001", ".amount 2500000"),
            ("sold := some 20231231, bought := some 20240101", ".amount 2500000"),
            ("sold := some 20231115, bought := some 20241114", ".amount 2500000"),
            ("sold := some 20240229, bought := some 20250228", ".unknown"),
            ("sold := some 20240229, bought := some 20250301", ".ineligible"),
            ("sold := some 20250229", ".invalid"),
            ("bought := some 20230431", ".invalid"),
            ("bought := some 20230101, sold := some 20230101", ".unknown"),
            ("bought := some 20231001", ".unknown"),
            ("bought := some 20231001, boundaryOK := some true", ".amount 2500000"),
            ("bought := some 20231001, boundaryOK := some false", ".ineligible"),
            ("bought := some 20231002, boundaryOK := some true", ".ineligible"),
            ("bought := some 20230101, sold := some 20230102", ".ineligible"),
            ("sold := none", ".unknown"),
            ("sameCity := some false", ".ineligible"),
            ("sameCity := none", ".unknown"),
            ("owner := some false", ".ineligible"),
            ("inScope := none", ".unknown"),
            ("inScope := some false", ".outside"),
            ("formalities := none", ".unknown"),
            ("evidence := some false", ".pending"),
            ("pricesVerified := none", ".unknown"),
            ("buyShare := none", ".unknown"),
            ("saleShare := some (3,2)", ".invalid"),
            ("buyNet := some 0", ".invalid"),
            ("saleNet := none", ".unknown"),
            ("paid := some 0", ".amount 0"),
            ("paid := none", ".unknown"),
        ]
        self.check_lean("""
def specimen : Facts := {
  inScope := some true, sold := some 20221001, bought := some 20230501,
  sameCity := some true, owner := some true, formalities := some true,
  evidence := some true, pricesVerified := some true, saleNet := some 240000000,
  buyNet := some 150000000, paid := some 4000000, saleShare := some (1,1), buyShare := some (1,1) }
""" + "\n".join(f"example : assess {{ specimen with {change} }} = {result} := by decide"
                 for change, result in checks))

    def test_refund_against_exact_fractions(self):
        from fractions import Fraction
        import itertools
        examples = []
        for old, new, sold, bought in itertools.product(
            (100000001, 200000000), (100000001, 150000000, 300000000),
            ((1, 1), (1, 2), (2, 3)), ((1, 1), (2, 5), (1, 3))
        ):
            paid = 2_000_000
            ratio = Fraction(new, old) * Fraction(*bought) / Fraction(*sold)
            value = paid * min(Fraction(1), ratio)
            expr = f"byShare {old} {new} {paid} {sold} {bought}"
            if value.denominator == 1:
                goal = f"{expr} = .amount {value.numerator}"
            else:
                goal = f"equiv ({expr}) {value.numerator} {value.denominator} = true"
            examples.append(f"example : {goal} := by decide")
        self.check_lean("""
def equiv (r : Result) (n d : Nat) : Bool :=
  match r with
  | .fraction a b => decide (b > 0 ∧ a * d = b * n)
  | _ => false
""" + "\n".join(examples))


if __name__ == "__main__":
    unittest.main(verbosity=2)
