"""Isolated registry round trip and independent cross-checks for the bonus choice."""
from fractions import Fraction
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
RULE = ROOT / "rules/pit/Bonus.lean"
META = RULE.with_suffix(".json")
CLI = ROOT / "scripts/lean_law.py"
RATES = (3, 10, 20, 25, 30, 35, 45)
LIMITS = (36000, 144000, 300000, 420000, 660000, 960000)


def annual100(fen):
    """Sum marginal slices, independent of the quick deductions used by Lean."""
    lower = total = 0
    for upper, rate in zip(LIMITS, RATES):
        total += max(0, min(upper * 100, fen) - lower) * rate
        lower = upper * 100
    return total + max(0, fen - lower) * RATES[-1]


def bonus100(fen):
    monthly_yuan = Fraction(fen, 1200)
    band = sum(monthly_yuan > limit for limit in (3000, 12000, 25000, 35000, 55000, 80000))
    offset = (0, 210, 1410, 2660, 4410, 7160, 15160)[band]
    return fen * RATES[band] - offset * 10000


class BonusTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        run = subprocess.run([sys.executable, CLI, *args], cwd=self.work, env=self.env,
                             text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, (args, run.stdout, run.stderr))
        return json.loads(run.stdout)

    def prove(self, assertions, source=RULE):
        lean = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to an installed Lean 4 executable")
        code = source.read_text(encoding="utf-8") + "\nopen CN.PIT.Bonus\n"
        code += "".join(f"example : {claim} := by decide\n" for claim in assertions)
        run = subprocess.run([lean, "--stdin"], input=code, text=True, capture_output=True,
                             cwd=self.work, env=self.env, timeout=90)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        self.assertNotIn("warning:", run.stdout + run.stderr)

    def test_registry_and_reuse(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        hits = self.cli("search", "年终奖单独计税", "--jurisdiction", "CN")["candidates"]
        hit, = [h for h in hits if h["id"] == "cn.pit.bonus" and h["version"] == "1"]
        export = self.work / "Exported.lean"
        shown = self.cli("show", "cn.pit.bonus", "1", "--out", export)
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        for item in (hit, shown):
            self.assertEqual(item["digest"], stored["digest"])
            self.assertEqual(item["legal_review"], "PENDING")
        self.assertNotIn("warning:", shown["receipt"]["log"])
        # ¥72,000 + ¥18,000, deductions ¥60,000 + ¥15,000. The unused ¥3,000 matters.
        self.prove(["compareTax 2025 (some true) (some true) (some 7200000) "
                    "(some 1500000) (some 1800000) = some (54000, 45000)"], export)

    def test_every_bracket(self):
        claims = []
        for yuan in (18000, *LIMITS, 1200000):
            for delta in (-100, -1, 0, 1, 100):
                fen = yuan * 100 + delta
                annual, bonus = annual100(fen), bonus100(fen)
                claims += [f"annualTax100 {fen} = {annual}", f"bonusTax100 {fen} = {bonus}"]
                result = ("none" if annual % 100 or bonus % 100
                          else f"some ({bonus // 100}, {annual // 100})")
                claims.append(f"compareTax 2026 (some true) (some true) (some 6000000) "
                              f"(some 0) (some {fen}) = {result}")
        self.prove(claims)

    def test_scope_and_fractional_components(self):
        args = ["2026", "(some true)", "(some true)", "(some 8000000)", "(some 0)", "(some 1800000)"]
        claims = []
        for index, invalid in ([(i, "none") for i in range(1, 6)] +
                               [(0, "2023"), (0, "2028"), (1, "(some false)"),
                                (2, "(some false)"), (5, "(some 0)")]):
            case = args.copy()
            case[index] = invalid
            claims.append("compareTax " + " ".join(case) + " = none")
        # In the first case sub-fen pieces cancel in the sum. In the second only
        # the combined tax is fractional. In the third a non-yuan bonus is exact.
        for income, bonus, result in [(6000001, 1799999, "none"),
                                      (5999999, 1800000, "none"),
                                      (6000000, 3600010, "some (339001, 108001)")]:
            claims.append(f"compareTax 2026 (some true) (some true) (some {income}) "
                          f"(some 0) (some {bonus}) = {result}")
        self.prove(claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
