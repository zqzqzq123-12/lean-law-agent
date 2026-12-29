"""Isolated Lean registry checks and an independent marginal-slice withholding oracle."""
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
RULE = ROOT / "rules/pit/Withholding.lean"
META = RULE.with_suffix(".json")


def expected(kind, gross):
    """Use exact fractions of fen and add tax on each slice, without quick deductions."""
    base = max(0, gross - max(80000, Fraction(gross, 5)))
    tax = Fraction(base, 5)
    if kind == "writing":
        tax *= Fraction(7, 10)
    if kind == "labor":
        tax += Fraction(max(0, base - 2000000), 10) + Fraction(max(0, base - 5000000), 10)
    return "none" if tax.denominator != 1 else f"some {tax.numerator}"


class WithholdingTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        result = subprocess.run([sys.executable, ROOT / "scripts/lean_law.py", *args],
                                cwd=self.work, env=self.env, capture_output=True,
                                timeout=90, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def prove(self, assertions, src=RULE):
        binary = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(binary, "Set LEAN_LAW_BIN to the Lean 4 executable")
        code = src.read_text(encoding="utf-8") + "\nopen CN.PIT.Withholding\n"
        code += "".join(f"example : assess {args} = {expected_tax} := by decide\n"
                        for args, expected_tax in assertions)
        run = subprocess.run([binary, "--stdin"], input=code, cwd=self.work, env=self.env,
                             timeout=90, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertNotIn("warning:", run.stdout + run.stderr)

    def test_registry_and_jiangsu_examples(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        hits = self.cli("search", "劳务报酬预扣", "--jurisdiction", "CN")["candidates"]
        hit, = [h for h in hits if h["id"] == "cn.pit.withholding" and h["version"] == "1"]
        exported = self.work / "Export.lean"
        shown = self.cli("show", "cn.pit.withholding", "1", "--out", exported)
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        self.assertEqual(exported.read_bytes(), RULE.read_bytes())
        for item in (shown, hit):
            self.assertEqual(item["digest"], stored["digest"])
            self.assertEqual(item["legal_review"], "PENDING")
        self.assertNotIn("warning:", shown["receipt"]["log"])
        # Jiangsu tax bureau, 2019-02-14. Use the itemized royalty calculation,
        # as the June summary sentence mislabels the royalty as manuscript income.
        examples = [(201903, "labor", 3000, 440), (201903, "writing", 2000, 168),
                    (201906, "labor", 30000, 5200), (201906, "royalty", 2000, 240)]
        self.prove([(f"{date} (some true) (some true) (some .{kind}) (some (.once {gross*100}))",
                     f"some {tax*100}") for date, kind, gross, tax in examples], exported)

    def test_brackets_and_precision(self):
        cases = []
        for kind in ("labor", "writing", "royalty"):
            for yuan in (800, 4000, 25000, 62500, 90000):
                for delta in (-100, -1, 0, 1, 25, 100):
                    fen = yuan*100 + delta
                    cases.append((f"202605 (some true) (some true) (some .{kind}) (some (.once {fen}))",
                                  expected(kind, fen)))
        self.prove(cases)

    def test_month_and_scope(self):
        args = ["202604", "(some true)", "(some true)", "(some .labor)", "(some (.month [30000, 70000]))"]
        cases = [(" ".join(args), "some 4000")]
        for i, value in ([(j, "none") for j in range(1, 5)] +
                         [(0, "201812"), (0, "202600"), (0, "202613"), (1, "(some false)"),
                          (2, "(some false)"), (4, "(some (.month [100000, 0]))"),
                          (4, "(some (.once 0))"), (4, "(some (.month []))")] +
                         [(3, f"(some .{k})") for k in
                          ("platformLabor", "commission", "studentCumulative", "special")]):
            altered = args.copy()
            altered[i] = value
            cases.append((" ".join(altered), "none"))
        self.prove(cases)


if __name__ == "__main__":
    unittest.main(verbosity=2)
