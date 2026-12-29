"""Property rules. Exercise the public CLI in an isolated copy and replay independent witnesses."""
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT / "scripts/lean_law.py"
META = ROOT / "rules/individual/Property.json"
SOURCE = META.with_suffix(".lean")
RULE_ID = "cn.ind.property"


def progressive_hundredths(gain, deduction):
    """Tax in hundredths of one fen, summing marginal brackets rather than subtracting shortcuts."""
    remaining = gain
    result = Fraction(0)
    for width, rate in [(Fraction(deduction, 2), 30), (Fraction(deduction, 2), 40),
                        (deduction, 50), (gain, 60)]:
        taxable = min(remaining, width)
        result += taxable * rate
        remaining -= taxable
    assert result.denominator == 1
    return result.numerator


class PropertyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.env = dict(os.environ, LEAN_LAW_DB=str(cls.work / "temporary.sqlite3"),
                       PYTHONDONTWRITEBYTECODE="1")
        cls.receipt = cls.cli("store", META, SOURCE)
        cls.export = cls.work / "Exported.lean"
        cls.loaded = cls.cli("show", RULE_ID, "1", "--out", cls.export)
        cls.lean = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")

    @classmethod
    def cli(cls, *args):
        run = subprocess.run([sys.executable, CLI, *args], cwd=cls.work, env=cls.env,
                             capture_output=True, text=True, timeout=90)
        if run.returncode:
            raise AssertionError((run.stdout, run.stderr))
        return json.loads(run.stdout)

    def test_round_trip_and_all_tax_names(self):
        self.assertEqual(self.receipt["status"], "STORED")
        self.assertEqual(self.receipt["legal_review"], "PENDING")
        self.assertEqual(self.loaded["metadata"], json.loads(META.read_text()))
        self.assertEqual(self.loaded["digest"], self.receipt["digest"])
        self.assertEqual(self.export.read_bytes(), SOURCE.read_bytes())
        for term in ("房产税", "城镇土地使用税", "土地增值税", "印花税", "外籍个人"):
            hits = self.cli("search", term, "--jurisdiction", "CN")["candidates"]
            self.assertIn(self.receipt["digest"], [r["digest"] for r in hits if r["id"] == RULE_ID])

    def check(self, statements):
        self.assertEqual(self.export.read_bytes(), SOURCE.read_bytes())
        code = [self.export.read_text(), "open CN.Ind.Property"]
        for i, prop in enumerate(statements):
            code += [f"theorem witness{i} : {prop} := by decide", f"#print axioms witness{i}"]
        run = subprocess.run([self.lean, "--stdin"], input="\n".join(code) + "\n", cwd=self.work,
                             env=self.env, capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertNotRegex(run.stdout + run.stderr, re.compile("warning:|error:", re.I))
        self.assertEqual(run.stdout.count("does not depend on any axioms"), len(statements))

    def test_incremental_brackets_including_odd_deductions(self):
        examples = []
        for d in (1, 101, 10000, 991243):
            for gain in sorted({0, 4*d} | {t+k for t in (d//2, d, 2*d) for k in (-1, 0, 1) if t+k >= 0}):
                expected = progressive_hundredths(gain, d)
                examples.append(f"gainHundredths {gain} {d} = {expected}")
        self.check(examples)

    def test_public_assess_boundaries(self):
        prefix = "standardCase := some true, "
        sale = prefix + "action := .sell, housing := some false, proceedsFen := some 35000, deductionsFen := some 10000"
        lease = prefix + "action := .letOut, housing := some true, inZone := some true"
        self.check([
            "assess 2026 .landGain {" + sale + "} = .amount 11500",
            "assess 2026 .stamp {" + sale + "} = .unknown",
            "assess 2026 .urbanLand {" + lease + "} = .exempt",
            "assess 2026 .house {" + lease + "} = .localReview",
            "assess 2026 .house {" + lease + ", pilot := some false, half := some true, rentFen := some 25000} = .amount 500",
            "assess 2026 .stamp {" + prefix + "action := .rentIn, housing := some false, documentFen := some 9000, half := some true} = .fraction 9000 2000",
            "assess 2026 .stamp {action := .buy, housing := some true} = .unknown",
            "assess 2026 .stamp {" + prefix + "action := .buy, housing := some true} = .temporaryExempt",
            "assess 2028 .landGain {" + sale + "} = .outside",
        ])


if __name__ == "__main__":
    unittest.main(verbosity=2)
