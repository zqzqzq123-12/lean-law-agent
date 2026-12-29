"""Rebuild the foreign-sale example and audit both outcomes independently."""
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()


class ForeignSale(unittest.TestCase):
    def test_amounts_and_proof_links(self):
        with TemporaryDirectory() as tmp:
            case = Path(tmp) / "case"
            run = subprocess.run(
                [sys.executable, "-B", ROOT / "scripts/tax_case.py", "build",
                 ROOT / "examples/foreign-sale", "--out", case, "--no-pdf"],
                cwd=tmp, text=True, capture_output=True, timeout=120,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertFalse((case / "report.pdf").exists())
            draft = json.loads((case / "draft.json").read_text(encoding="utf-8"))
            result = json.loads((case / "result.json").read_text(encoding="utf-8"))
            trace = json.loads((case / "trace.json").read_text(encoding="utf-8"))
            log = (case / "lean.log").read_text(encoding="utf-8").splitlines()

        # Half ownership. Compute in yuan independently of the Lean definitions.
        price, cost, fees = (Fraction(v, 2) for v in (3_400_000, 2_200_000, 200_000))
        gain = price - cost - fees
        tax = gain * Fraction(20, 100)
        credit = min(tax, 70_000)
        expected = {
            "amountPrice": price, "amountCost": cost, "amountFees": fees,
            "amountGain": gain, "amountBefore": tax, "amountLimit": tax,
            "amountCredit": credit, "amountDue": tax - credit,
            "amountExemptBefore": 0, "amountExemptCredit": 0, "amountExemptDue": 0,
        }
        self.assertEqual(draft["money"], {k: str(v) for k, v in expected.items()})
        self.assertEqual(result["status"], "VERIFIED")
        self.assertEqual(len(result["theorems"]), 24)
        for name in result["theorems"]:
            self.assertIn(f"'{name}' does not depend on any axioms", log)
        links = result["definition_links"]
        self.assertEqual(trace["amounts"].keys(), expected.keys())
        for name, item in trace["amounts"].items():
            with self.subTest(amount=name):
                self.assertEqual(item["yuan"], str(expected[name]))
                self.assertEqual(item["claim"], "caseMoney_" + name)
                self.assertTrue(item["mentions"])
                self.assertTrue(links[item["claim"]])
        self.assertEqual(len(links["caseMoney_amountDue"]), 4)
        self.assertEqual(set(links["caseMoney_amountDue"]), set(result["rules"]))
        self.assertEqual(set(links["caseMoney_amountExemptDue"]),
                         set(result["rules"]) - {"cn.ind.foreign_credit"})


if __name__ == "__main__":
    unittest.main()
