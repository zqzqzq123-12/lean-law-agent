"""Replay verified direct foreign-property sales and independently check exact money in fen."""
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
RULE = ROOT / "rules/individual/ForeignHome.lean"
META = RULE.with_suffix(".json")
ID = "cn.ind.foreign_home"


class ForeignHomeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.dir / "fresh.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")
        for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(k, None)

    def run_cmd(self, argv, code=None):
        result = subprocess.run(argv, cwd=self.dir, env=self.env, input=code,
                                text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
        self.assertNotIn("warning:", result.stdout + result.stderr)
        return result.stdout

    def registry(self, *args):
        return json.loads(self.run_cmd([sys.executable, "-B", ROOT / "scripts/lean_law.py", *args]))

    def check(self, facts, extra="", source=RULE):
        lean = self.env.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN")
        code = source.read_text() + "\nopen CN.Individual.ForeignHome\n" + extra + "\n"
        for i, stmt in enumerate(facts):
            code += f"theorem verifyFH{i} : {stmt} := by decide\n#print axioms verifyFH{i}\n"
        result = self.run_cmd([lean, "--stdin"], code)
        self.assertEqual(result.count("does not depend on any axioms"), len(facts))

    def test_registry_roundtrip(self):
        info = self.registry("store", META, RULE)
        self.assertEqual(info["status"], "STORED")
        exported = self.dir / RULE.name
        row = self.registry("show", ID, "1", "--out", exported)
        self.assertEqual(exported.read_bytes(), RULE.read_bytes())
        self.assertEqual(row["metadata"], json.loads(META.read_text()))
        self.assertEqual(row["digest"], info["digest"])
        self.assertEqual(row["legal_review"], "PENDING")
        symbols = ["assess"] + re.findall(r"^theorem (\w+)", RULE.read_text(), re.M)
        self.assertEqual(row["receipt"]["checked_symbols"],
                         ["CN.Individual.ForeignHome." + name for name in symbols])
        for term in ("境外不动产", "境外卖房", "出售境外住房"):
            hits = self.registry("search", term, "--jurisdiction", "CN")["candidates"]
            self.assertIn((ID, "1", info["digest"]), [(h["id"], h["version"], h["digest"]) for h in hits])
        self.check(["taxBeforeCredit (due 100000 50000 10000) = some 8000"], source=exported)

    def test_separate_allocations_and_fractional_tax(self):
        facts = []
        # All three components may have different evidenced allocations.
        for price in [300000000, 300000001, 160000000, 164000000, 164000002, 164000010]:
            for cost in [200000000, 200000001]:
                for fees in [0, 2000000, 2000001]:
                    sale = f"assess ⟨2026, some true, some true, some true, some true, some true," \
                           f".shared {price} 1 2, .shared {cost} 2 5, .personal {fees}⟩"
                    p, c = Fraction(price, 2), Fraction(cost * 2, 5)
                    if p.denominator != 1 or c.denominator != 1:
                        target = ".pending"
                    else:
                        gain = max(0, int(p - c) - fees)
                        tax = Fraction(gain * 20, 100)
                        target = (f".amount {gain} {tax.numerator}" if tax.denominator == 1
                                  else f".fractional {gain}")
                    facts.append(sale + " = " + target)
        self.check(facts)

    def test_scope_and_unknown_evidence(self):
        main = "assess ⟨2025, some true, some true, some true, some true, some true,"
        facts = [main + f"{x}, .personal 90, .personal 0⟩ = .pending" for x in
                 [".shared 100 0 2", ".shared 100 1 0", ".shared 100 3 2", ".unknown", ".personal 0"]]
        facts += [main + ".personal 500, .unknown, .personal 0⟩ = .pending",
                  main + ".personal 500, .personal 100, .unknown⟩ = .pending",
                  main + ".personal 500, .personal 100, .personal 0⟩ = .amount 400 80",
                  main + ".personal 500, .personal 100, .shared 60 1 3⟩ = .amount 380 76",
                  "foreignSource 2025 (some true) (some false) = some false",
                  "foreignSource 2025 (some true) none = none",
                  "foreignSource 2025 none (some true) = none",
                  "taxBeforeCredit .exempt = none",
                  "taxBeforeCredit (.amount 0 0) = some 0"]
        self.check(facts)

    def test_link_residence_scope_and_country_credit(self):
        # One natural person, one country, no other income or carry. Only the payer changes.
        extra = "\n".join(p.read_text() for p in
                          [ROOT / "rules/examples/Residence.lean",
                           RULE.with_name("OverseasScope.lean"), RULE.with_name("ForeignCredit.lean")])
        extra += """
def residentFH := CN.PIT.residentStatus 2026 (some false) (some 225) true
def scopeFH (payer : Option Bool) := CN.Individual.OverseasScope.assess {
  year := 2026, foreignSource := foreignSource 2026 (some true) (some true),
  domicile := some false, resident := residentFH, foreignPayer := payer,
  filed := some true, history := [⟨2024, none, some 31⟩] }
def saleFH (payer : Option Bool) :=
  assess ⟨2026,some true,some true,residentFH,scopeFH payer,some true,
    .shared 300000000 1 2,.shared 200000000 2 5,.personal 2000000⟩
def creditFH (payer : Option Bool) (paid : Nat) : Option CN.Individual.ForeignCredit.Result := do
  let tax ← taxBeforeCredit (saleFH payer)
  CN.Individual.ForeignCredit.assess 2026 residentFH (some ⟨0,0,0,0⟩)
    (some ⟨7,0,0,tax,paid⟩) (some [])
"""
        self.check(["saleFH (some false) = .amount 68000000 13600000",
                    "saleFH (some true) = .exempt",
                    "saleFH none = .pending",
                    "creditFH (some true) 12000000 = none",
                    "creditFH none 12000000 = none",
                    "creditFH (some false) 12000000 = some ⟨13600000,12000000,0,12000000,0,[]⟩",
                    "creditFH (some false) 14000000 = some ⟨13600000,13600000,0,13600000,0,[⟨7,2026,400000⟩]⟩"],
                   extra=extra)


if __name__ == "__main__":
    unittest.main()
