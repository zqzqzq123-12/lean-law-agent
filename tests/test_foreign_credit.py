"""Independently recompute per-country limits and replay the isolated registry."""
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
RULE = ROOT / "rules/individual/ForeignCredit.lean"
META = RULE.with_suffix(".json")
ID = "cn.ind.foreign_credit"


class ForeignCreditTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.dir / "db.sqlite3"), PYTHONDONTWRITEBYTECODE="1")
        for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(k, None)

    def cli(self, *args):
        r = subprocess.run([sys.executable, "-B", ROOT / "scripts/lean_law.py", *args],
                           cwd=self.dir, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(r.returncode, 0, (r.stdout, r.stderr))
        return json.loads(r.stdout)

    def prove(self, facts, rule=RULE):
        lean = self.env.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN")
        code = rule.read_text() + "\nopen CN.Individual.ForeignCredit\n"
        for n, statement in enumerate(facts):
            code += f"theorem testFC{n} : {statement} := by decide\n#print axioms testFC{n}\n"
        r = subprocess.run([lean, "--stdin"], cwd=self.dir, env=self.env, input=code,
                           capture_output=True, text=True, timeout=90)
        self.assertEqual(r.returncode, 0, (r.stdout, r.stderr))
        self.assertNotIn("warning:", r.stdout + r.stderr)
        self.assertEqual(r.stdout.count("does not depend on any axioms"), len(facts))

    def test_store_replay(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        exported = self.dir / RULE.name
        row = self.cli("show", ID, "1", "--out", exported)
        self.assertEqual(exported.read_bytes(), RULE.read_bytes())
        self.assertEqual(row["metadata"], json.loads(META.read_text()))
        self.assertEqual(row["digest"], stored["digest"])
        self.assertEqual(row["legal_review"], "PENDING")
        tests = re.findall(r"^theorem (\w+)", RULE.read_text(), re.M)
        self.assertEqual(row["receipt"]["checked_symbols"],
                         ["CN.Individual.ForeignCredit." + t for t in ["assess", *tests]])
        for term in ("境外所得", "五年结转", "分国不分项"):
            hits = self.cli("search", term, "--jurisdiction", "CN")["candidates"]
            self.assertIn((ID, "1", stored["digest"]), [(h["id"], h["version"], h["digest"]) for h in hits])
        self.prove(["assess 2024 (some true) (some ⟨50000000,6058000,0,0⟩) "
                    "(some ⟨5,20000000,0,0,6000000⟩) (some []) = "
                    "some ⟨2423200,2423200,0,2423200,0,[⟨5,2024,3576800⟩]⟩"], exported)

    def test_caps_and_ledger(self):
        facts = []
        # Independently split 25% of comprehensive tax, 40% of business tax and all local classified tax.
        cap = 60000 // 4 + 40000 * 2 // 5 + 2000
        for paid in [0, 3000, cap - 1, cap, cap + 1, 95000]:
            for balance in (1, 50000):
                now = min(cap, paid)
                past = min(cap - now, balance)
                expired = balance - past
                remaining = max(0, paid - cap)
                carry = f"[⟨2,2026,{remaining}⟩]" if remaining else "[]"
                facts.append("assess 2026 (some true) (some ⟨1000000,60000,800000,40000⟩) "
                             f"(some ⟨2,250000,320000,2000,{paid}⟩) (some [⟨2,2021,{balance}⟩]) = "
                             f"some ⟨{cap},{now},{past},{now+past},{expired},{carry}⟩")
        facts += ["settle 2026 2 200 10 [⟨2,2022,50⟩,⟨2,2023,200⟩] = "
                  "⟨200,10,190,200,0,[⟨2,2023,60⟩]⟩"]
        self.prove(facts)

    def test_reject_invalid_inputs(self):
        statement = "assess 2025 (some true) (some ⟨0,0,0,0⟩) (some ⟨1,0,0,300,10⟩) "
        facts = [statement + "(some [" + c + "]) = none" for c in
                 ("⟨2,2020,99⟩", "⟨1,2019,99⟩", "⟨1,2025,99⟩", "⟨1,2026,99⟩",
                  "⟨1,2022,0⟩", "⟨1,2022,1⟩,⟨1,2022,2⟩")]
        facts += [statement.replace("2025", "2018") + "(some []) = none",
                  statement.replace("(some true)", "none") + "(some []) = none",
                  statement + "none = none", "share 12 11 10 = none", "share 3 0 0 = none",
                  "share 3 1 2 = none", "share 0 0 0 = some 0"]
        self.prove(facts)


if __name__ == "__main__":
    unittest.main()
