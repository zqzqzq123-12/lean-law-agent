"""Isolated cross-border registry replay and independent wage/tax checks."""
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
RULE = ROOT / "rules/individual/CrossBorder.lean"
META = RULE.with_suffix(".json")
ID = "cn.ind.crossborder"


def marginal_tax100(monthly_fen):
    """Sum marginal slices in hundredths of a fen, without quick deductions."""
    base = max(0, monthly_fen - 500000)
    total = lower = 0
    for upper, percent in zip((300000, 1200000, 2500000, 3500000, 5500000, 8000000),
                              (3, 10, 20, 25, 30, 35)):
        total += max(0, min(base, upper) - lower) * percent
        lower = upper
    return total + max(0, base - lower) * 45


class CrossBorderTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(key, None)

    def cli(self, *args):
        run = subprocess.run([sys.executable, CLI, *args], cwd=self.work, env=self.env,
                             text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, (args, run.stdout, run.stderr))
        return json.loads(run.stdout)

    def prove(self, claims, source=RULE):
        lean = self.env.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to an installed Lean 4 executable")
        code = source.read_text(encoding="utf-8") + "\nopen CN.Individual.CrossBorder\n"
        for i, claim in enumerate(claims):
            code += f"theorem replay{i} : {claim} := by decide\n#print axioms replay{i}\n"
        run = subprocess.run([lean, "--stdin"], input=code, text=True, capture_output=True,
                             cwd=self.work, env=self.env, timeout=90)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        self.assertNotIn("warning:", run.stdout + run.stderr)
        self.assertEqual(run.stdout.count("does not depend on any axioms"), len(claims))

    def test_registry_and_reuse(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        export = self.work / "CrossBorder.lean"
        shown = self.cli("show", ID, "1", "--out", export)
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        names = re.findall(r"^theorem (\w+)", export.read_text(encoding="utf-8"), re.MULTILINE)
        symbols = ["CN.Individual.CrossBorder." + n for n in ["assess", *names]]
        self.assertEqual(shown["receipt"]["checked_symbols"], symbols)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(shown["legal_review"], "PENDING")
        for query in ("外国人", "非居民工资", "六年规则", "境内工作天数", "津补贴"):
            hits = self.cli("search", query, "--jurisdiction", "CN")["candidates"]
            hit, = [h for h in hits if h["id"] == ID and h["version"] == "1"]
            self.assertEqual(hit["digest"], stored["digest"])
        # 20 days in a 30-day period at ¥30,000. ¥20,000 included, ¥15,000 taxable.
        self.prove(["assess 2025 (some false) (some 182) none none (some true) "
                    "(some [⟨3000000, 0, 30, 40⟩]) = some (.nonresident, 2000000, some 159000)"],
                   export)

    def test_monthly_brackets(self):
        claims = []
        for yuan in (5000, 8000, 17000, 30000, 40000, 60000, 85000, 115000):
            for delta in (-100, -1, 0, 1, 100):
                fen = 100 * yuan + delta
                tax = marginal_tax100(fen)
                expected = "none" if tax % 100 else f"some {tax // 100}"
                claims.append(f"nonresidentTax {fen} = {expected}")
                claims.append(f"tax100 {max(0, fen - 500000)} = {tax}")
        self.prove(claims)

    def test_work_location_and_cost_bearer(self):
        claims = []
        # Each half day earns ¥500. Split into four cells by source and cost bearer.
        for domestic_rate in (0, 20000, 50000):
            for local in (0, 1, 21, 30, 59, 60):
                wage = f"⟨3000000, {domestic_rate * 60}, 30, {local}⟩"
                local_cn = domestic_rate * local
                local_foreign = (50000 - domestic_rate) * local
                away_cn = domestic_rate * (60 - local)
                amounts = {
                    "shortStay": local_cn,
                    "nonresident": local_cn + local_foreign,
                    "residentRelief": local_cn + local_foreign + away_cn,
                    "worldwide": 3000000,
                }
                claims.append(f"domesticSource {wage} = some {local * 50000}")
                for band, expected in amounts.items():
                    claims.append(f"allocated .{band} {wage} = some {expected}")
        self.prove(claims)

    def test_history_and_missing_facts(self):
        claims = [
            "scope 2024 (some false) (some 183) none (some true) = some .residentRelief",
            "scope 2025 none (some 183) none (some true) = none",
            "resident 2025 none (some 183) = some true",
            "resident 2018 (some true) none = none",
            "assess 2025 (some false) (some 91) none none (some true) none = none",
            "assess 2025 (some false) (some 91) none none (some true) (some []) "
            "= some (.nonresident, 0, some 0)",
            "assess 2025 (some false) (some 91) none none none (some []) = none",
            "domesticSource ⟨10000, 0, 0, 0⟩ = none",
            "domesticSource ⟨10000, 0, 30, 61⟩ = none",
        ]
        for year in range(2019, 2025):
            for days, longest, result in [(183, 30, "some true"), (182, 30, "some false"),
                                           (183, 31, "some false"), (365, 31, "none")]:
                rows = [f"⟨{y}, {days}, {longest}⟩" if year == y else f"⟨{y}, 200, 20⟩"
                        for y in range(2024, 2018, -1)]
                claims.append(f"priorSix 2025 (some [{', '.join(rows)}]) = {result}")
        self.prove(claims)

    def test_foreign_election(self):
        claims = []
        for a in ("true", "false"):
            for e in ("true", "false"):
                for s in ("true", "false"):
                    allowed = "false" if s == "true" or a == e == "true" else "true"
                    claims.append("allowanceCompatible 2024 (some true) (some false) (some 183) "
                                  f"(some {a}) (some {e}) (some {s}) = some {allowed}")
        for foreign in ("none", "(some false)"):
            claims.append(f"allowanceCompatible 2025 {foreign} (some true) none "
                          "(some true) (some false) (some false) = none")
        self.prove(claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
