"""Check Family against calendar enumeration and a housing decision table."""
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
RULE = ROOT / "rules/pit/Family.lean"
META = RULE.with_suffix(".json")
ID = "cn.pit.family"


class FamilyTests(unittest.TestCase):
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
        code = source.read_text(encoding="utf-8") + "\nopen CN.PIT.Family\n"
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
        export = self.work / "Family.lean"
        shown = self.cli("show", ID, "1", "--out", export)
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        names = re.findall(r"^theorem (\w+)", export.read_text(encoding="utf-8"), re.MULTILINE)
        symbols = ["CN.PIT.Family." + n for n in ["annual", *names]]
        self.assertEqual(shown["receipt"]["checked_symbols"], symbols)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(shown["legal_review"], "PENDING")
        for query in ("婴幼儿照护", "子女教育", "赡养老人", "住房租金", "房贷"):
            hits = self.cli("search", query, "--jurisdiction", "CN")["candidates"]
            hit, = [h for h in hits if h["id"] == ID and h["version"] == "1"]
            self.assertEqual(hit["digest"], stored["digest"])
        # Seven half-rate care months + five full education months + three elder
        # months + eight mortgage months = 7,000 + 10,000 + 9,000 + 8,000 yuan.
        self.prove(["annual 2025 (some [⟨2022, 8, 5, .half, .full⟩]) (some (.only 1965 10)) "
                    "(some (.claim none (some ⟨8, 0, false⟩) .skip)) = some 3400000"], export)

    def test_birth_and_age_windows(self):
        claims = []
        for month in range(1, 13):
            for born in range(2021, 2026):
                ages = [(2025 - born) * 12 + m - month for m in range(1, 13)]
                care = sum(0 <= age < 36 for age in ages)
                education = sum(age >= 36 for age in ages)
                expected = care * 200000 + education * 100000
                claims.append(f"childFen 2025 ⟨{born}, {month}, {education}, .full, .half⟩ "
                              f"= some {expected}")
                claims.append(f"childFen 2025 ⟨{born}, {month}, {education + 1}, .full, .half⟩ "
                              "= none")
            elder = sum(m >= month for m in range(1, 13)) * 300000
            claims.append(f"elderFen 2025 (.only 1965 {month}) = some {elder}")
        self.prove(claims)

    def test_housing_combinations(self):
        claims = []
        rent = "(some ⟨12, .other 1000000⟩)"
        loan = "(some ⟨12, 228, true⟩)"
        # Columns are rent only, qualifying premarital loan only, and both.
        rows = {
            "skip": ("some 960000", "some 1200000", "none"),
            "rentSameCity": ("none", "none", "none"),
            "rentOtherCity": ("some 960000", "none", "none"),
            "loanFull": ("none", "none", "none"),
            "loanHalf": ("none", "some 600000", "none"),
        }
        for spouse, expected in rows.items():
            for (r, l), result in zip([(rent, "none"), ("none", loan), (rent, loan)], expected):
                claims.append(f"housingFen (.claim {r} {l} .{spouse}) = {result}")
        self.prove(claims)

    def test_invalid_and_missing(self):
        self.prove([
            "annual 2025 (some []) (some .skip) none = none",
            "annual 2025 (some [⟨2015, 3, 12, .skip, .full⟩, ⟨2025, 13, 0, .half, .skip⟩]) "
            "(some .skip) (some .skip) = none",
            "annual 2025 (some []) (some (.shared 1960 2 100000 [100000, 100000])) "
            "(some .skip) = some 1200000",
            "elderFen 2025 (.shared 1960 2 100000 [100000]) = none",
            "elderFen 2025 (.only 1960 13) = none",
            "rentFen ⟨13, .major⟩ = none",
            "loanFen ⟨13, 0, false⟩ false = none",
            "loanFen ⟨12, 229, false⟩ false = none",
        ])


if __name__ == "__main__":
    unittest.main(verbosity=2)
