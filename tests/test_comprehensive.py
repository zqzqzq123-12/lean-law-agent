"""Check an isolated SQLite round trip and replay independent tax-table tests in Lean."""
from bisect import bisect_left
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT / "scripts/lean_law.py"
RULE = ROOT / "rules/pit/Comprehensive.lean"
META = RULE.with_suffix(".json")
RID = "cn.pit.comprehensive"
NS = "CN.PIT.Comprehensive"

# Independent quick deductions in fen, not the module's cumulative bracket totals.
CAPS = (3_600_000, 14_400_000, 30_000_000, 42_000_000, 66_000_000, 96_000_000)
RATES = (3, 10, 20, 25, 30, 35, 45)
QUICK = (0, 252_000, 1_692_000, 3_192_000, 5_292_000, 8_592_000, 18_192_000)


class ComprehensiveTests(unittest.TestCase):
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
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        return json.loads(run.stdout)

    def test_store_retrieve_and_apply(self):
        status = self.cli("store", META, RULE)
        self.assertEqual(status["status"], "STORED")
        self.assertEqual(status["db"], self.env["LEAN_LAW_DB"])
        found = self.cli("search", "稿酬", "--jurisdiction", "CN")["candidates"]
        hit, = [row for row in found if row["id"] == RID]
        case = self.work / "Replay.lean"
        shown = self.cli("show", RID, "1", "--out", case)
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        for row in (status, hit, shown["metadata"]):
            self.assertEqual((row["id"], row["version"]), (RID, "1"))
        for row in (status, hit, shown):
            self.assertEqual(row["digest"], status["digest"])
            self.assertEqual(row["legal_review"], "PENDING")
        self.assertEqual(case.read_bytes(), RULE.read_bytes())
        expected = [NS + ".annual", *shown["metadata"]["tests"]]
        self.assertEqual(shown["receipt"]["checked_symbols"], expected)
        self.assertEqual(shown["receipt"]["log"].splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in expected])

        # Probe either side by a yuan and a fen, the latter requiring exact rejection.
        bases = [0, 1, 100, 100_000_000, 200_000_000]
        bases.extend(cap + offset for cap in CAPS for offset in (-100, -1, 0, 1, 100))
        claims = []
        for base in bases:
            idx = bisect_left(CAPS, base)
            hundredths = base * RATES[idx] - QUICK[idx] * 100
            tax, residual = divmod(hundredths, 100)
            salary = base + 6_000_000
            result = "none" if residual else f"some ({salary}, {base}, {tax})"
            claims.append(f"taxHundredths {base} = {hundredths} ∧ annual {salary} 0 0 0 0 = {result}")
        claims.extend([
            "annual 8000000 5000000 4000000 10000000 0 = some (22240000, 16240000, 1556000)",
            "annual 6000000 0 25 0 14 = some (6000014, 0, 0)",
            "annual 6000000 0 24 0 14 = none",
            "annual 6000000 1 0 4 0 = none",
            "annual 36000000 0 2000000 0 0 = some (37120000, 31120000, 4588000)",
            "annual 35000000 0 2000000 0 0 ≠ some (36120000, 30120000, 4108000 + 224000 + 56000)",
        ])
        names = [f"replay{i}" for i in range(len(claims))]
        with case.open("a", encoding="utf-8") as out:
            out.write(f"\nopen {NS}\n")
            for name, claim in zip(names, claims):
                out.write(f"theorem {name} : {claim} := by decide\n#print axioms {name}\n")
        lean = self.env.get("LEAN_LAW_BIN")
        run = subprocess.run([lean or shutil.which("lean") or "lean", case.name],
                             cwd=self.work, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stderr, "")
        self.assertEqual(run.stdout.splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in names])


if __name__ == "__main__":
    unittest.main(verbosity=2)
