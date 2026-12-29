"""Replay both independent modules after an isolated CLI round trip."""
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
RULES = ROOT / "rules/individual"


class BusinessTests(unittest.TestCase):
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

    def replay(self, module, term, claims):
        rid = "cn.ind." + module.lower()
        src = RULES / f"{module}.lean"
        meta = src.with_suffix(".json")
        expected = json.loads(meta.read_text(encoding="utf-8"))
        status = self.cli("store", meta, src)
        self.assertEqual(status["status"], "STORED")
        self.assertEqual(status["db"], self.env["LEAN_LAW_DB"])
        candidates = self.cli("search", term, "--jurisdiction", "CN")["candidates"]
        hit, = [row for row in candidates if row["id"] == rid]
        case = self.work / "Replay.lean"
        shown = self.cli("show", rid, "1", "--out", case)
        for row in (hit, status, shown["metadata"]):
            self.assertEqual((row["id"], row["version"]), (rid, "1"))
        for row in (status, hit, shown):
            self.assertEqual(row["digest"], status["digest"])
            self.assertEqual(row["legal_review"], "PENDING")
        self.assertEqual(shown["metadata"], expected)
        self.assertEqual(case.read_bytes(), src.read_bytes())
        checked = [expected["symbol"], *expected["tests"]]
        self.assertEqual(shown["receipt"]["checked_symbols"], checked)
        self.assertEqual(shown["receipt"]["log"].splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in checked])

        with case.open("a", encoding="utf-8") as out:
            out.write(f"\nopen CN.Individual.{module}\n")
            for i, claim in enumerate(claims):
                out.write(f"theorem replay{i} : {claim} := by decide\n#print axioms replay{i}\n")
        lean = self.env.get("LEAN_LAW_BIN")
        run = subprocess.run([lean or shutil.which("lean") or "lean", case.name], cwd=self.work,
                             env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stderr, "")
        self.assertEqual(run.stdout.splitlines(),
                         [f"'replay{i}' does not depend on any axioms" for i in range(len(claims))])

    def test_business(self):
        # Independent quick deductions. Probe a fen and a yuan on both sides of every band.
        caps = (3_000_000, 9_000_000, 30_000_000, 50_000_000)
        rates = (5, 10, 20, 30, 35)
        quick = (0, 150_000, 1_050_000, 4_050_000, 6_550_000)
        claims = []
        for cap in (*caps, 200_000_000):
            for offset in (-100, -1, 0, 1, 100):
                base = cap + offset
                idx = bisect_left(caps, base)
                hundredths = base * rates[idx] - quick[idx] * 100
                tax, fraction = divmod(hundredths, 100)
                exact = f"some ({tax}, 0, {tax})" if not fraction else "none"
                claims.append(f"taxHundredths {base} = {hundredths} ∧ "
                              f"annual 2026 .other (some true) (some {base}) (some 0) = {exact}")
        claims.extend([
            "annual 2026 .individual (some true) (some 199999800) (some 0) = "
            "some (63449930, 31724965, 31724965)",
            "annual 2026 .individual (some true) (some 200000100) (some 0) = "
            "some (63450035, 31725000, 31725035)",
            "annual 2026 .individual (some true) (some 300000000) (some 300000) = "
            "some (98450000, 31625000, 66525000)",
            "annual 2026 .individual (some true) (booksBase 25000000 10000000 1000000 .business) "
            "(some 200000) = some (650000, 225000, 225000)",
            "annual 2026 .individual (some true) (booksBase 25000000 10000000 1000000 .repeated) "
            "(some 200000) = none",
        ])
        self.replay("Business", "经营所得", claims)

    def test_classified(self):
        claims = []
        for amount, base in [(79_900, 0), (80_000, 0), (80_100, 100), (399_900, 319_900),
                             (400_000, 320_000), (400_100, 320_080), (800_000, 640_000)]:
            for housing, rate in [("true", 10), ("false", 20)]:
                claims.append(f"assess 2026 (some true) (.rent (some {housing}) (some {amount}) "
                              f"(some 0) (some 0) (some 0)) = some ({base}, {base * rate // 100})")
        claims.extend([
            "assess 2026 (some true) (.investment (some 12345)) = some (12345, 2469)",
            "assess 2026 (some true) (.transfer (some 500000) (some 490000) (some 20000)) = some (0, 0)",
            "assess 2026 (some true) (.rent (some true) (some 600000) (some 20000) "
            "(some 200000) (some 80000)) = some (220000, 22000)",
            "assess 2026 (some false) (.windfall (some 1000000)) = none",
            "assess 2026 none (.investment (some 500000)) = none",
        ])
        self.replay("Classified", "财产租赁", claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
