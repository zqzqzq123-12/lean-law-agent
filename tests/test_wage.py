"""Recover wages from an isolated library. Cross-check official monthly cases and annual filing."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT/"scripts/lean_law.py"
PIT = ROOT/"rules/pit"
RID = "cn.pit.wage"


class WageTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work/"test.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(key, None)

    def cli(self, *args):
        proc = subprocess.run([sys.executable, "-B", CLI, *args], env=self.env,
                              cwd=self.work, text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def replay(self, claims, include=()):
        meta, src = PIT/"Wage.json", PIT/"Wage.lean"
        stored = self.cli("store", meta, src)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["db"], self.env["LEAN_LAW_DB"])
        hits = self.cli("search", "累计预扣", "--jurisdiction", "CN")["candidates"]
        hit, = [row for row in hits if row["id"] == RID]
        case = self.work/"Replay.lean"
        shown = self.cli("show", RID, "1", "--out", case)
        metadata = json.loads(meta.read_text(encoding="utf-8"))
        self.assertEqual(shown["metadata"], metadata)
        self.assertEqual(case.read_bytes(), src.read_bytes())
        for entry in (stored, hit, metadata):
            self.assertEqual((entry["id"], entry["version"]), (RID, "1"))
        for entry in (stored, hit, shown):
            self.assertEqual(entry["digest"], stored["digest"])
            self.assertEqual(entry["legal_review"], "PENDING")
        names = [metadata["symbol"], *metadata["tests"]]
        self.assertEqual(shown["receipt"]["checked_symbols"], names)
        self.assertEqual(shown["receipt"]["log"].splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in names])
        with case.open("a", encoding="utf-8") as stream:
            for file in include:
                stream.write("\n" + (PIT/file).read_text(encoding="utf-8") + "\n")
            stream.write("\nopen CN.PIT.Wage\n")
            for i, claim in enumerate(claims):
                stream.write(f"theorem replayWage{i} : {claim} := by decide\n#print axioms replayWage{i}\n")
        lean = self.env.get("LEAN_LAW_BIN")
        run = subprocess.run([lean or shutil.which("lean") or "lean", case.name],
                             cwd=self.work, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stderr, "")
        self.assertEqual(run.stdout.splitlines(), [
            f"'replayWage{i}' does not depend on any axioms" for i in range(len(claims))])

    def test_official_examples(self):
        # Jiangsu's monthly table and the State Taxation Administration's simplified example.
        claims = []
        for month, cumulative in enumerate([165, 330, 495, 660, 825, 990, 1330, 1880,
                                            2430, 2980, 3530, 4080], start=1):
            due = 165 if month <= 6 else 340 if month == 7 else 550
            claims.append(f"assess 2019 {month} 1 (some true) .ordinary "
                          f"(some ⟨{1600000*month},0,{250000*month},{300000*month},0,0,"
                          f"{(cumulative-due)*100}⟩) = some ({550000*month},{cumulative*100},{due*100})")
        for month in range(1, 13):
            due = 0 if month <= 10 else 18_000
            paid = 18_000 if month == 12 else 0
            claims.append(f"assess 2021 {month} 1 (some true) (.simple (some 12) (some 5000000) (some true)) "
                          f"(some ⟨{800000*month},0,{200000*month},0,0,0,{paid}⟩) = "
                          f"some ({max(0, month-10)*600000},{paid+due},{due})")
        claims.extend([
            "allowance 2020 9 9 (.first (some false) (some false) (some true)) = some 4500000",
            "allowance 2020 9 9 .ordinary = some 500000",
            "allowance 2026 9 9 (.first (some false) (some false) none) = none",
            "allowance 2020 1 1 (.simple (some 12) (some 5000000) (some true)) = none",
            "assess 2026 3 1 (some true) .ordinary (some ⟨500000,500001,0,0,0,0,0⟩) = none",
        ])
        self.replay(claims)

    def test_edges(self):
        # Accumulate marginal portions independently from the Lean quick-deduction table.
        caps = (3_600_000, 14_400_000, 30_000_000, 42_000_000, 66_000_000, 96_000_000)
        claims = []
        for cap in caps:
            for offset in (-100, -1, 0, 1, 100):
                base = cap + offset
                total = 0
                for lo, hi, rate in zip((0, *caps), (*caps, base), (3, 10, 20, 25, 30, 35, 45)):
                    total += max(0, min(base, hi)-lo)*rate
                result = "none" if total % 100 else f"some ({base},{total//100},{total//100})"
                claims.append(f"tax100 {base} = {total} ∧ assess 2026 1 1 (some true) .ordinary "
                              f"(some ⟨{base+500000},0,0,0,0,0,0⟩) = {result}")
        self.replay(claims)

    def test_two_employers_and_settlement(self):
        # Two jobs, each paying 6000 yuan/month. Twelve months per payer, no extra deductions.
        # Each withholds 360 yuan. Annual tax is 5880 yuan, leaving 5160 yuan to pay.
        self.replay([
            "assess 2025 12 1 (some true) .ordinary (some ⟨7200000,0,0,0,0,0,33000⟩) "
            "= some (1200000,36000,3000)",
            "CN.PIT.Employers.gap (some [12,12]) = some 6000000",
            "CN.PIT.Employers.annualBase [7200000,7200000] 0 0 = 8400000",
            "CN.PIT.Comprehensive.annual 14400000 0 0 0 0 = some (14400000,8400000,588000)",
            "CN.PIT.settlement 2025 (some true) (some 588000) (some 0) (some (2*(33000+3000))) "
            "(some 14400000) (some true) (some true) (some false) none = some (516000, .mustFile)",
        ], include=("Employers.lean", "Comprehensive.lean", "Settlement.lean"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
