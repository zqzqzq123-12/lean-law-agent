"""Store and independently replay the annual medical deduction in a private database."""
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
SRC = ROOT/"rules/pit/Medical.lean"
META = SRC.with_suffix(".json")
RID = "cn.pit.medical"


class MedicalTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work/"isolated.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(key, None)

    def cli(self, *args):
        proc = subprocess.run([sys.executable, "-B", CLI, *args], env=self.env,
                              cwd=self.work, text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def replay(self, claims):
        stored = self.cli("store", META, SRC)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["db"], self.env["LEAN_LAW_DB"])
        hits = self.cli("search", "大病医疗", "--jurisdiction", "CN")["candidates"]
        hit, = [row for row in hits if row["id"] == RID]
        case = self.work/"Replay.lean"
        shown = self.cli("show", RID, "1", "--out", case)
        metadata = json.loads(META.read_text(encoding="utf-8"))
        self.assertEqual(shown["metadata"], metadata)
        self.assertEqual(case.read_bytes(), SRC.read_bytes())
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
            stream.write("\nopen CN.PIT.Medical\n")
            for i, claim in enumerate(claims):
                stream.write(f"theorem checkMedical{i} : {claim} := by decide\n#print axioms checkMedical{i}\n")
        lean = self.env.get("LEAN_LAW_BIN")
        run = subprocess.run([lean or shutil.which("lean") or "lean", case.name],
                             cwd=self.work, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stderr, "")
        self.assertEqual(run.stdout.splitlines(), [
            f"'checkMedical{i}' does not depend on any axioms" for i in range(len(claims))])

    def test_limits_and_allocation(self):
        claims = []
        for n in [0, 1_499_999, 1_500_000, 1_500_001, 9_499_999, 9_500_000, 9_500_001, 100_000_000]:
            expected = min(8_000_000, max(0, n - 1_500_000))
            claims.append("annual 2025 .resident (some [⟨.myself, .here, .confirmed, "
                          f"some [.paid 2025 {n}]⟩]) = some {expected}")
        claims.extend([
            "annual 2025 .foreignDeduction (some [⟨.myself, .here, .confirmed, some [.paid 2025 6000000]⟩,"
            "⟨.spouse, .here, .confirmed, some [.paid 2025 10000000]⟩]) = some 12500000",
            "annual 2025 .resident (some [⟨.minor 3, .here, .confirmed, "
            "some [.bill 2025 3000000 500000 1500000, .paid 2025 1200000]⟩]) = some 700000",
            "annual 2025 .resident (some [⟨.minor 0, .here, .confirmed, some [.paid 2025 8500000]⟩,"
            "⟨.minor 1, .here, .confirmed, some [.paid 2025 4500000]⟩]) = some 10000000",
        ])
        self.replay(claims)

    def test_missing_or_conflicting_evidence(self):
        claims = [f"annual 2025 .{status} (some []) = none" for status in
                  ("nonresident", "foreignAllowance", "unknown")]
        for row in (
            ".spouse, .here, .confirmed, some [.paid 2024 5000000]",
            ".myself, .here, .confirmed, some [.bill 2025 1000000 100000 950000]",
            ".minor 1, .split, .confirmed, some [.paid 2025 2500000]",
            ".myself, .here, .confirmed, none",
            ".myself, .unknown, .confirmed, some [.paid 2025 5000000]",
            ".unknown, .here, .confirmed, some [.paid 2025 5000000]",
            ".spouse, .here, .pending, some [.paid 2025 5000000]",
        ):
            claims.append(f"annual 2025 .resident (some [⟨{row}⟩]) = none")
        claims.append("annual 2025 .resident (some [⟨.myself, .here, .confirmed, some [.paid 2025 5000000]⟩,"
                      "⟨.myself, .here, .confirmed, some [.paid 2025 9000000]⟩]) = none")
        self.replay(claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
