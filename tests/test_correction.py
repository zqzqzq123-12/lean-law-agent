"""Run standalone correction and arrears checks against an isolated rule registry."""
from datetime import date, timedelta
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
SRC = ROOT / "rules/pit/Correction.lean"
META = SRC.with_suffix(".json")
ID = "cn.pit.correction"


class CorrectionTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.tmp = Path(scratch.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.tmp / "rules.sqlite3"), PYTHONDONTWRITEBYTECODE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            self.env.pop(key, None)

    def cli(self, *args, script="lean_law.py"):
        proc = subprocess.run([sys.executable, "-B", ROOT / "scripts" / script, *args],
                              cwd=self.tmp, env=self.env, text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def prove(self, claims, source=SRC):
        lean = self.env.get("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to a Lean 4 executable")
        lines = [source.read_text(encoding="utf-8"), "open CN.PIT.Correction"]
        for i, claim in enumerate(claims):
            lines.extend([f"theorem replay{i} : {claim} := by decide", f"#print axioms replay{i}"])
        proc = subprocess.run([lean, "--stdin"], cwd=self.tmp, env=self.env, input="\n".join(lines),
                              text=True, capture_output=True, timeout=90)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(proc.stderr, "")
        self.assertEqual(proc.stdout.splitlines(),
                         [f"'replay{i}' does not depend on any axioms" for i in range(len(claims))])

    def test_store_export_and_official_examples(self):
        rule = json.loads(META.read_text(encoding="utf-8"))
        stored = self.cli("store", META, SRC)
        self.assertEqual(stored["status"], "STORED")
        self.assertEqual(stored["db"], self.env["LEAN_LAW_DB"])
        for term in ["更正申报", "退税失败", "实际退库", "滞纳金"]:
            hit, = [x for x in self.cli("search", term, "--jurisdiction", "CN")["candidates"] if x["id"] == ID]
            self.assertEqual((hit["version"], hit["digest"]), ("1", stored["digest"]))
        target = self.tmp / "Replay.lean"
        shown = self.cli("show", ID, "1", "--out", target)
        self.assertEqual(target.read_bytes(), SRC.read_bytes())
        self.assertEqual(shown["metadata"], rule)
        self.assertEqual(shown["digest"], stored["digest"])
        self.assertEqual(shown["legal_review"], "PENDING")
        names = re.findall(r"^theorem (\w+)", target.read_text(encoding="utf-8"), re.M)
        self.assertEqual(rule["tests"], ["CN.PIT.Correction." + name for name in names])
        checks = [rule["symbol"], *rule["tests"]]
        self.assertEqual(shown["receipt"]["checked_symbols"], checks)
        self.assertEqual(shown["receipt"]["log"].splitlines(),
                         [f"'{name}' does not depend on any axioms" for name in checks])
        self.cli("build", script="theorems.py")
        item = self.cli("show", "CN.PIT.Correction.insufficientCaseFigures", "--module", ID, "--version", "1",
                        script="theorems.py")
        self.assertEqual(item["status"], "FOUND")
        self.assertIn("balance 2023", item["statement"])
        # Published cases: failed 300-yuan refund, unquantified correction, and a
        # VAT calculation used only to check elapsed days and the fractional fen.
        self.prove([
            "balance 2025 (some true) none none "
            "(some (.filed (some (-30000)) none (some 0))) = none",
            "balance 2023 (some true) none none (some (.filed none none none)) = none",
            "lateFee 2023 (some true) none none none none = none",
            "overdueDays 20181115 20181116 20181127 = some 12",
            "exactFee 2813794 12 = none"], target)

    def test_cash_reconciliation(self):
        claims = []
        for tax in (0, 750000, 1000000, 1300000):
            for prepaid in (0, 1000000):
                for paid, refunded in [(0, 0), (0, 120000), (110000, 0), (200000, 50000)]:
                    net = prepaid + paid - refunded
                    expected = "none" if net < 0 else f"some ({tax-net})"
                    for declared in ("none", "(some (-120000))", "(some 200000)"):
                        claims.append(f"balance 2023 (some true) (some {tax}) (some {prepaid}) "
                                      f"(some (.filed {declared} (some {paid}) (some {refunded}))) = {expected}")
        for year in range(2021, 2028):
            expected = "some (-10000)" if 2022 <= year <= 2026 else "none"
            claims.append(f"balance {year} (some true) (some 90000) (some 100000) "
                          f"(some .unfiled) = {expected}")
        self.prove(claims)

    def test_missing_fields(self):
        claims = []
        for args in [
            ["(some true)", "(some 900000)", "(some 1000000)", "(some .unfiled)"],
            ["(some true)", "(some 1000000)", "(some 20250630)", "(some 20250701)", "(some 20250707)"]
        ]:
            func = "balance" if len(args) == 4 else "lateFee"
            for i in range(len(args)):
                values = args.copy()
                values[i] = "none"
                claims.append(f"{func} 2024 {' '.join(values)} = none")
        for cash in ["none (some 0)", "(some 0) none", "none none"]:
            claims.append(f"balance 2024 (some true) (some 600000) (some 1000000) "
                          f"(some (.filed (some (-400000)) {cash})) = none")
        self.prove(claims)

    def test_calendar_and_fee(self):
        claims = []
        for year in (1900, 2000, 2023, 2024, 2025, 2100):
            for month in range(1, 13):
                day = date(year, month, 1)
                claims.append(f"serial {day:%Y%m%d} = some {day.toordinal()}")
        for due in [date(2023, 6, 30), date(2024, 7, 1), date(2025, 6, 30)]:
            start = due + timedelta(days=1)
            for n in (1, 2, 31, 244, 365, 366, 650):
                end = due + timedelta(days=n)
                for base in (1000000, 1000001, 100000):
                    fee, rem = divmod(base * n, 2000)
                    expected = "none" if rem or fee <= 100 else f"some {fee}"
                    claims.append(f"lateFee {due.year-1} (some true) (some {base}) (some {due:%Y%m%d}) "
                                  f"(some {start:%Y%m%d}) (some {end:%Y%m%d}) = {expected}")
        for d in [0, 20240001, 20251301, 20240230, 20240631, 20251200, 19000229, 21000229]:
            claims.append(f"serial {d} = none")
        claims.extend(["lateFee 2024 (some false) (some 1000000) (some 20250630) (some 20250701) "
                       "(some 20250707) = none",
                       "lateFee 2024 (some true) (some 1000000) (some 20240630) (some 20240701) "
                       "(some 20240707) = none"])
        self.prove(claims)


if __name__ == "__main__":
    unittest.main(verbosity=2)
