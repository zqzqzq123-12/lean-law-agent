"""Vehicle tax tests. Use only an isolated database and artificial facts."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
RULE = ROOT / "rules/individual/Vehicle.lean"
CLI = ROOT / "scripts/lean_law.py"


class VehicleTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "temp.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        run = subprocess.run([sys.executable, CLI, *args], cwd=self.work, env=self.env,
                             capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 0, (args, run.stdout, run.stderr))
        return json.loads(run.stdout)

    def prove(self, rows, source=RULE):
        lean = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to a local Lean 4 binary")
        code = source.read_text(encoding="utf-8") + "\nopen CN.Individual.Vehicle\n"
        for year, event, expected in rows:
            result = "none" if expected is None else f"some {expected}"
            code += f"example : taxFen {year} ({event}) = {result} := by decide\n"
        run = subprocess.run([lean, "--stdin"], input=code, cwd=self.work, env=self.env,
                             capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        self.assertNotIn("warning:", run.stdout + run.stderr)

    def test_roundtrip(self):
        receipt = self.cli("store", RULE.with_suffix(".json"), RULE)
        self.assertEqual(receipt["status"], "STORED")
        found = self.cli("search", "车船税 购置税 超豪华小汽车", "--jurisdiction", "CN")
        row, = [r for r in found["candidates"] if r["id"] == "cn.ind.vehicle" and r["version"] == "1"]
        export = self.work / "Vehicle.lean"
        shown = self.cli("show", "cn.ind.vehicle", "1", "--out", export)
        self.assertEqual(export.read_bytes(), RULE.read_bytes())
        self.assertNotIn("warning:", shown["receipt"]["log"])
        for obj in [shown, row]:
            self.assertEqual(obj["digest"], receipt["digest"])
            self.assertEqual(obj["legal_review"], "PENDING")
        self.prove([(2026, ".purchase .nevPassenger (some 32000000)", 1700000),
                    (2026, ".holding .pureElectricOrFuelCellPassenger", 0),
                    (2026, ".retail .domesticBuyer", 0)], export)

    def test_acquisition(self):
        rows = []
        for year in range(2024, 2028):
            for yuan in [200000, 299999, 300000, 300001, 500000]:
                standard = yuan * 10
                saving = standard if year <= 2025 else standard // 2
                cap = 3000000 if year <= 2025 else 1500000
                for kind, expected in [("standard", standard), ("nevOther", standard - saving),
                                       ("nevPassenger", standard - min(cap, saving)),
                                       ("freightTrailer", standard // 2)]:
                    rows.append((year, f".purchase .{kind} (some {yuan*100})", expected))
        rows += [(2026, ".purchase (.fuelMotorcycle 151) (some 2000000)", 200000),
                 (2025, ".purchase .alreadyTaxed none", 0),
                 (2024, ".purchase .exempt none", 0),
                 (2023, ".purchase .standard (some 9000000)", None),
                 (2026, ".purchase .standard none", None),
                 (2026, ".purchase .nevPassenger (some 29999999)", None)]
        self.prove(rows)

    def test_holding(self):
        rows = []
        def add(asset, result, period=".fullYear", half="(some false)"):
            rows.append((2026, f".holding (.liable ({asset}) {period} {half})", result))
        for m in range(1, 13):
            add(".passenger 1600 (some 36000)", 1500*(13-m), f"(.newlyAcquired {m})", "(some true)")
        for m in (0, 13):
            add(".passenger 1600 (some 36000)", None, f"(.newlyAcquired {m})")
        for ml, low, high in [(1000, 60, 360), (1600, 300, 540), (2000, 360, 660),
                              (2500, 660, 1200), (3000, 1200, 2400), (4000, 2400, 3600),
                              (4001, 3600, 5400)]:
            for yuan in (low-1, low, high, high+1):
                add(f".passenger {ml} (some {yuan*100})", yuan*100 if low <= yuan <= high else None)
        add(".passenger 1601 (some 36000)", None, half="(some true)")
        add(".passenger 1600 (some 36000)", None, half="none")
        add(".motorVessel 200000", 60000)
        add(".motorVessel 200001", 80000)
        add(".motorVessel 2000001", 1000001)  # half fen rounds up after applying the full rate
        add(".motorVessel 10001000", 6000600)
        add(".yacht 10000 false", 600000)
        add(".yacht 10001 false", 900090)
        add(".yacht 18001 false", 2340130)
        add(".yacht 30001 false", 6000200)
        add(".yacht 30001 true", 1800060)
        add(".yacht 4999 false", None)
        rows += [(2026, ".holding ." + kind, 0)
                 for kind in ["exempt", "temporaryEntry", "notOwnerOrManager", "settledTransfer"]]
        self.prove(rows)

    def test_retail_dates_and_roles(self):
        rows = [(2027, ".retail .domesticBuyer", 0), (2027, ".retail .selfImport", None),
                (2026, ".retail (.usedCarSale 720)", 0), (2025, ".retail (.usedCarSale 719)", None)]
        def add(year, md, product, yuan, expected, stock="none"):
            rows.append((year, f".retail (.newSale {md} {product} (some {yuan*100}) {stock})", expected))
        for year, md, threshold in [(2024, 229, 1300000), (2025, 719, 1300000),
                                    (2025, 720, 900000), (2026, 1231, 900000)]:
            for price in (threshold-1, threshold, threshold+1):
                add(year, md, "(.passenger 4001)", price, price*10 if price >= threshold else 0)
        add(2025, 229, "(.passenger 4001)", 1300000, None)
        add(2026, 431, ".lightBus", 1300000, None)
        add(2027, 101, "(.passenger 4000)", 1200000, 42000000, "(some false)")
        add(2027, 101, ".withoutCylinder", 700000, 0, "(some false)")
        add(2027, 101, ".lightBus", 950000, 14250000, "(some false)")
        for product, rate in [("passenger 1000", 1), ("passenger 1500", 3), ("passenger 2000", 5),
                              ("passenger 2500", 9), ("passenger 3000", 12), ("passenger 4000", 25),
                              ("passenger 4001", 40), ("motorcycle 249", 0), ("motorcycle 250", 3),
                              ("motorcycle 251", 10), ("yacht 4999", 0), ("yacht 5000", 10),
                              ("yacht 23999", 10), ("yacht 24000", 15)]:
            add(2027, 101, f"(.{product})", 600000, 600000*rate, "(some false)")
            add(2027, 101, f"(.{product})", 600000, 0, "(some true)")
        self.prove(rows)


if __name__ == "__main__":
    unittest.main(verbosity=2)
