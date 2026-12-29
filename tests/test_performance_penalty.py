"""Test the exact v1 modules in a disposable library and exercise exported Lean."""
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
LIB = ROOT / "rules/individual"
# The two frozen v1 records must stay compatible with the November 2022 case.
VERSION_ONE = {
    "Performance": "a5409bca5e0b668cd763bd8c68722e50770ba9729cb87990ddaa35fb6a556071",
    "Penalty": "63fa17e309dba7a5596568a4f560e4104d2deec26fe62df61ad7eeb657aa7fe6",
}


class PerformancePenalty(unittest.TestCase):
    @classmethod
    def run_command(cls, *args):
        p = subprocess.run(args, cwd=cls.folder, env=cls.env, text=True,
                           capture_output=True, timeout=90)
        if p.returncode or p.stderr:
            raise AssertionError(p.stdout + p.stderr)
        return p.stdout

    @classmethod
    def cli(cls, *args):
        return json.loads(cls.run_command(sys.executable, "-B", ROOT / "scripts/lean_law.py", *args))

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name).resolve()
        db = cls.folder / "isolated.sqlite3"
        cls.env = dict(os.environ, LEAN_LAW_DB=str(db), PYTHONDONTWRITEBYTECODE="1")
        for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
            cls.env.pop(k, None)
        cls.lean = cls.env.get("LEAN_LAW_BIN") or shutil.which("lean") or "lean"
        cls.stored = {}
        for key in VERSION_ONE:
            r = cls.cli("store", LIB / (key + ".json"), LIB / (key + ".lean"))
            export = cls.folder / (key + ".lean")
            readback = cls.cli("show", r["id"], "1", "--out", export)
            cls.stored[key] = r, readback, export

    def test_v1_identity_and_lookup(self):
        for key, query in [("Performance", "表演家"), ("Penalty", "罚款倍数")]:
            with self.subTest(key=key):
                saved, found, path = self.stored[key]
                self.assertEqual(saved["status"], "STORED")
                self.assertEqual(saved["db"], self.env["LEAN_LAW_DB"])
                self.assertEqual(saved["id"], "cn.ind." + key.lower())
                self.assertEqual(found["metadata"], json.loads((LIB / (key + ".json")).read_text()))
                self.assertEqual(path.read_bytes(), (LIB / (key + ".lean")).read_bytes())
                hits = self.cli("search", query, "--jurisdiction", "CN")["candidates"]
                hit, = [row for row in hits if row["id"] == saved["id"]]
                for r in (saved, found, hit):
                    self.assertEqual(r["digest"], VERSION_ONE[key])
                    self.assertEqual(r["legal_review"], "PENDING")
                names = [found["metadata"]["symbol"], *found["metadata"]["tests"]]
                self.assertEqual(found["receipt"]["checked_symbols"], names)
                self.assertEqual(found["receipt"]["log"].splitlines(),
                                 [f"'{n}' does not depend on any axioms" for n in names])

    def verify(self, key, cases):
        lean = self.folder / "Check.lean"
        src = self.stored[key][2].read_text()
        lines = [src, f"open CN.Individual.{key}"]
        for i, claim in enumerate(cases):
            lines.append(f"theorem check{i} : {claim} := by decide\n#print axioms check{i}")
        lean.write_text("\n".join(lines)+"\n")
        self.assertEqual(self.run_command(self.lean, lean.name).splitlines(),
                         [f"'check{i}' does not depend on any axioms" for i in range(len(cases))])

    def test_activity_and_treaty(self):
        claims = []
        for y in (2019, 2020):
            for payer in ("none", "(some false)", "(some true)"):
                claims += [
                    f"domestic {y} (some true) (some true) (some false) {payer} = some true",
                    f"domestic {y} (some true) none (some false) {payer} = none",
                    f"domestic {y} (some true) (some true) none {payer} = none",
                    f"domestic {y} (some true) (some false) (some false) {payer} = none",
                ]
            # Nationality alone never fills in a treaty residence determination.
            for resident in ("none", "(some false)", "(some true)"):
                for covered in ("none", "(some false)", "(some true)"):
                    for exchange in ("none", "(some false)", "(some true)"):
                        expected = "none"
                        if resident == covered == "(some true)" and exchange != "none":
                            expected = "some false" if exchange == "(some true)" else "some true"
                        claims.append(f"mayTax {y} {resident} {covered} {exchange} = {expected}")
        claims += ["failsForeignSource none = none", "failsForeignSource (some false) = none",
                   "mayTax 2018 (some true) (some true) (some false) = none",
                   "mayTax 2021 (some true) (some true) (some true) = none"]
        self.verify("Performance", claims)

    def test_penalty_scope_and_fen(self):
        claims = ["implied 2022 (some false) (some 400) (some 1000) = none",
                  "implied 2022 none (some 500) (some 1000) = none",
                  "implied 2022 (some true) none (some 1000) = none",
                  "implied 2022 (some true) (some 400) none = none",
                  "residual (some 1000) none = none", "residual none (some 0) = none"]
        for pct in (0, 49, 50, 51, 75, 100, 125, 300, 400, 499, 500, 501):
            for fen in (0, 1, 3, 100, 99_999, 10**12):
                base = Fraction(fen * 100, pct) if 50 <= pct <= 500 else None
                expected = f"some {int(base)}" if base and base.denominator == 1 else "none"
                claims.append(f"implied 2022 (some true) (some {pct}) (some {fen}) = {expected}")
        self.verify("Penalty", claims)

    def test_publication_precision(self):
        # Tax office notice c5183027, 25 November 2022. Compare two hypothetical
        # underlying bases with the same printed figures, not an official rounding rule.
        display = lambda x: Decimal(x).quantize(Decimal("1E2"), rounding=ROUND_HALF_UP)
        self.assertEqual([display(x) for x in (8625*4, 840*5, 8625+840)],
                         [34500, 4200, 9500])
        self.assertEqual([display(x) for x in (8626*4, 841*5, 8626+841)],
                         [34500, 4200, 9500])
        p = "implied 2022 (some true) (some 400) (some 34500000000)"
        q = "implied 2022 (some true) (some 500) (some 4200000000)"
        self.verify("Penalty", [
            f"add ({p}) ({q}) = some 9465000000",
            f"residual (some 9500000000) (add ({p}) ({q})) = some 35000000",
            "residual (some 60000000000) (add (add (some 9500000000) (some 8400000000)) "
            "(add (some 34500000000) (some 4200000000))) = some 3400000000",
        ])


if __name__ == "__main__":
    unittest.main()
