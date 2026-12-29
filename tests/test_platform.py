"""Platform withholding. Use a temporary registry and an independent marginal-rate oracle."""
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
RULE = ROOT / "rules/pit/Platform.lean"
META = RULE.with_suffix(".json")
BOUNDS = [36000, 144000, 300000, 420000, 660000, 960000]
OK = "(some true) (some true)"


def tax(gross, months, paid=0, exempt=0, other=0, relief=0):
    """Compute on slices of the taxable amount rather than using quick deductions."""
    base = max(0, Fraction(4*gross, 5) - months*500000 - exempt - other)
    total = Fraction(0)
    lower = 0
    for upper, rate in zip(BOUNDS+[base/100], [3, 10, 20, 25, 30, 35, 45]):
        total += max(0, min(base, upper*100) - lower)*Fraction(rate, 100)
        lower = upper*100
    due = max(0, total - paid - relief)
    return "none" if due.denominator != 1 else f"some {due.numerator}"


class PlatformTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "registry.sqlite"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args):
        r = subprocess.run([sys.executable, ROOT / "scripts/lean_law.py", *args],
                           cwd=self.work, text=True, env=self.env, capture_output=True, timeout=90)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        return json.loads(r.stdout)

    def prove(self, cases, source=RULE):
        lean = os.getenv("LEAN_LAW_BIN") or shutil.which("lean")
        self.assertTrue(lean, "Set LEAN_LAW_BIN to a Lean 4 executable")
        code = source.read_text(encoding="utf-8") + "\nopen CN.PIT.Platform\n"
        code += "".join(f"example : {s} := by decide\n" for s in cases)
        r = subprocess.run([lean, "--stdin"], input=code, cwd=self.work, text=True,
                           env=self.env, capture_output=True, timeout=90)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertNotIn("warning:", r.stdout + r.stderr)

    def test_registry_and_official_example(self):
        stored = self.cli("store", META, RULE)
        self.assertEqual(stored["status"], "STORED")
        hits = self.cli("search", "平台劳务报酬", "--jurisdiction", "CN")["candidates"]
        hit, = [h for h in hits if h["id"] == "cn.pit.platform" and h["version"] == "1"]
        exported = self.work / "Export.lean"
        shown = self.cli("show", "cn.pit.platform", "1", "--out", exported)
        self.assertEqual(shown["metadata"], json.loads(META.read_text(encoding="utf-8")))
        self.assertEqual(exported.read_bytes(), RULE.read_bytes())
        for item in (shown, hit):
            self.assertEqual(item["digest"], stored["digest"])
            self.assertEqual(item["legal_review"], "PENDING")
        self.assertNotIn("warning:", shown["receipt"]["log"])
        # The interpretation of STA 2025 No.16 gives month numbers without a year.
        # Reproduce its revised method in 2026, after the effective date.
        items = [7000, 7500, 0, 0, 7200, 6000, 8000]
        months = [f"some (.basic [{x*100}])" if x else "some .gap" for x in items]
        prior = [0, 1800, 0, 0, 0, 2280, 2280]
        dues = [1800, 3000, 0, 0, 2280, 0, 3600]
        cases = [f"assess {202606+i} {OK} [{', '.join(months[:i+1])}] (some {p}) = some {w}"
                 for i, (p, w) in enumerate(zip(prior, dues))]
        run = f"simulate 202612 {OK} [{', '.join(months)}]"
        cases += [f"{run} = some {dues}", f"({run}).map List.sum = some 10680"]
        self.prove(cases, exported)

    def test_bracket_edges(self):
        cases = []
        for yuan in [0, *BOUNDS, 1000000]:
            for delta in [-1000, -1, 0, 1, 1000]:
                gross = (yuan+5000)*125 + delta
                cases.append(f"assess 202601 {OK} [some (.basic [{gross}])] (some 0) = {tax(gross, 1)}")
        self.prove(cases)

    def test_actual_and_simulated(self):
        months = "[some (.basic [1000000, 4500000]), some (.adjusted [6800000] (some 100000) (some 50000) (some 1000))]"
        self.prove([f"assess 202602 {OK} {months} (some {p}) = {tax(12300000,2,p,100000,50000,1000)}"
                    for p in [0, 138000, 900000]] + [
            f"simulate 202603 {OK} [some (.basic [800000]), some .gap, some (.basic [800000])] = some [4200, 0, 4200]",
            f"simulate 202603 {OK} [some (.basic [800000]), none, some (.basic [800000])] = none",
            f"simulate 202612 {OK} (List.replicate 12 (some (.basic [625000]))) = some (List.replicate 12 0)"])

    def test_invalid_and_missing(self):
        default = ["202612", "(some true)", "(some true)", "[some (.basic [700000])]", "(some 0)"]
        cases = []
        for i, v in ([(0, str(x)) for x in (202509, 202600, 202613, 1000001)] +
                     [(j, k) for j in (1, 2) for k in ("none", "(some false)")] +
                     [(3, x) for x in ("[]", "[none]", "[some (.basic [0])]",
                                      "[some (.adjusted [700000] none (some 0) (some 0))]",
                                      "[some (.adjusted [700000] (some 0) (some 0) none)]")] +
                     [(4, "none"), (4, "(some 1)")]):
            args = default.copy()
            args[i] = v
            cases.append(f"assess {' '.join(args)} = none")
        for date in (202510, 202601):
            cases.append(f"simulate {date} {OK} [some (.basic [700000]), some (.basic [750000])] = none")
        self.prove(cases)


if __name__ == "__main__":
    unittest.main(verbosity=2)
