"""Exercise rule persistence through the public CLI in isolated temporary databases."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
CLI = ROOT / "scripts/lean_law.py"
META = ROOT / "rules/examples/Residence.json"
RULE = ROOT / "rules/examples/Residence.lean"
RULE_ID = "cn.pit.residence"


class StoreTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.work / "rules.sqlite3"),
                        PYTHONDONTWRITEBYTECODE="1")

    def cli(self, *args, success=True):
        run = subprocess.run(
            [sys.executable, CLI, *args], cwd=self.work, env=self.env,
            text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(run.returncode == 0, success, (args, run.returncode, run.stdout, run.stderr))
        self.assertNotIn("Traceback (most recent call last)", run.stderr)
        return run.stdout

    def metadata(self, **changes):
        data = json.loads(META.read_text(encoding="utf-8"))
        data.update(changes)
        copy = self.work / "Residence.json"
        copy.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        return copy

    def search(self):
        data = json.loads(self.cli("search", "183天", "--jurisdiction", "CN"))
        return [row for row in data["candidates"] if row["id"] == RULE_ID]

    def test_store_search_and_export(self):
        self.assertEqual(self.search(), [])
        for expected in ("STORED", "UNCHANGED"):
            report = json.loads(self.cli("store", META, RULE))
            self.assertEqual(report["status"], expected, report)
        found = self.search()
        self.assertTrue(found)
        conflict = self.metadata(title="同一版本改写标题")
        self.cli("store", conflict, RULE, success=False)
        self.assertEqual(self.search(), found)

        out = self.work / "Exported.lean"
        self.cli("show", RULE_ID, "1", "--out", out)
        self.assertEqual(out.read_bytes(), RULE.read_bytes())
        original = b"-- existing local changes\n"
        out.write_bytes(original)
        self.cli("show", RULE_ID, "1", "--out", out, success=False)
        self.assertEqual(out.read_bytes(), original)

    def test_rejected_proof_is_not_stored(self):
        meta = self.metadata(version="2")
        broken = self.work / "Residence.lean"
        broken.write_bytes(RULE.read_bytes() + b"\ntheorem wrongProof : (1 : Nat) = 2 := by decide\n")
        self.cli("store", meta, broken, success=False)
        self.assertEqual(self.search(), [])
        out = self.work / "Rejected.lean"
        self.cli("show", RULE_ID, "2", "--out", out, success=False)
        self.assertFalse(out.exists())
        # A valid proof with the same metadata must still be admissible.
        report = json.loads(self.cli("store", meta, RULE))
        self.assertEqual(report["status"], "STORED", report)


if __name__ == "__main__":
    unittest.main(verbosity=2)
