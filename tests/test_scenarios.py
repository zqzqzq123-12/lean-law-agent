"""Behavioral checks for portable, pinned and data-only tax scenarios."""
import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scenarios as runbook


class ScenarioTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.base = runbook.read(runbook.ROOT / "scenarios/res.json")

    def test_replay_published_scenarios(self):
        report = runbook.run(sorted((runbook.ROOT / "scenarios").glob("*.json")))
        by_id = {r["id"]: r["output"] for g in report["groups"] for r in g["cases"]}
        self.assertEqual(report["passed"], len(by_id))
        self.assertEqual(report["controls"], len(by_id)-len(report["groups"]))
        self.assertIs(by_id["RES-182"], False)
        self.assertIs(by_id["RES-183"], True)
        self.assertIsNone(by_id["PLAT-MISSING"])
        self.assertEqual(by_id["PLAT-GAP"], 2280)
        self.assertEqual(by_id["NEV-2026"] - by_id["NEV-2025"], 1500000)
        self.assertGreater(by_id["HOME-EQUAL"], by_id["HOME-BELOW"])
        self.assertIsNone(by_id["PEN-RECEIPT"])
        self.assertEqual(by_id["PEN-EXHAUSTED"], 0)

    def test_mismatch_reports_case_and_actual(self):
        self.base["cases"][0]["output"] = True
        with self.assertRaisesRegex(ValueError, "RES-182.*some true.*some false"):
            runbook.group(self.base, self.folder)

    def test_closed_data_only(self):
        # Values and output, unlike metadata, are translated into proofs. No
        # attacker-controlled text is accepted at an expression boundary.
        with patch.object(runbook.ll, "run", side_effect=AssertionError("未通过校验不应启动 Lean")):
            for key, val in [("境内完整天数", True), ("境内完整天数", 182.0),
                             ("境内完整天数", "182) false\n#eval 0"), ("有住所", 0), ("额外", 0)]:
                with self.subTest(key=key, val=val):
                    d = copy.deepcopy(self.base)
                    d["cases"][0]["input"][key] = val
                    with self.assertRaises(ValueError):
                        runbook.group(d, self.folder)
            for field, val in [("period", "2018-12-31"), ("period", "2025-02-29"), ("output", 1),
                               ("output", "false"), ("id", "a\n#eval 42")]:
                d = copy.deepcopy(self.base)
                d["cases"][0][field] = val
                with self.assertRaises(ValueError):
                    runbook.group(d, self.folder)

    def test_single_condition_and_rule_binding(self):
        with patch.object(runbook.ll, "run", side_effect=AssertionError("不应运行")):
            for field, val in [("name", "引用未登记函数"), ("rule", "cn.pit.pension"),
                               ("unit", "元"), ("law", [["编造", "https://example.org"]])]:
                with self.assertRaises(ValueError):
                    runbook.group(dict(self.base, **{field: val}), self.folder)
            with self.assertRaises(runbook.ll.Stop):
                runbook.group(dict(self.base, version="v-unregistered"), self.folder)
            self.base["cases"][1]["input"]["年度结束"] = False
            with self.assertRaisesRegex(ValueError, "一个条件"):
                runbook.group(self.base, self.folder)

    def test_refuse_unpublished_code(self):
        row = runbook.ll.show_rule(self.base["rule"], self.base["version"], None)
        row["source"] += "\n#eval 123"
        with patch.object(runbook.ll, "show_rule", return_value=row):
            with self.assertRaisesRegex(ValueError, "快照"):
                runbook.group(self.base, self.folder)

    def test_invalid_file_is_identified(self):
        p = self.folder / "test.json"
        p.write_text(json.dumps(dict(self.base, unit="元")), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, r"test\.json.*单位"):
            runbook.run([p])


if __name__ == "__main__":
    unittest.main()
