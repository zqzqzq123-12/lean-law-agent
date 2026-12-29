#!/usr/bin/env python3
"""Reproduce bundled solver checks with the actual Lean binary. No external APIs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
LEAN = os.getenv("LEAN_LAW_BIN") or "lean"
CMD = [sys.executable, str(ROOT / "scripts/lean_law.py")]
def request(facts, ids, **extra):
    return {"jurisdiction":"AT", "year":2026, "facts":facts, "queries":ids, **extra}

def tax(x, **extra):
    return request({"taxable_eur":x}, ["tax.exact","tax.rounded"], **extra)

def vote(age, citizen=True, excluded=False):
    return request({"age_on_election_day":age, "citizen_on_record_date":citizen, "excluded_on_record_date":excluded},["election.vote","election.stand"])

def invoke(data, *args, status="VERIFIED"):
    raw = data if isinstance(data, str) else json.dumps(data)
    run = subprocess.run(CMD + ["check", *args], input=raw, capture_output=True, text=True, timeout=90)
    report = json.loads(run.stdout)
    assert (run.returncode==0) == (status=="VERIFIED"), (run.returncode, report)
    assert report["status"] == status, report
    if status!="VERIFIED":
        assert "results" not in report
        return report
    return [r["answer"] for r in report["results"]]


class Tests(unittest.TestCase):
    def test_search(self):
        for q, rid in [("国民议会能否参选","election.stand"),("被选举为议员","election.stand"),("投票","election.vote"),("§ 33 精确税额","tax.exact"),("取整的税额","tax.rounded"),("如何起诉离婚",None)]:
            c = json.loads(subprocess.check_output(CMD+["search",q]))["candidates"]
            self.assertEqual(c[0]["id"] if c else None,rid)
    def test_tariff(self):
        for x, exact, rounded in [("0","0.0000","0"),("13539","0.0000","0"),("13539.01","0.0020","0"),("13541.49","0.4980","0"),("13541.50","0.5000","1"),("21992","1690.6000","1691"),("30000.00","4093.0000","4093"),("1000001","483721.3700","483721")]:
            self.assertEqual(invoke(tax(x)), [exact+" EUR", rounded+" EUR"])
    def test_election(self):
        for values, expected in [((15,),[False,False]),((16,),[True,False]),((17,),[True,False]),((18,),[True,True]),((40,False,False),[False,False]),((25,True,True),[False,False])]:
            self.assertEqual(invoke(vote(*values)),expected)
    def test_refusal(self):
        for status, examples in [
            ("NEED_FACTS",[vote(18,True,None),vote(None),tax(None),{"facts":{},"queries":["tax.exact"]}]),
            ("OUT_OF_SCOPE",[tax("30000",jurisdiction="CN"),tax("100",year=2025),request({},["unknown"]),request({"gross_eur":"50000"},["tax.exact"])]),
            ("INVALID_INPUT",[vote(True),vote(16,"true"),tax("-1"),tax(1.5),tax("1.234"),tax("500\n#eval IO.println 1"),tax("30000",queries=["tax.exact","election.vote"]),'{"facts":{}, "facts":{}}'])]:
            for item in examples:
                invoke(item,status=status)
    def test_replay(self):
        with TemporaryDirectory() as td:
            out = Path(td)/"proof"
            invoke(tax("30000"),"--out",str(out))
            src = (out/"Case.lean").read_text()
            self.assertEqual(hashlib.sha256(src.encode()).hexdigest(),json.loads((out/"result.json").read_text())["case_sha256"])
            invoke(tax("30000"),"--out",str(out),status="OUTPUT_EXISTS")
            replay = subprocess.run([LEAN, "Case.lean"],cwd=out,capture_output=True,text=True)
            self.assertEqual(replay.returncode,0,replay.stdout)
            bad = src.replace("theorem caseResult2 : festgesetzt tarif2026 3000000 = 4093", "theorem caseResult2 : festgesetzt tarif2026 3000000 = 4094")
            self.assertNotEqual(src,bad)
            (out/"Wrong.lean").write_text(bad)
            run = subprocess.run([LEAN, "Wrong.lean"],cwd=out,capture_output=True,text=True)
            self.assertNotEqual(run.returncode,0)
            self.assertIn("4094",run.stdout+run.stderr)
    def test_reference(self):
        eg = (ROOT/"references/compose.md").read_text().split("```lean")[1].split("```")[0]
        with TemporaryDirectory() as td:
            demo = Path(td)/"Compare.lean"
            demo.write_text((ROOT/"rules/AustrianLawLean/EStG/Tarif.lean").read_text()+"\n"+eg)
            run = subprocess.run([LEAN, "Compare.lean"],cwd=td,capture_output=True,text=True)
            self.assertEqual(run.returncode,0,run.stdout)
            self.assertIn("2402",run.stdout)
if __name__ == "__main__":
    unittest.main(verbosity=2)
