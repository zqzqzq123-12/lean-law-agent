"""Run with Python 3 and a local Lean 4 installation."""
from pathlib import Path
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
sys.dont_write_bytecode = True
base = Path(os.getenv("LEAN_LAW_SKILL",Path(__file__).resolve().parents[1])).resolve()
spec = importlib.util.spec_from_file_location("law", base/"scripts/lean_law.py")
law=importlib.util.module_from_spec(spec)
spec.loader.exec_module(law)
def cn(x):
    return {"year":2025,"jurisdiction":"CN","queries":["cn.annual"],"facts":{"resident":True,"taxable_cny":x}}
def salary(gross, extra):
    return {"year":2026,"jurisdiction":"CN","queries":["cn.salary"],"facts":{"resident":True,"salary_only":True,"salary_cny":gross,"additional_deductions_cny":extra}}

class ChinaTests(unittest.TestCase):
    def test_lookup(self):
        self.assertEqual(law.search("中国个税应纳税所得额")["candidates"][0]["id"],"cn.annual")
        self.assertEqual(law.search("中国年薪12万")["candidates"][0]["id"],"cn.salary")
        self.assertEqual(law.search("奥地利个税")["candidates"][0]["id"],"tax.exact")
    def test_stop(self):
        for case, status in [(salary("120000",None),"NEED_FACTS"),(cn("30000.01"),"OUT_OF_SCOPE"),
            (cn("5.123"),"INVALID_INPUT"),(cn("3500")|{"year":2024},"OUT_OF_SCOPE"),
            (cn("0")|{"jurisdiction":"AT"},"OUT_OF_SCOPE"),(cn("5")|{"facts":{"resident":False,"taxable_cny":"5"}},"OUT_OF_SCOPE"),
            (salary("1","0")|{"queries":["cn.annual"]},"OUT_OF_SCOPE")]:
            with self.assertRaises(law.Stop) as result:
                law.check(case)
            self.assertEqual(result.exception.data["status"],status)
            self.assertNotIn("验证通过",law.markdown(result.exception.data))
    def test_brackets(self):
        mod,code,_,_=law.prepare(cn("1"))
        code+="\nopen "+mod["namespace"]+"\n"
        for x,tax in [(0,0),(36000,108000),(144000,1188000),(300000,4308000),
                      (420000,7308000),(660000,14508000),(960000,25008000),(1000000,26808000)]:
            for step in (-1,0,1):
                if x+step<0: continue
                y=x+step
                result=law.cn_explanation(cn(str(y)))["tax_fen"]
                if not step: self.assertEqual(result,tax)
                code+=f"example : comprehensiveTaxQuickFen {100*y} = {result} ∧ comprehensiveTaxBracketSumFen {100*y} = {result} := by decide\n"
        with tempfile.TemporaryDirectory() as d:
            (Path(d)/"Boundaries.lean").write_text(code)
            law.run(law.lean_binary(),d,"boundaries","Boundaries.lean")
    def test_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            for i,(case, result) in enumerate([(cn("55200"),300000),(salary("120000","0"),348000),
                                                (salary("120000","4800"),300000),(salary("30000","0"),0)]):
                path=Path(tmp)/str(i)
                out=law.check(case,str(path))
                self.assertEqual(int(out["results"][0]["lean_value"]),result)
                self.assertIn(law.cny(result),(path/"answer.md").read_text())
                for name in ("LICENSE","NOTICE","lean.log","input.json","result.json","Case.lean"):
                    self.assertTrue((path/name).is_file())
                self.assertIn("lean-cn-law",(path/"NOTICE").read_text())
if __name__=="__main__":
    unittest.main(verbosity=2)
