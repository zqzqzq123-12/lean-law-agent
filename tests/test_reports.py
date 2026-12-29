"""Offline regression of the exact case builder with actual SQLite and Lean."""
from pathlib import Path
import json, os, shutil, subprocess, sys, tempfile, unittest, hashlib
sys.dont_write_bytecode=True
SKILL=Path(os.getenv('LEAN_LAW_SKILL', Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0,str(SKILL/'scripts'))
import tax_case as t
class Reports(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.p=Path(tmp.name)
        self.src=self.p/'src'
        shutil.copytree(SKILL/'examples/cn-pit',self.src)
        self.out=self.p/'results'
        self.d=t.read(self.src/'brief.json')
    def go(self,ok=True):
        t.write_json(self.src/'brief.json',self.d)
        run=subprocess.run([sys.executable,'-B',str(SKILL/'scripts/tax_case.py'),'build',str(self.src),'--out',str(self.out)],text=True,capture_output=True)
        self.assertEqual(run.returncode==0,ok,run.stderr)
        return run.stderr
    def test_amount_tamper(self):
        self.d['money']['amountRefund']='341'
        self.assertIn('LEAN_ERROR',self.go(False))
        self.assertFalse(self.out.exists())
    def test_year_conflict(self):
        self.d['period']='2019 年度'
        self.assertIn('所属期',self.go(False))
    def test_dated_transaction(self):
        self.d['rule_dates']={'cn.pit.settlement':['2028-02-01']}
        self.assertIn('日期',self.go(False))
    def test_template_and_replay(self):
        self.go()
        self.assertTrue((self.out/'report.pdf').read_bytes().startswith(b'%PDF'))
        self.assertIn('340 元',(self.out/'answer.md').read_text())
        self.assertNotIn('Lean',(self.out/'answer.md').read_text())
        self.assertIn("caseMoney_amountAnnual",(self.out/'lean.log').read_text())
        self.assertIn('已存在',self.go(False))
        (self.out/'brief.json').write_text('{}')
        altered=subprocess.run([sys.executable,str(SKILL/'scripts/tax_case.py'),'pdf',str(self.out),'--out',str(self.p/'bad.pdf')],capture_output=True)
        self.assertNotEqual(altered.returncode,0)
        self.assertFalse((self.p/'bad.pdf').exists())
    def test_map(self):
        a=t.triage('')
        self.assertEqual(len(a['candidate_taxes']),18)
        self.assertFalse(a['missing'])
        for q,rid in [('外籍个人购房','housing'),('个人独资','subject'),('非居民月度工资','crossborder'),('车船税','vehicle'),('城建税','vat'),('跨境进口','customs'),('水资源税','resources')]:
            self.assertIn('cn.ind.'+rid,t.triage(q)['reading_order'])
        self.assertTrue(t.triage('外籍在华')['cross_border_check'])
    def test_source_consistency(self):
        mods={m['id']:(m,src) for m,src,_,_ in t.ll.stored_rules()}
        for folder in ['pit','individual','examples']:
            for p in (SKILL/'rules'/folder).glob('*.json'):
                m=t.read(p)
                self.assertEqual(mods[m['id']],(m,p.with_suffix('.lean').read_text()))
    def test_fail_if_jargon(self):
        self.d['decision']='Lean 验证通过。'
        self.assertIn('移出律师正文',self.go(False))
if __name__=='__main__':unittest.main(verbosity=2)
