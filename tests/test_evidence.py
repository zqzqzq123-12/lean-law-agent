"""Negative controls and end-to-end evidence checks using only the synthetic brief."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, re, os, sys, shutil, unittest, json
SKILL=Path(os.getenv('LEAN_LAW_SKILL',Path(__file__).resolve().parents[1])).resolve()
TOOL=SKILL/'scripts/tax_case.py'

class Evidence(unittest.TestCase):
    def setUp(self):
        tmp=TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.p=Path(tmp.name)
        self.src=self.p/'source'
        self.out=self.p/'out'
        shutil.copytree(SKILL/'examples/cn-pit',self.src)
        self.d=json.loads((self.src/'brief.json').read_text())
        self.claim=self.src/'Claim.lean'
    def cli(self,*args,ok=True,data=None):
        r=subprocess.run([sys.executable,'-B',TOOL,*args],capture_output=True,text=True,input=data)
        self.assertEqual(r.returncode==0,ok,r.stderr+r.stdout)
        return json.loads(r.stdout) if ok else r.stderr
    def build(self,ok=True):
        (self.src/'brief.json').write_text(json.dumps(self.d))
        return self.cli('build',self.src,'--out',self.out,ok=ok)
    def test_literal_amount(self):
        # Correct digits, no calculation. The Lean equality alone would pass.
        self.claim.write_text(self.claim.read_text().split('def amountRefund')[0]+
                              'def amountRefund : Option Nat := some 34000\n')
        self.assertIn('金额未引用规则定义',self.build(False))
        self.assertFalse(self.out.exists())
    def test_unused_rule(self):
        self.d['rules']['cn.pit.pension']='1'
        self.claim.write_text('open CN.PIT.Pension\n'+self.claim.read_text())
        self.assertIn('未实际引用',self.build(False))
    def test_wrong_references(self):
        for refs in ({},{'reason1':[0,2,3],'reason2':[1],'ledger':[1,4]},
                     {'reason1':[2,3],'reason2':[1],'ledger':[True,4]},
                     {'reason1':[2,3],'reason2':[1],'ledger':[1,1,4]},
                     {'reason1':[2,3],'reason2':[1],'ledger':[5,4]}):
            self.d['refs']=refs
            self.build(False)
            self.assertFalse(self.out.exists())
    def test_missing_material(self):
        self.claim.unlink()
        for record in self.d['citations']:record.pop('claims',None)
        self.d.update(mode='incomplete',rules={},money={},bindings={},decision='尚需调取预缴记录。',
                      proof_scope='未作个案证明。',ledger=[],refs={'reason1':[2,3],'reason2':[1],'action':[4]},
                      synopsis='材料不齐。')
        self.assertEqual(self.build()['status'],'NEED_FACTS')
        self.assertFalse((self.out/'Case.lean').exists())
        self.assertEqual(self.cli('audit',self.out,'--render')['claims'],0)
    def test_replay_and_tampering(self):
        self.build()
        self.assertTrue(self.cli('audit',self.out,'--render')['checked'])
        e=json.loads((self.out/'evidence.json').read_text())
        self.assertIn('CN.PIT.settlement',e['definitions']['caseMoney_amountRefund']['cn.pit.settlement'])
        self.assertEqual([x['number'] for x in e['references']['reason1']],[2,3])
        for f in ('draft.json','answer.md','mapping.md','evidence.json','lean.log','Claim.lean','report.pdf'):
            file=self.out/f
            b=file.read_bytes()
            try:
                file.write_bytes(b+b' ')
                self.assertIn(f,self.cli('audit',self.out,ok=False))
                self.assertIn(f,self.cli('pdf',self.out,'--out',self.p/'spoiled.pdf',ok=False))
                self.assertFalse((self.p/'spoiled.pdf').exists())
            finally:file.write_bytes(b)
    def test_new_topics(self):
        for text,mod in [('培训合格证','education'),('个人养老金','pension'),('大病医疗','medical'),
                         ('换房退税','repurchase'),('境外抵免','foreign_credit'),('讲课费','withholding')]:
            info=self.cli('triage',data=text)
            self.assertTrue(any(k.endswith('.'+mod) for k in info['focus']))
            self.assertTrue(any(k.endswith('.'+mod) for k in info['checks']))
    def test_bound_chart(self):
        self.d['diagram']={'type':'bars','title':'同项目比较','nodes':[['甲','年度','123元']]*3}
        self.d['refs']['diagram']=[1]
        self.assertIn('条形图',self.build(False))
if __name__=='__main__':unittest.main()
