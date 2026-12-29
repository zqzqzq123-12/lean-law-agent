"""Regression tests for natural wording, role triage and the two new rule records."""
from pathlib import Path
import sys, os, json, unittest, tempfile
sys.dont_write_bytecode=True
root=Path(os.environ.get('LEAN_LAW_SKILL',Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0,str(root/'scripts'))
import tax_case as t

class ExtensionChecks(unittest.TestCase):
    def test_car_alias(self):
        taxes={x['tax'] for x in t.triage('新能源乘用车不含增值税价40万元，车购税多少钱')['candidate_taxes']}
        self.assertIn('车辆购置税',taxes)
        self.assertNotIn('增值税',taxes)
        for q in ('新能源','车购税','乘用车'):
            self.assertEqual('cn.ind.vehicle',t.ll.search(q,'CN')['candidates'][0]['id'])
    def test_inbound_and_both_parties(self):
        res=t.triage('外国人在华工作，出售住房后又购买住房')
        self.assertTrue(res['cross_border_check'])
        self.assertTrue({'个人所得税','印花税','增值税','契税','土地增值税'}.issubset({r['tax'] for r in res['candidate_taxes']}))
        self.assertTrue({'cn.ind.crossborder','cn.ind.housing','cn.ind.property'}.issubset(res['reading_order']))
    def test_old_and_new(self):
        self.assertEqual('cn.pit.historical_balance',t.ll.search('历史汇算差额','CN')['candidates'][0]['id'])
        self.assertEqual('cn.pit.seafarer',t.ll.search('远洋船员','CN')['candidates'][0]['id'])
        with tempfile.TemporaryDirectory() as td:
            case=Path(td)/"Candidate.lean"
            case.write_text("""open CN.PIT.Seafarer
theorem caseHistoric : CN.PIT.HistoricalBalance.balance 2022 (some true) (some 12000) (some 22000) = some (-10000) := by decide
theorem caseUnknown : eligible 2023 none (some 220) = none := by decide
theorem caseRefusal : eligible 2023 (some .neither) (some 220) = some false := by decide
theorem caseReduced : included 2023 (some .international) (some 183) (some 9800) = some 4900 := by decide
""")
            x={'mode':'conditional','rules':{'cn.pit.historical_balance':'1','cn.pit.seafarer':'1'},'period':'2022 至 2023 年','proof_scope':'测试'}
            self.assertEqual('VERIFIED',t.verify(x,case,case.parent)['status'])
            x['period']='2024 年'
            with self.assertRaisesRegex(ValueError,'所属期'):t.verify(x,case,case.parent)
            x['rule_dates']={'cn.pit.historical_balance':['2022-01-01']}
            with self.assertRaisesRegex(ValueError,'日期'):t.verify(x,case,case.parent)
    def test_residence_cannot_fake_filing(self):
        with tempfile.TemporaryDirectory() as td:
            claim=Path(td)/'Claim.lean'
            claim.write_text("open CN.PIT\ntheorem caseWrong : residentStatus 2025 (some true) none true = some true := by decide")
            x={'mode':'conditional','rules':{'cn.pit.settlement':'1','cn.pit.residence':'1'},'period':'2025','proof_scope':'测试'}
            with self.assertRaisesRegex(ValueError,'尚未引用规则 cn.pit.settlement'):t.verify(x,claim,claim.parent)

if __name__=='__main__': unittest.main(verbosity=2)
