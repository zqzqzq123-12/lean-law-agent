"""Question routing against the registered rule library, without running Lean."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(os.getenv('LEAN_LAW_SKILL', Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0, str(ROOT / 'scripts'))
import tax_case as tc


class TriageTests(unittest.TestCase):
    foreign_home = ['cn.pit.residence', 'cn.ind.foreign_home',
                    'cn.ind.overseas_scope', 'cn.ind.foreign_credit']

    def test_domestic_sale_with_foreign_payroll(self):
        for q in ('外籍在上海卖房，境外雇主付工资',
                  '境外支付的工资和转让北京自住房的收入怎么处理？'):
            with self.subTest(q=q):
                r = tc.triage(q)
                self.assertEqual(r['focus'][0], 'cn.ind.housing')
                self.assertIn('cn.ind.crossborder', r['focus'])
                self.assertIn('cn.pit.residence', r['focus'])
                self.assertTrue(set(self.foreign_home[1:]).isdisjoint(r['focus']))
                self.assertTrue({'cn.ind.property', 'cn.ind.vat'} <= set(r['reading_order']))
                self.assertTrue({'个人所得税', '增值税', '印花税'} <= {m['tax'] for m in r['candidate_taxes']})

    def test_foreign_counterparty_or_bank_is_not_location(self):
        for q in ('人在美国工作，卖掉北京的公寓，房款打到海外账户。',
                  '我出售坐落在上海的房子，买家在境外付款。',
                  '境外出售的是股票，国内才是卖房。'):
            with self.subTest(q=q):
                r = tc.triage(q)
                self.assertIn('cn.ind.housing', r['focus'])
                self.assertNotIn('cn.ind.foreign_home', r['checks'])
        self.assertNotIn('cn.ind.foreign_home', tc.triage('工资薪金中的境外住房补贴如何申报？')['focus'])

    def test_location_before_or_after_property(self):
        for q in ('我卖了在加拿大的房子，在中国需要补税吗？',
                  '住宅坐落在境外，我在境内签合同，税怎么算？',
                  '无住所个人出售 B 国公寓，境外已纳税款如何抵免？',
                  '转让海外的那套自住房，能否享受优惠？'):
            with self.subTest(q=q):
                r = tc.triage(q)
                self.assertTrue(r['cross_border_check'])
                self.assertEqual(r['focus'][:4], self.foreign_home)
                self.assertNotIn('cn.ind.housing', r['focus'])
                self.assertIn('个人所得税', [m['tax'] for m in r['candidate_taxes']])

    def test_distinct_transactions(self):
        r = tc.triage('在上海卖了一套房，又在日本出售公寓，两笔收入能合并吗？')
        self.assertTrue({'cn.ind.housing', 'cn.ind.foreign_home'} <= set(r['focus']))

    def test_amounts_and_years_are_not_topics(self):
        q = ('外籍员工于2023年度调到上海，居住满183天。境外还有一套公寓，'
             '后来卖了200万元，成本90万元，已在当地缴税8万元。'
             '公司按月代扣工资，另有专项附加扣除和个人养老金。出售海外公寓要补税吗？')
        r = tc.triage(q)
        self.assertEqual(r['focus'][:4], self.foreign_home)
        self.assertLessEqual(len(r['focus']), 6)
        self.assertTrue({'cn.ind.vehicle', 'cn.ind.business', 'cn.pit.medical',
                         'cn.pit.historical_balance'}.isdisjoint(r['focus']))
        self.assertIn('cn.ind.vehicle', r['reading_order'])
        self.assertNotIn('城市维护建设税', [m['tax'] for m in r['candidate_taxes']])
        pay = tc.triage('居民个人工资薪金12000元，已预扣预缴5000元，需要办理年度汇算吗？')
        self.assertTrue({'cn.pit.wage', 'cn.pit.settlement'} <= set(pay['focus']))
        self.assertTrue({'cn.ind.customs', 'cn.pit.pension', 'cn.ind.foreign_credit'}.isdisjoint(pay['focus']))

    def test_manual_selection_keeps_every_module(self):
        selected = self.foreign_home + ['cn.ind.housing', 'cn.ind.property', 'cn.pit.wage']
        self.assertEqual(tc.triage('境外雇主付工资', selected)['focus'], selected)


if __name__ == '__main__':
    unittest.main()
