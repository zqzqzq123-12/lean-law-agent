"""Checks for printable source summaries, statement links and legacy handling."""
import os,sys,copy,unittest,json,subprocess,tempfile
from pathlib import Path
SKILL=Path(os.getenv('LEAN_LAW_SKILL',Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0,str(SKILL/'scripts'))
import tax_case as t
import tax_evidence as e

class AuthorityTests(unittest.TestCase):
    def setUp(self):
        self.d=t.read(SKILL/'examples/cn-pit/brief.json')
        self.r=self.d['citations'][0]
    def test_law_and_analysis_required(self):
        t.validate(self.d)
        for k in ('kind','title','rule','application','url'):
            with self.subTest(k=k):
                b=copy.deepcopy(self.d)
                del b['citations'][0][k]
                with self.assertRaises(ValueError):t.validate(b)
    def test_reject_link_only_or_identical(self):
        for k,v in [('rule','请自行查阅网络公布的相关文件全文'),('application',self.r['rule']),('application','https://www.gov.cn/'),('url','file:///data'),('url','https://admin@example.org/law')]:
            d=copy.deepcopy(self.d)
            d['citations'][0][k]=v
            with self.assertRaises(ValueError):t.validate(d)
    def test_no_unconnected_authorities(self):
        b=copy.deepcopy(self.d)
        b.pop('refs')
        with self.assertRaises(ValueError):t.validate(b)
        self.d['citations'].append(copy.deepcopy(self.r))
        with self.assertRaisesRegex(ValueError,'重复'):t.validate(self.d)
    def test_no_fictitious_proofs(self):
        self.r['claims']=['caseMadeUp']
        with self.assertRaisesRegex(ValueError,'未通过核验'):e.validate_claims(self.d,{'definition_links':{}})
        with self.assertRaisesRegex(ValueError,'未通过核验'):e.validate_claims(self.d,{'definition_links':{'caseMadeUp':{}}})
    def test_no_old_style_new_case(self):
        self.d['citations']=[[r['title'],r['url'],r['rule']] for r in self.d['citations']]
        with self.assertRaisesRegex(ValueError,'本案适用'):t.validate(self.d)
        t.validate(self.d,legacy=True)
    def test_reference_contents(self):
        d=t.resolve_money(self.d)
        text=t.markdown(d,None)
        for r in d['citations']:
            for k in ('application','rule','url','title'):self.assertIn(r[k],text)
        self.assertEqual(e.sources(d)['reason1'][0]['rule'],d['citations'][1]['rule'])
    def test_triage_paths(self):
        for q,k in [('互联网平台接单','platform'),('新入职工资预扣','wage'),('换房退税后解除合同','repurchase_return'),('退税失败更正申报','correction')]:
            self.assertTrue(any(r.endswith('.'+k) for r in t.triage(q)['checks']))
if __name__=='__main__':unittest.main()
