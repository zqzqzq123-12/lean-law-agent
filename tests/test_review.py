"""Exercise date selection, source identity and amount-to-proof lookup in isolated databases."""
import hashlib
import contextlib
import io
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SKILL=Path(os.getenv("LEAN_LAW_SKILL",Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0,str(SKILL/"scripts"))
import lean_law as ll
import tax_case as tc
import tax_review as tr
import theorems

class ReviewTests(unittest.TestCase):
    def setUp(self):
        temp=tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.w=Path(temp.name)
        self.db=self.w/"local.sqlite3"
        shutil.copyfile(ll.library(),self.db)
        env=patch.dict(os.environ,LEAN_LAW_DB=str(self.db))
        env.start()
        self.addCleanup(env.stop)
        self.source=SKILL/"examples/cn-pit"
        self.dest=self.w/"packet"

    def new(self,key,annotate=True):
        old=ll.show_rule(key,"1",None)
        m=dict(old['metadata'],version="2")
        if annotate:
            m['annotations']={n:dict(label="版本二 "+n,laws=[1] if i==0 else [])
                              for i,n in enumerate(m["tests"])}
        return m,old["source"]

    def store(self,m,src):
        p=self.w/'new.json'
        p.write_text(json.dumps(m,ensure_ascii=False))
        p.with_suffix('.lean').write_text(src)
        return ll.store_rule(p,p.with_suffix('.lean'))

    def test_annual_and_daily(self):
        key='cn.pit.platform'
        by_id=tc.triage("",[key])
        for time,state in (([],'NEED_PERIOD'),(['2025'],'NEED_DATE'),(['2025-09-30'],'OUTSIDE'),
                           (['2025-10-01'],'MATCH'),(['2025-12-31','2025-12-31'],'MATCH')):
            r=tr.plan(by_id,time,[key])
            self.assertEqual(r['taxes'],['个人所得税'])
            self.assertEqual(r['modules'][0]['status'],state)
            self.assertTrue(r['modules'][0]['check'])
        with self.assertRaises(ValueError):tr.plan(tc.triage(''),['2025-02-29'],None)
        self.assertEqual(tr.plan(by_id,['2024'],['unlisted'])['modules'][0]['status'],'NO_RULE')
        self.assertEqual(tr.plan(tc.triage(''),[],[])['status'],'NO_MATCH')

    def test_multiple_periods(self):
        self.assertEqual(tr.covered_years("2023 年至 2025 年度"),["2023","2024","2025"])
        self.assertEqual(tr.covered_years("2023、2025 年度"),["2023","2025"])
        with self.assertRaisesRegex(ValueError,"颠倒"):tr.covered_years("2025—2023")
        self.assertEqual(tr.covered_years("2023-12-31"),["2023"])
        k='cn.pit.bonus'
        m,src=self.new(k)
        m.update(effective_from="2028-01-01",effective_to="2028-12-31")
        self.store(m,src)
        r=tr.plan(tc.triage("",[k]),["2027-12-31","2028-01-01"],[k])
        self.assertEqual(r["modules"][0]["status"],"SPLIT_PERIOD")
        d=dict(period="2027—2028",mode="conditional",rules={k:'1'})
        with self.assertRaisesRegex(ValueError,"冲突"):tr.check_versions(d)
        d["rule_dates"]={k:["2027-12-31"]}
        tr.check_versions(d)

    def test_overlap_and_pinned_replay(self):
        tc.publish(self.source,self.dest,False,True)
        k='cn.pit.family'
        m,src=self.new(k)
        self.store(m,src)
        d=tc.read(self.source/'brief.json')
        self.assertEqual(tr.plan(tc.triage("",[k]),["2025"],[k])['modules'][0]['status'],'AMBIGUOUS')
        with self.assertRaisesRegex(ValueError,'version_reasons'):tr.check_versions(d)
        d['version_reasons']={k:'版本一按原始条文确认，版本二仅为测试草稿。'}
        tr.check_versions(d)
        with contextlib.redirect_stdout(io.StringIO()) as capture:tc.audit(self.dest)
        self.assertTrue(json.loads(capture.getvalue())['checked'])

    def test_trace_and_tamper(self):
        tc.publish(self.source,self.dest,False,True)
        item=tr.trace(self.dest,"amountRefund")
        self.assertEqual(item["yuan"],"340")
        self.assertEqual(item["claim"],"caseMoney_amountRefund")
        self.assertIn('decision',item['mentions'])
        self.assertIn("cn.pit.family",item["modules"])
        self.assertTrue(item["references"])
        with self.assertRaisesRegex(ValueError,"未找到"):tr.trace(self.dest,"amountMissing")
        f=self.dest/'trace.json'
        body=tc.read(f)
        body["amounts"]["amountRefund"]["yuan"]="450"
        tc.write_json(f,body)
        with self.assertRaisesRegex(ValueError,'交付文件'):tr.trace(self.dest)
        p=self.dest/'manifest.json'
        data=tc.read(p)
        data['files'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
        tc.write_json(p,data)
        with self.assertRaisesRegex(ValueError,'不一致'):tr.trace(self.dest)

    def test_article_references(self):
        self.assertTrue(theorems.law_match('实施细则第109条','《实施细则》第七十五、八十至八十三、一百零九条',''))
        self.assertTrue(theorems.law_match('第110条','第一百一十条',''))
        self.assertFalse(theorems.law_match('第10条','第一百一十条',''))
        for title in ('税收征收管理法第63条','《税收征收管理法》第六十三条','第63条'):
            self.assertTrue(theorems.law_match(title,'《税收征收管理法》第六十三条第一款、第三十二条',''))
        article='《中华人民共和国个人所得税法实施条例》第三、四、六、十六至十八、二十至二十二、三十二条'
        for n in range(1,35):
            self.assertEqual(theorems.law_match(f'实施条例第{n}条',article,''),n in (3,4,6,16,17,18,20,21,22,32))
        self.assertFalse(theorems.law_match('个税法第三条',article,''))
        self.assertFalse(theorems.law_match('第34条','公告第34号第二条',''))

    def test_edition_sources_do_not_leak(self):
        m,src=self.new('cn.pit.residence')
        self.store(m,src)
        plain=dict(m,version='3')
        del plain['annotations']
        self.store(plain,src)
        t=[sys.executable,'-B',str(SKILL/'scripts/theorems.py')]
        subprocess.check_output(t+['build'])
        def show(version):
            return json.loads(subprocess.check_output(t+['show','CN.PIT.atThreshold','--version',version]))
        self.assertEqual(len(show("1")['direct_laws']),2)
        self.assertEqual(len(show("2")['direct_laws']),1)
        self.assertTrue(show("2")['label'].startswith("版本二"))
        self.assertFalse(show("3")['label'])
        self.assertEqual(show("3")['law_status'],'unmapped')
        def search(date):
            return json.loads(subprocess.check_output(t+['search','--law','税收征收管理法 第63条','--on',date]))
        self.assertEqual(search('2015-12-31')['total'],0)
        self.assertGreater(search('2016-01-01')['total'],0)

    def test_strict_annotations(self):
        m,src=self.new('cn.pit.residence')
        first=m["tests"][0]
        for bad in [[True],[0],[4],[1,1],None]:
            m["annotations"][first]["laws"]=bad
            with self.assertRaises(ll.Stop):self.store(m,src)
        del m["annotations"][first]
        with self.assertRaises(ll.Stop):self.store(m,src)
        self.assertEqual(list(ll.stored_rules(m['id'],'2')),[])

if __name__=='__main__':
    unittest.main()
