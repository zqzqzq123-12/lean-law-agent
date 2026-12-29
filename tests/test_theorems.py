"""Use a private copy of the registered rules. No writes to the installed Skill."""
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest

SKILL = Path(os.environ.get("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
TOOL = SKILL / "scripts" / "theorems.py"


class TheoremIndex(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.source = Path(folder.name)/"local.sqlite3"
        self.index = self.source.with_name("theorems.sqlite3")
        self.tool = TOOL
        library = Path(os.getenv("LEAN_LAW_DB") or SKILL / "rules/local.sqlite3").expanduser()
        shutil.copyfile(library, self.source)

    def cli(self, *args, failure=False):
        result = subprocess.run([sys.executable, "-B", str(self.tool), *args],
                                env=dict(os.environ, LEAN_LAW_DB=str(self.source)),
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, int(failure), result.stderr + result.stdout)
        return json.loads(result.stdout)

    def test_law_links_and_validation(self):
        root = self.source.parent
        (root/"scripts").mkdir()
        (root/"rules").mkdir()
        self.tool = root/"scripts"/"theorems.py"
        for filename in ("scripts/lean_law.py", "scripts/theorems.py",
                         "rules/index.json", "rules/search-aliases.json"):
            shutil.copyfile(SKILL/filename,root/filename)
        mapping = root/"rules"/"theorem-laws.json"
        name = "CN.PIT.atThreshold"
        links = {name:[1,3], "CN.PIT.invalidDays":[]}
        mapping.write_text(json.dumps(links), encoding="utf-8")
        # The shipped database can be either the previous or the current catalog.
        if (SKILL/"rules"/"theorems.sqlite3").is_file():
            shutil.copyfile(SKILL/"rules"/"theorems.sqlite3",self.index)
        built = self.cli("build")
        self.assertEqual(built["schema_version"],2)
        self.assertEqual(built["theorem_laws"],2)
        self.assertEqual(built["law_coverage"],
                         {"direct":1,"engineering":1,"unmapped":built["theorems"]-2})
        detail = self.cli("show",name)
        self.assertEqual(detail["law_status"],"direct")
        self.assertEqual(detail["direct_laws"],detail["module_laws"][::2])
        self.assertEqual(detail["definition_locations"][0]["full_name"],"CN.PIT.residentStatus")
        self.assertEqual(self.cli("show","CN.PIT.invalidDays")["law_status"],"engineering")
        self.assertEqual(self.cli("show","CN.PIT.belowThreshold")["law_status"],"unmapped")
        self.assertEqual(self.cli("search","--law","实施条例")["total"],0)
        hits = self.cli("search","--law","第34号")
        self.assertEqual(hits["total"],1)
        self.assertEqual(hits["results"][0]["full_name"],name)
        saved = self.index.read_bytes()
        mapping.write_text(json.dumps({name:[2]}),encoding="utf-8")
        self.assertEqual(self.cli("stats",failure=True)["status"],"INDEX_STALE")
        for invalid in ({name:[0]}, {name:[4]}, {name:[True]}, {name:[1,1]},
                        {name:None}, {"Missing.name":[1]}, []):
            with self.subTest(mapping=invalid):
                mapping.write_text(json.dumps(invalid),encoding="utf-8")
                self.assertEqual(self.cli("build",failure=True)["status"],"INVALID_LAW_MAP")
                self.assertEqual(saved,self.index.read_bytes())

    def test_counts_sources_and_search(self):
        before = self.source.read_bytes()
        result = self.cli("build")
        self.assertEqual(result["integrity"], "ok")
        self.assertEqual(result["theorems"], result["axiom_free"])
        self.assertEqual(result["theorems"], sum(result["kinds"].values()))
        with closing(sqlite3.connect(self.source)) as db:
            records = {(k,v):(json.loads(m),s) for k,v,m,s in db.execute(
                "SELECT id,version,metadata,source FROM rules")}
        self.assertEqual(sum(len(m["tests"]) for m,_ in records.values()),result["theorems"])
        with closing(sqlite3.connect(self.index)) as db:
            for k,v,name,a,b,h,p in db.execute(
                    "SELECT module_id,version,full_name,line_start,line_end,statement,proof FROM theorems"):
                meta,source = records[(k,v)]
                self.assertIn(name,meta["tests"])
                fragment = "\n".join(source.splitlines()[a-1:b])
                self.assertIn(h,fragment)
                self.assertIn(p,fragment)
                self.assertTrue(fragment.startswith("theorem "+name.split(".")[-1]))
        hits = self.cli("search", "外籍雇员 90天", "--year", "2025", "--limit", "5")
        self.assertIn("CN.Individual.CrossBorder.atMostNinety",[h["full_name"] for h in hits["results"]])
        self.assertEqual(self.cli("search", "atMostNinety", "--year", "2018")["total"], 0)
        minor = self.cli("show","CN.Individual.Customs.minor")
        self.assertIn("age := some 17", minor["statement"])
        self.assertEqual(minor["proof"], "by decide")
        linked = self.cli("show","CN.Ind.Housing.linkedTaxBases")
        self.assertIn("let net := saleNet", linked["statement"])
        self.assertEqual(linked["proof"], "by decide")
        sale = self.cli("show","CN.Ind.Property.saleRelief")
        self.assertIn("let s := {f with action := .sell", sale["statement"])
        self.assertTrue(sale["proof"].startswith("by\n  dsimp"))
        self.assertTrue(minor["module_laws"])
        self.assertEqual(minor["legal_review"], "PENDING")
        self.assertEqual(before, self.source.read_bytes())

    def test_drift_and_incomplete_evidence(self):
        self.assertEqual(self.cli("stats", failure=True)["status"], "INDEX_STALE")
        self.cli("build")
        with closing(sqlite3.connect(self.source)) as db, db:
            db.execute("UPDATE rules SET receipt='{}' WHERE id='cn.pit.residence'")
        self.assertEqual(self.cli("search","183天",failure=True)["status"],"INDEX_STALE")
        self.cli("build")
        detail = self.cli("show","CN.PIT.atThreshold")
        self.assertFalse(detail["axiom_free"])
        self.assertIsNone(detail["receipt_line"])
        saved = self.index.read_bytes()
        with closing(sqlite3.connect(self.source)) as db, db:
            db.execute("UPDATE rules SET source='changed' WHERE id='cn.pit.residence'")
        self.assertEqual(self.cli("build",failure=True)["status"],"SOURCE_CHANGED")
        self.assertEqual(self.index.read_bytes(), saved)

    def test_version_ambiguity(self):
        self.cli("build")
        with closing(sqlite3.connect(self.source)) as db, db:
            m,src,rec = db.execute(
                "SELECT metadata,source,receipt FROM rules WHERE id='cn.pit.residence'").fetchone()
            import hashlib
            m = json.dumps(dict(json.loads(m), version="2"), ensure_ascii=False, sort_keys=True)
            sha = hashlib.sha256((m+"\n"+src).encode()).hexdigest()
            db.execute("INSERT INTO rules(id,version,metadata,source,digest,receipt) VALUES (?,?,?,?,?,?)",
                       ("cn.pit.residence","2",m,src,sha,rec))
        self.assertEqual(self.cli("stats",failure=True)["status"],"INDEX_STALE")
        self.cli("build")
        self.assertEqual(self.cli("show","CN.PIT.atThreshold",failure=True)["status"],"AMBIGUOUS")
        self.assertEqual(self.cli("show","CN.PIT.atThreshold","--version","2")["version"],"2")


if __name__ == "__main__":
    unittest.main()
