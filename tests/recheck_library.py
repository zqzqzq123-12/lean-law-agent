"""Recompile the reviewed distribution into scratch SQLite, without changing the working library."""
from pathlib import Path
import os, sys, tempfile, json
sys.dont_write_bytecode=True
root=Path(os.getenv("LEAN_LAW_SKILL",Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0,str(root/'scripts'))
import lean_law as ll
import theorems
def main():
    rows={(m['id'],m['version']):(m,src,digest) for m,src,digest,receipt in ll.stored_rules()}
    report=[]
    with tempfile.TemporaryDirectory() as tmp:
        os.environ['LEAN_LAW_DB']=str(Path(tmp)/'fresh.sqlite3')
        for family in ('pit','examples','individual'):
            for meta in sorted((root/'rules'/family).glob('*.json')):
                md=json.loads(meta.read_text())
                if 'tests' not in md:continue
                info=ll.store_rule(meta,meta.with_suffix('.lean'))
                key=info['id'],info['version']
                expected=rows[key]
                assert info['status']=='STORED' and info['digest']==expected[2]
                actual=ll.show_rule(*key,None)
                assert (actual['metadata'],actual['source'],actual['digest'])==expected
                report.append({k:v for k,v in info.items() if k!='db'})
        snapshot=theorems.snapshot()
        stats=theorems.build(Path(tmp)/'theorems.sqlite3',*snapshot)
        assert stats['integrity']=='ok' and stats['axiom_free']==stats['theorems']==sum(x['test_count'] for x in report)
        assert stats['modules']==len(report)
        print(json.dumps(dict(recompiled=report,summary={k:v for k,v in stats.items() if k!='index'}),ensure_ascii=False,indent=2))
if __name__=='__main__':main()
