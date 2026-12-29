#!/usr/bin/env python3
"""Derived, read-only-on-query catalog of registered Lean theorems. No case inputs."""
import argparse
from datetime import date
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
import tempfile
import unicodedata

import lean_law as ll

VERSION = 2
DDL = """
PRAGMA foreign_keys=ON;
PRAGMA user_version=2;
CREATE TABLE catalog(schema_version INTEGER PRIMARY KEY, content_digest TEXT NOT NULL);
CREATE TABLE modules(
 module_id TEXT NOT NULL, version TEXT NOT NULL, digest TEXT NOT NULL, title TEXT NOT NULL,
 jurisdiction TEXT NOT NULL, effective_from TEXT NOT NULL, effective_to TEXT, checked_on TEXT NOT NULL,
 symbol TEXT NOT NULL, lean_version TEXT,
 PRIMARY KEY(module_id,version));
CREATE INDEX module_dates ON modules(effective_from,effective_to);
CREATE TABLE laws(
 law_id INTEGER PRIMARY KEY, article TEXT NOT NULL, url TEXT NOT NULL, UNIQUE(article,url));
CREATE TABLE module_laws(
 module_id TEXT NOT NULL, version TEXT NOT NULL, law_id INTEGER NOT NULL REFERENCES laws,
 law_no INTEGER NOT NULL CHECK(law_no>=1),
 PRIMARY KEY(module_id,version,law_no), FOREIGN KEY(module_id,version) REFERENCES modules);
CREATE INDEX cited_by ON module_laws(law_id);
CREATE TABLE module_terms(
 module_id TEXT NOT NULL, version TEXT NOT NULL, term TEXT NOT NULL,
 PRIMARY KEY(module_id,version,term), FOREIGN KEY(module_id,version) REFERENCES modules);
CREATE INDEX term_lookup ON module_terms(term);
CREATE TABLE theorems(
 module_id TEXT NOT NULL, version TEXT NOT NULL, full_name TEXT NOT NULL, label TEXT,
 kind TEXT NOT NULL CHECK(kind IN ('parameterized','assertion')),
 statement TEXT NOT NULL, proof TEXT NOT NULL, line_start INTEGER NOT NULL CHECK(line_start>0),
 line_end INTEGER NOT NULL CHECK(line_end>=line_start),
 axiom_free INTEGER NOT NULL CHECK(axiom_free IN (0,1)), receipt_line TEXT,
 law_status TEXT NOT NULL CHECK(law_status IN ('direct','engineering','unmapped')),
 CHECK(axiom_free=(receipt_line IS NOT NULL)),
 PRIMARY KEY(module_id,version,full_name), FOREIGN KEY(module_id,version) REFERENCES modules);
CREATE INDEX theorem_name ON theorems(full_name);
CREATE INDEX theorem_kind ON theorems(kind);
CREATE INDEX theorem_label ON theorems(label);
CREATE TABLE theorem_laws(
 module_id TEXT NOT NULL, version TEXT NOT NULL, full_name TEXT NOT NULL, law_no INTEGER NOT NULL,
 PRIMARY KEY(module_id,version,full_name,law_no),
 FOREIGN KEY(module_id,version,full_name) REFERENCES theorems,
 FOREIGN KEY(module_id,version,law_no) REFERENCES module_laws);
CREATE INDEX law_theorems ON theorem_laws(module_id,version,law_no);
CREATE VIEW direct_laws AS SELECT module_id,version,full_name,law_no,article,url
 FROM theorem_laws JOIN module_laws USING(module_id,version,law_no) JOIN laws USING(law_id);
"""


def digest(obj):
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def shipped_digests():
    # Bare labels from older releases must never leak onto a later version.
    out={}
    for loc in ("examples","pit","individual"):
        for file in sorted((ll.DB/loc).glob("*.json")):
            m=json.loads(file.read_text(encoding="utf-8"),object_pairs_hook=ll.unique)
            if "tests" in m and "annotations" not in m and file.with_suffix(".lean").is_file():
                sha=ll.rule_digest(json.dumps(m,ensure_ascii=False,sort_keys=True),file.with_suffix(".lean").read_text(encoding="utf-8"))
                for name in m["tests"]:
                    if name in out and out[name]!=sha:
                        raise ll.Stop("INVALID_LAW_MAP","同名声明存在多个发行版本，应逐版使用 annotations",name=name)
                    out[name]=sha
    return out

def law_mapping(rows, shipped):
    path = ll.DB / "theorem-laws.json"
    if not path.exists():
        return {}
    links = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=ll.unique)
    if not isinstance(links, dict):
        raise ll.Stop("INVALID_LAW_MAP", "法源映射须为定理全名到序号数组的对象")
    # A parallel LEAN_LAW_DB may contain only one module or a later version.
    # A different rule digest never silently inherits the shipped annotations.
    registered = {}
    present=set()
    for m,_,sha,_ in rows:
        for name in m['tests']:
            if shipped.get(name,sha)==sha: present.add(name)
    links={n:v for n,v in links.items() if n not in shipped or n in present}
    for m,_,sha,_ in rows:
        for name in m["tests"]:
            if shipped.get(name,sha)!=sha: continue
            if name in links and name in registered and registered[name] != m["law"]:
                raise ll.Stop("INVALID_LAW_MAP", "同名定理在不同模块或版本的法源顺序不一致", name=name)
            registered[name] = m["law"]
    for name, numbers in links.items():
        if name not in registered:
            raise ll.Stop("INVALID_LAW_MAP", "映射引用了未登记定理", name=name)
        if (not isinstance(numbers, list) or
                any(type(n) is not int or not 1 <= n <= len(registered[name]) for n in numbers)
                or len(set(numbers)) != len(numbers)):
            raise ll.Stop("INVALID_LAW_MAP", "法源序号须为不重复、从 1 起且不越界的整数", name=name)
    return {name:[shipped.get(name),nums] for name,nums in links.items()}


def snapshot():
    # stored_rules validates each metadata + Lean source digest against the source database.
    if not ll.library().is_file():
        raise ll.Stop("NO_LIBRARY", "找不到规则库")
    rows = sorted(ll.stored_rules(), key=lambda r: (r[0]["id"], r[0]["version"]))
    path = ll.DB / "theorem-labels.json"
    labels = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=ll.unique) if path.exists() else {}
    shipped = shipped_digests()
    links = law_mapping(rows,shipped)
    labels = {name:[shipped.get(name),label] for name,label in labels.items()}
    for meta,*_ in rows:
        ll.annotations(meta)
    fingerprint = digest([VERSION, [(d, receipt) for _, _, d, receipt in rows], ll.ALIASES, labels, links])
    return rows, labels, links, fingerprint


def masked(src):
    """Mask nested Lean comments and strings without changing source offsets."""
    out = list(src)
    i = depth = 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            out[i:i+2] = "  "
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            out[i:i+2] = "  "
            i += 2
        elif depth:
            if src[i] != "\n":
                out[i] = " "
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
            out[i:j] = " " * (j-i)
            i = j
        elif src[i] == '"':
            match = re.compile(r'"(?:[^"\\]|\\.)*"', re.S).match(src, i)
            if not match:
                raise ValueError("未闭合的 Lean 字符串")
            out[i:match.end()] = re.sub(r'[^\n]', 'x', match.group())
            i = match.end()
        else:
            i += 1
    if depth:
        raise ValueError("未闭合的 Lean 注释")
    return "".join(out)


def declarations(source, names):
    """Index the library's top-level declaration format, fail closed on unknown headers."""
    clean = masked(source)
    commands = list(re.finditer(r"(?m)^([^\s]+)[ \t]*([^\s]*)", clean))
    scopes, found = [], {}
    for pos, cmd in enumerate(commands):
        op, short = cmd.groups()
        if op in ("namespace", "section"):
            scopes.append(short if op == "namespace" else "")
        elif op == "end":
            scopes.pop()
        elif op == "theorem":
            full = ".".join(filter(None, scopes + [short]))
            if full not in names:
                continue
            start = cmd.start()
            stop = commands[pos+1].start() if pos+1 < len(commands) else len(clean)
            stop = start + len(clean[start:stop].rstrip())
            # Skip record updates { adult with age := ... } and other nested assignments.
            depth = bindings = 0
            for token in re.finditer(r"\b(?:let|have)\b|:=|[(){}\[\]⟨⟩]", clean[cmd.end():stop]):
                if token.group() in ("let", "have"):
                    if depth == 0:
                        bindings += 1
                elif token.group() == ":=":
                    if depth == 0 and bindings:
                        bindings -= 1
                    elif depth == 0:
                        split = cmd.end() + token.start()
                        break
                else:
                    depth += 1 if token.group() in "({[⟨" else -1
            else:
                raise ValueError("无法定位定理证明 " + full)
            header = clean[cmd.end():split].strip()
            if not header or full in found or not clean[split+2:stop].strip():
                raise ValueError("定理声明不完整或重名 " + full)
            # Syntactic classification only. No claim of universality or legal applicability.
            kind = "assertion" if header.startswith(":") and "∀" not in header else "parameterized"
            found[full] = (kind, source[cmd.end():split].strip(), source[split+2:stop].strip(),
                           source.count("\n", 0, start)+1, source.count("\n", 0, stop)+1)
    if set(names) != set(found):
        raise ValueError("未定位已登记的具名定理 " + str(sorted(set(names)-set(found))))
    return found


def add_module(db, row, labels, links):
    m, source, sha, receipt = row
    key = (m["id"], m["version"])
    links = {name:v for name,(revision,v) in links.items() if revision is None or sha==revision}
    labels = {name:v for name,(revision,v) in labels.items() if revision is None or sha==revision}
    for name,entry in ll.annotations(m).items():
        labels[name]=entry["label"]
        links[name]=entry["laws"]
    db.execute("INSERT INTO modules VALUES(?,?,?,?,?,?,?,?,?,?)",
               (*key, sha, m["title"], m["jurisdiction"], m["effective_from"], m["effective_to"],
                m["checked_on"], m["symbol"], receipt.get("lean")))
    for law_no, (article, url) in enumerate(m["law"], 1):
        db.execute("INSERT OR IGNORE INTO laws(article,url) VALUES(?,?)", (article,url))
        db.execute("""INSERT INTO module_laws
                      SELECT ?,?,law_id,? FROM laws WHERE article=? AND url=?""", (*key,law_no,article,url))
    terms = set(m["keywords"] + ll.ALIASES.get(key[0], []))
    db.executemany("INSERT INTO module_terms VALUES(?,?,?)", [(*key,t) for t in sorted(terms)])
    log = set(receipt.get("log", "").splitlines())
    for name, data in declarations(source, m["tests"]).items():
        line = "'%s' does not depend on any axioms" % name
        ok = name in receipt.get("checked_symbols", []) and line in log
        status = ("direct" if links.get(name) else "engineering" if name in links else "unmapped")
        db.execute("INSERT INTO theorems VALUES(?,?,?,?,?,?,?,?,?,?,?,?)",
                   (*key, name, labels.get(name), *data, int(ok), line if ok else None, status))
        db.executemany("INSERT INTO theorem_laws VALUES(?,?,?,?)",
                       [(*key,name,n) for n in links.get(name, [])])


def stats(db):
    out = dict(db.execute("SELECT schema_version,content_digest FROM catalog").fetchone())
    for table in ("modules","laws","module_laws","theorems","theorem_laws"):
        out[table] = db.execute("SELECT count(*) FROM " + table).fetchone()[0]
    out["law_coverage"] = dict(direct=0, engineering=0, unmapped=0)
    out["law_coverage"].update(db.execute("SELECT law_status,count(*) FROM theorems GROUP BY law_status"))
    if db.execute("""SELECT 1 FROM theorems t WHERE (law_status='direct') != EXISTS(
        SELECT 1 FROM theorem_laws l WHERE (l.module_id,l.version,l.full_name) =
        (t.module_id,t.version,t.full_name)) LIMIT 1""").fetchone():
        raise ll.Stop("INDEX_INVALID", "法源状态与定理关联不一致，请重新 build")
    out["kinds"] = dict(db.execute("SELECT kind,count(*) FROM theorems GROUP BY kind"))
    out["axiom_free"], out["labeled"] = db.execute(
        "SELECT count(receipt_line),count(label) FROM theorems").fetchone()
    if db.execute("PRAGMA integrity_check").fetchone()[0] != "ok" or db.execute("PRAGMA foreign_key_check").fetchone():
        raise ll.Stop("INDEX_INVALID", "索引完整性检查失败，请重新 build")
    return dict(out, integrity="ok", legal_review="PENDING")


def check_index_target(path):
    """Reject an unrelated file before any writes to the source database."""
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise ll.Stop("INVALID_INDEX_PATH", "定理索引必须是普通文件")
    if not path.exists():
        return
    try:
        with closing(sqlite3.connect(path.as_uri()+"?mode=ro",uri=True)) as old:
            tables = {row[0] for row in old.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            version = old.execute("PRAGMA user_version").fetchone()[0]
            legacy = {"catalog","modules","laws","module_laws","module_terms","theorems"}
            if (tables != {1:legacy, VERSION:legacy | {"theorem_laws"}}.get(version)
                    or not old.execute("SELECT 1 FROM catalog WHERE schema_version=?", (version,)).fetchone()):
                raise ll.Stop("INVALID_INDEX_PATH", "不会覆盖非定理索引文件")
    except sqlite3.Error as exc:
        raise ll.Stop("INVALID_INDEX_PATH", "无法读取现有定理索引，原文件保持不变") from exc


def build(path, rows, labels, links, fingerprint):
    check_index_target(path)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".theorems-", delete=False) as tmp:
        temp = Path(tmp.name)
    try:
        with closing(sqlite3.connect(temp)) as db, db:
            db.row_factory = sqlite3.Row
            db.executescript(DDL)
            db.execute("INSERT INTO catalog VALUES(?,?)", (VERSION, fingerprint))
            for row in rows:
                add_module(db, row, labels, links)
            result = stats(db)
            if result["theorems"] != sum(len(m["tests"]) for m, *_ in rows):
                raise ValueError("定理数量与登记数量不一致")
        if snapshot()[-1] != fingerprint:
            raise ll.Stop("INDEX_STALE", "构建期间规则库发生变化，请重新 build")
        os.replace(temp, path)
        return dict(result, status="BUILT", index=str(path))
    finally:
        temp.unlink(missing_ok=True)


def norm(s):
    return re.sub(r"\s+", "", unicodedata.normalize("NFKC", s or "").casefold())


def cn_num(n):
    if 100<=n<=999:
        h,r=divmod(n,100)
        bridge="零" if 0<r<10 else "一" if 10<=r<20 else ""
        return cn_num(h)+"百"+bridge+(cn_num(r) if r else "")
    if n<10:return "零一二三四五六七八九"[n]
    f,r=divmod(n,10)
    return (cn_num(f) if f>1 else "")+"十"+(cn_num(r) if r else "")

ARTICLES={cn_num(i):i for i in range(1,1000)}

def law_match(t,article,url):
    """Numbers in document IDs are independent of article numbers."""
    raw=norm(article).replace('《','').replace('》','')
    t=t.replace('《','').replace('》','').replace('个税法','个人所得税法')
    if not t:return False
    match=re.fullmatch(r'(.*?)第([1-9][0-9]{0,2}|[零一二三四五六七八九十百]+)条',t)
    # The implementing regulation contains the full statute name in its own title.
    if (match.group(1) if match else t).endswith('个人所得税法') and '个人所得税法实施条例' in raw:
        return False
    if not match:return t in raw or t in norm(url)
    title,target=match.groups()
    if title and title not in raw:return False
    num=int(target) if target.isdigit() else ARTICLES.get(target)
    if not num:return False
    for group in re.findall('第([零一二三四五六七八九十百、至0-9]+)条',raw):
        for part in group.split('、'):
            nums=[int(x) if x.isdigit() else ARTICLES.get(x) for x in part.split('至')]
            if len(nums)<=2 and all(nums) and nums[0]<=num<=nums[-1]:return True
    return False

def search(db, args):
    where, params = [], []
    for attr,col in (("module","module_id"),("version","version"),("kind","kind")):
        if getattr(args,attr):
            where.append(col+"=?")
            params.append(getattr(args,attr))
    if getattr(args,"on",None):
        where.append("effective_from<=? AND (effective_to IS NULL OR effective_to>=?)")
        params.extend([args.on,args.on])
    if args.year:
        where.append("effective_from<=? AND (effective_to IS NULL OR effective_to>=?)")
        params.extend([args.year+"-12-31",args.year+"-01-01"])
    sql = """SELECT module_id,version,full_name,label,kind,title,effective_from,effective_to,law_status,
             axiom_free,statement,line_start FROM theorems JOIN modules USING(module_id,version)"""
    if where:
        sql += " WHERE " + " AND ".join(where)
    words = {}
    for mid, ver, term in db.execute("SELECT * FROM module_terms"):
        words.setdefault((mid,ver),set()).add(norm(term))
    direct = {}
    for mid, ver, name, law_no, article, url in db.execute("SELECT * FROM direct_laws ORDER BY law_no"):
        direct.setdefault((mid, ver, name), []).append((law_no,article,url))
    law_query = [norm(t) for t in (args.law or "").split()]
    tokens = [norm(t) for t in " ".join(args.query).split()]
    hits = []
    for row in db.execute(sql, params):
        item = dict(row)
        key = (item["module_id"],item["version"])
        terms = words.get(key, ())
        citations = direct.get((*key,item["full_name"]), ())
        if law_query:
            matches = [dict(law_no=n,article=a,url=u) for n,a,u in citations
                       if all(law_match(t,a,u) for t in law_query)]
            if not matches:
                continue
            item["matched_laws"] = matches
        name = norm(item["full_name"])
        label = norm(item["label"])
        statement = item["statement"]
        score = 0
        for t in tokens:
            if t in (name,name.split(".")[-1]):
                score += 100
            elif t in name or t in label:
                score += 30
            elif t in norm(statement):
                score += 15
            elif any(t in norm(a) or t in norm(u) for _,a,u in citations):
                score += 12
            elif (t in norm(item["title"]) or t in item["module_id"] or
                  any(t in w or (len(w)>=2 and w in t) for w in terms)):
                score += 1
            else:
                break
            for num in re.findall(r"[0-9]+",t):
                if re.search(r"(?<!\d)"+num+r"(?!\d)", statement.replace("_","")):
                    score += 10
        else:
            item.pop("statement")
            if not item["label"]:
                item["preview"] = " ".join(statement.split())[:110]
            hits.append((-score,item))
    hits.sort(key=lambda h:(h[0],h[1]["module_id"],h[1]["version"],h[1]["line_start"]))
    return dict(status="CANDIDATES" if hits else "NO_MATCH", total=len(hits),
                results=[item for _,item in hits[:args.limit]], legal_review="PENDING",
                scope="多词交集，含模块关键词。--law 仅匹配定理直接法源。日期和年份仅筛选模块适用期。")


def definition_locations(source, full_name, statement, line_start):
    """Conservative source-level name matches, not an elaborated dependency graph."""
    namespace = full_name.rpartition(".")[0]
    header = masked(statement)
    clean = masked(source)
    commands = list(re.finditer(r"(?m)^([^\s]+)[ \t]*([^\s]*)", clean))
    scopes, result = [], []
    for pos, cmd in enumerate(commands):
        start = clean.count("\n",0,cmd.start())+1
        if start >= line_start:
            break
        op, short = cmd.groups()
        if op in ("namespace","section"):
            scopes.append(short if op == "namespace" else "")
        elif op == "end":
            scopes.pop()
        elif (op == "def" or (op,short) == ("private","def")) and ".".join(filter(None,scopes)) == namespace:
            if op == "private":
                private = re.match(r"[ \t]+(\w+)",clean[cmd.end():])
                if not private:
                    continue
                short = private.group(1)
            word = re.escape(short)
            if not re.search(r"(?<![.\w'])"+word+r"(?![\w'])", header):
                continue
            if re.search(r"\b(?:let|have)\s+"+word+r"\b|[(\[{][\w'\s]*\b"+word+r"\b[\w'\s]*:", header):
                continue
            stop = commands[pos+1].start() if pos+1 < len(commands) else len(clean)
            end = clean[:stop].rstrip().count("\n")+1
            result.append(dict(full_name=".".join(filter(None,[namespace,short])),line_start=start,line_end=end,
                               private=op=="private"))
    return result


def show(db, args, rows):
    found = list(db.execute("""SELECT * FROM theorems JOIN modules USING(module_id,version)
        WHERE full_name=? AND (? IS NULL OR module_id=?) AND (? IS NULL OR version=?)""",
        (args.name,args.module,args.module,args.version,args.version)))
    if not found:
        raise ll.Stop("NO_MATCH", "没有匹配的全限定定理名")
    if len(found)>1:
        raise ll.Stop("AMBIGUOUS", "请指定 --module 和 --version",
                      matches=[[r["module_id"],r["version"]] for r in found])
    result = dict(found[0])
    key = (result["module_id"],result["version"])
    module, source = next((m,s) for m,s,*_ in rows if (m["id"],m["version"]) == key)
    laws = [dict(r) for r in db.execute("""SELECT law_no,article,url FROM module_laws JOIN laws USING(law_id)
                                          WHERE module_id=? AND version=? ORDER BY law_no""",key)]
    direct = [dict(r) for r in db.execute("""SELECT law_no,article,url FROM direct_laws
        WHERE module_id=? AND version=? AND full_name=? ORDER BY law_no""",(*key,args.name))]
    locations = definition_locations(source,args.name,result["statement"],result["line_start"])
    return dict(result,status="FOUND",legal_review="PENDING",module_laws=laws,direct_laws=direct,
                law_scope={"direct":"按本版定理标注的直接法源，模块资料仅供参考",
                           "engineering":"工程断言，无单独法源",
                           "unmapped":"尚未标注定理法源"}[result["law_status"]],
                definition_locations=locations, definition_scope="原命题中同命名空间的显式名称匹配，仅供源码定位",
                source="rules.source",
                evidence_source="rules.receipt.checked_symbols + rules.receipt.log",
                context={k:module[k] for k in ("fields","result","mapping","boundary")})


def run(args):
    path = ll.library().with_name("theorems.sqlite3")
    if path.is_symlink() or (path.exists() and path.samefile(ll.library())):
        raise ll.Stop("INVALID_INDEX_PATH", "派生索引不得是符号链接或与原库相同")
    rows, labels, links, fingerprint = snapshot()
    if args.command == "build":
        return build(path, rows, labels, links, fingerprint)
    stale = ll.Stop("INDEX_STALE", "索引缺失或已过期，请运行 scripts/theorems.py build")
    if not path.is_file():
        raise stale
    with closing(sqlite3.connect(path.as_uri()+"?mode=ro",uri=True)) as db:
        db.row_factory = sqlite3.Row
        if db.execute("PRAGMA user_version").fetchone()[0] != VERSION or not db.execute(
                "SELECT 1 FROM catalog WHERE schema_version=? AND content_digest=?",
                (VERSION,fingerprint)).fetchone():
            raise stale
        if args.command=="stats":
            return dict(stats(db),status="OK",index=str(path))
        return show(db,args,rows) if args.command=="show" else search(db,args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    subs.add_parser("build")
    subs.add_parser("stats")
    s = subs.add_parser("search")
    s.add_argument("query", nargs="*")
    dates=s.add_mutually_exclusive_group()
    dates.add_argument("--year")
    dates.add_argument("--on",help="按 YYYY-MM-DD 筛选模块适用期，含首尾日")
    s.add_argument("--law", help="按直接法源标题、条文或网址片段筛选")
    s.add_argument("--limit", type=int, default=10)
    s.add_argument("--kind",choices=["parameterized","assertion"])
    detail = subs.add_parser("show")
    detail.add_argument("name")
    for p in (s,detail):
        p.add_argument("--module")
        p.add_argument("--version")
    args = parser.parse_args()
    if args.command == "search" and (args.limit < 1 or (args.year and not re.fullmatch("[0-9]{4}",args.year))):
        parser.error("年份需为 YYYY，结果条数需为正数")
    try:
        if getattr(args,"on",None) is not None:
            if date.fromisoformat(args.on).isoformat()!=args.on:
                raise ll.Stop("INVALID_DATE","日期须为 YYYY-MM-DD")
        print(json.dumps(run(args),ensure_ascii=False,indent=2))
        return 0
    except ll.Stop as exc:
        print(json.dumps(exc.data,ensure_ascii=False))
    except (OSError,sqlite3.Error,ValueError,KeyError,IndexError,TypeError) as exc:
        print(json.dumps(dict(status="INDEX_ERROR",detail=str(exc)), ensure_ascii=False))
    return 1


if __name__ == "__main__":
    sys.exit(main())
