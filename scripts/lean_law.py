#!/usr/bin/env python3
"""Offline rule discovery and Lean proof runner. The calling agent handles natural language."""
import argparse
from decimal import Decimal
from datetime import date
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
DB = ROOT / "rules"
INDEX = json.loads((DB / "index.json").read_text(encoding="utf-8"))
MODULES = INDEX["modules"]
ALIASES = json.loads((DB / "search-aliases.json").read_text(encoding="utf-8"))
BY_ID = {rid: name for name, m in MODULES.items() for rid in m["rules"]}


class Stop(Exception):
    def __init__(self, status, detail, **fields):
        self.data = dict(status=status, detail=detail, **fields)


def require(test, msg):
    if not test:
        raise Stop("INVALID_INPUT", msg)


def unique(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, "重复字段 " + k)
        obj[k] = v
    return obj


def location(module, rule):
    lo, hi = rule["lines"]
    return module.get("upstream", INDEX["upstream"]) + module["source"] + "#L%d-L%d" % (lo, hi)


def library():
    return Path(os.environ.get("LEAN_LAW_DB") or DB / "local.sqlite3").expanduser().resolve()


def rule_digest(meta, source):
    return hashlib.sha256((meta + "\n" + source).encode()).hexdigest()


def stored_rules(rid=None, version=None):
    path = library()
    if not path.is_file():
        return
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as conn:
        sql = "SELECT id,version,metadata,source,digest,receipt FROM rules"
        args = ()
        if rid is not None:
            sql += " WHERE id=? AND version=?"
            args = (rid, version)
        for key, ver, meta, code, digest, receipt in conn.execute(sql, args):
            record = json.loads(meta)
            if (rule_digest(meta, code) != digest or key != record["id"] or ver != record["version"]):
                raise Stop("SOURCE_CHANGED", "入库内容与记录的摘要不一致")
            yield (record, code, digest, json.loads(receipt))


def annotations(m):
    """Optional version-bound Chinese descriptions and 1-based source references."""
    if "annotations" not in m:
        return {}
    rows=m["annotations"]
    require(isinstance(rows,dict) and set(rows)==set(m["tests"]),
            "annotations 需逐一标注本版所有具名定理")
    for name,entry in rows.items():
        require(isinstance(entry,dict) and set(entry)=={"label","laws"} and
                isinstance(entry["label"],str) and entry["label"].strip()
                and len(entry["label"])<=160 and not re.search(r"[\x00-\x1f]",entry["label"]),
                "请核对单行定理标签 "+name)
        ids=entry["laws"]
        require(isinstance(ids,list) and all(type(i) is int and 1<=i<=len(m["law"]) for i in ids)
                and len(ids)==len(set(ids)),"定理法源序号必须不重复、不越界 "+name)
    return rows


def store_rule(metadata, source):
    """Only for author-reviewed, self-contained local Lean modules. Never execute a search hit."""
    m = json.loads(Path(metadata).read_text(encoding="utf-8"), object_pairs_hook=unique)
    code = Path(source).read_text(encoding="utf-8")
    keys = set("id version jurisdiction title effective_from effective_to checked_on law keywords "
               "symbol fields result mapping boundary tests".split())
    valid = lambda s: isinstance(s, str) and bool(s.strip())
    require(isinstance(m, dict) and set(m) in (keys,keys | {"annotations"}), "规则元数据应与 Residence.json 字段一致，勿写入案情")
    for k in ("id","version","jurisdiction","title","symbol","result","boundary"):
        require(valid(m[k]), "缺少规则信息 " + k)
    for k in ("id","version","jurisdiction"):
        require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}",m[k]), "无效标识 " + k)
    require(m["id"] not in BY_ID, "禁止遮盖内置查询")
    require(isinstance(m["fields"],dict) and m["fields"] and all(valid(v) for v in m["fields"].values()),
            "需要输入字段、类型和单位")
    for k in ("keywords","mapping","tests"):
        require(isinstance(m[k],list) and m[k] and all(valid(v) for v in m[k]), "缺少 " + k)
    require(isinstance(m["law"],list) and m["law"], "缺少官方依据")
    for ref in m["law"]:
        require(isinstance(ref,list) and len(ref)==2 and all(valid(x) for x in ref)
                and urlsplit(ref[1]).scheme in ("http","https") and bool(urlsplit(ref[1]).hostname),
                "需提供法条和可追溯的原文网址")
    for k in ("checked_on","effective_from","effective_to"):
        if k == "effective_to" and m[k] is None:
            continue
        require(valid(m[k]) and date.fromisoformat(m[k]).isoformat() == m[k], "日期需为 YYYY-MM-DD")
    require(m["effective_to"] is None or m["effective_to"] >= m["effective_from"], "生效区间错误")
    names = [m["symbol"]] + m["tests"]
    require(len(set(names)) == len(names) >= 4, "至少提供三个不同的具名测试定理")
    require(all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*",n) for n in names), "Lean 名称无效")
    require(not re.search(r"(?m)^\s*(?:#|import\b|set_option\b)|\b(?:sorry|admit|axiom|native_decide|unsafe|"
                          r"run_cmd|initialize|builtin_initialize|macro|elab|syntax|extern|implemented_by)\b", code),
            "仅接受经审阅的独立纯 Lean 规则，不允许命令、外部导入或占位证明")
    for name in m["tests"]:
        require(re.search(r"(?m)^\s*theorem\s+"+re.escape(name.split(".")[-1])+r"\b",code),
                "未找到具名测试 " + name)
    annotations(m)
    meta = json.dumps(m, ensure_ascii=False, sort_keys=True)
    digest = rule_digest(meta, code)
    info = dict(id=m["id"],version=m["version"],digest=digest,db=str(library()),
                legal_review="PENDING",test_count=len(m["tests"]))
    binary = lean_binary()
    with tempfile.TemporaryDirectory(prefix="lean-rule-") as tmp:
        lean = run(binary,tmp,"version","--version")
        require(lean.startswith("Lean (version 4."), "需要 Lean 4")
        audit = "\n".join("#print axioms "+name for name in names)
        (Path(tmp)/"Rule.lean").write_text(code + "\n" + audit + "\n", encoding="utf-8")
        log = run(binary,tmp,"validate","Rule.lean")
        for name in names:
            if ("'"+name+"' does not depend on any axioms") not in log.splitlines():
                raise Stop("LEAN_ERROR","入库检查未通过无公理依赖要求",symbol=name,log=log[:1500])
    receipt = json.dumps(dict(lean=lean,log=log,checked_symbols=names),ensure_ascii=False)
    with closing(sqlite3.connect(library())) as db, db:
        db.execute("CREATE TABLE IF NOT EXISTS rules (id TEXT,version TEXT,metadata TEXT NOT NULL,"
                   "source TEXT NOT NULL,digest TEXT NOT NULL,receipt TEXT NOT NULL,"
                   "stored_at TEXT DEFAULT CURRENT_TIMESTAMP,PRIMARY KEY(id,version))")
        existing = db.execute("SELECT digest FROM rules WHERE id=? AND version=?",(m["id"],m["version"])).fetchone()
        if existing:
            if existing[0] != digest:
                raise Stop("VERSION_CONFLICT","已有同一编号及版本，复核后换新版本，禁止覆盖")
            return dict(status="UNCHANGED",**info)
        db.execute("INSERT INTO rules (id,version,metadata,source,digest,receipt) VALUES (?,?,?,?,?,?)",
                   (m["id"],m["version"],meta,code,digest,receipt))
    return dict(status="STORED",**info)


def show_rule(rid, version, out):
    matches = list(stored_rules(rid,version))
    if not matches:
        raise Stop("NO_MATCH","没有此编号和版本的本地规则")
    meta, source, digest, receipt = matches[0]
    result = dict(status="FOUND",metadata=meta,source=source,digest=digest,
                  legal_review="PENDING",receipt=receipt)
    if out:
        try:
            with Path(out).open("x",encoding="utf-8") as f:
                f.write(source)
        except FileExistsError:
            raise Stop("OUTPUT_EXISTS","目标文件已存在")
        result["file"] = str(Path(out).resolve())
    return result


def search(query, jurisdiction=None):
    def norm(text):
        return re.sub(r"\s+", "", text.casefold())

    q = norm(query)
    if not jurisdiction:
        if "中国" in q or "大陆" in q or "人民币" in q or "cn." in q:
            jurisdiction = "CN"
        elif "奥地利" in q or "austria" in q:
            jurisdiction = "AT"
    rows = []
    for rid, key in BY_ID.items():
        m = MODULES[key]
        if jurisdiction and m["jurisdiction"] != jurisdiction:
            continue
        spec = m["rules"][rid]
        score = sum(1 for word in m["keywords"] if norm(word) in q)
        score += sum(2 for word in spec["keywords"] + [rid] if norm(word) in q)
        if score or not q:
            rows.append((score, dict(id=rid, origin="bundled", jurisdiction=m["jurisdiction"], years=m["years"],
                                     title=spec["title"], symbol=spec["fn"],
                                     file=m["source"], lines=spec["lines"], fields=m["fields"],
                                     boundary=m["boundary"], law=spec["law"])))
    for m, _, digest, _ in stored_rules():
        if jurisdiction and m["jurisdiction"] != jurisdiction:
            continue
        words = ALIASES.get(m["id"], [])+m["keywords"]+[m["title"],m["symbol"],m["id"]]+[x[0] for x in m["law"]]
        score = sum(12 if norm(word)==q else 2 + min(4,len(norm(word))//3) for word in set(words) if norm(word) in q)
        if score or not q:
            hit = {k:v for k,v in m.items() if k not in ("keywords","tests","mapping","annotations")}
            rows.append((score,dict(hit,origin="local",digest=digest,legal_review="PENDING")))
    return dict(status="CANDIDATES" if rows else "NO_MATCH",
                scope="本地规则按编号与版本读取，逐项核查法域、期间和例外。中国自然人涉税用 tax_case.py。基础 check 命令单独支持下列场景。"+INDEX["scope"],
                candidates=[r for _, r in sorted(rows, key=lambda a: -a[0])])


def prepare(data):
    require(type(data) is dict, "输入必须是 JSON 对象")
    keys = {"jurisdiction", "year", "facts", "queries"}
    require(not set(data) - keys, "存在未识别的顶层字段，请重新核对输入")
    missing = [k for k in sorted(keys) if data.get(k) is None]
    if missing:
        raise Stop("NEED_FACTS", "缺少必要信息", fields=missing)
    ids, facts = data["queries"], data["facts"]
    require(type(ids) is list and ids and all(type(i) is str for i in ids), "queries 需要非空规则编号列表")
    if any(i not in BY_ID for i in ids):
        raise Stop("OUT_OF_SCOPE", "没有匹配的已登记规则")
    require(len(set(ids)) == len(ids), "queries 不应有重复项")
    require(len({BY_ID[i] for i in ids}) == 1, "不同领域请拆分为独立问题")
    group = BY_ID[ids[0]]
    module = MODULES[group]
    if (data["jurisdiction"] != module["jurisdiction"] or type(data["year"]) is not int
            or data["year"] not in module["years"]):
        raise Stop("OUT_OF_SCOPE", "规则与法域或年份不符。" + INDEX["scope"])
    require(type(facts) is dict, "facts 需要对象")
    if set(facts) - set(module["fields"]):
        raise Stop("OUT_OF_SCOPE", "发现模型不识别的事实字段，先确认这些条件能否忽略。")
    for key in ("resident", "salary_only"):
        if facts.get(key) is not None and facts[key] is not True:
            raise Stop("OUT_OF_SCOPE", "当前规则要求 " + module["fields"][key])
    missing = {k: v for k, v in module["fields"].items() if facts.get(k) is None}
    if missing:
        raise Stop("NEED_FACTS", "不能默认缺失条件", fields=missing)
    if group == "tax":
        raw = facts["taxable_eur"]
        require(type(raw) is str and re.fullmatch(r"(?:0|[1-9][0-9]{0,14})(?:\.[0-9]{1,2})?", raw),
                "taxable_eur 应为非负欧元字符串，最多 15 位整数和 2 位小数")
        args = "tarif2026 " + str(int(Decimal(raw) * 100))
    elif group == "cn_taxable":
        args = str(fen(facts["taxable_cny"]))
    elif group == "cn_salary":
        wage = fen(facts["salary_cny"])
        extra = fen(facts["additional_deductions_cny"])
        # Already-confirmed non-basic deductions are aggregated once, never inferred.
        args = ("(comprehensiveTaxableIncomeFen "
                f"⟨{wage}, 0, 0, 0⟩ 0 ⟨[], [], 0, false, 0, 0, .none, 0, false, 0, 0⟩ {extra})")
    elif group == "election":
        age = facts["age_on_election_day"]
        citizen, blocked = facts["citizen_on_record_date"], facts["excluded_on_record_date"]
        require(type(age) is int and 0 <= age <= 150, "投票日周岁需为 0 至 150 的整数，请核对")
        require(type(citizen) is bool and type(blocked) is bool, "两项基准日事实均需显式布尔值")
        args = ("{ staatsbuergerAmStichtag := %s, alterAmWahltag := %s, ausgeschlossen := %s }"
                % (str(citizen).lower(), age, str(blocked).lower()))
    else:
        raise Stop("OUT_OF_SCOPE", "缺少输入转换器")
    path = DB / module["source"]
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != module["sha256"]:
        raise Stop("SOURCE_CHANGED", "源文件与审核快照不一致，停止执行并复核版本")
    expressions = [module["rules"][i]["fn"] + " " + args for i in ids]
    return module, raw.decode("utf-8"), expressions, args


def fen(raw):
    require(type(raw) is str and re.fullmatch(r"(?:0|[1-9][0-9]{0,14})(?:\.[0-9]{1,2})?", raw),
            "人民币金额须为非负元字符串，整数不超过 15 位，最多两位小数，不接受浮点近似")
    return int(Decimal(raw) * 100)


def cny(amount_fen):
    return f"{amount_fen // 100:,}.{amount_fen % 100:02d} 元"


def cn_explanation(data):
    facts = data["facts"]
    if "taxable_cny" in facts:
        base = fen(facts["taxable_cny"])
        line = "已知扣除后的全年应纳税所得额为 " + cny(base) + "，不再减除 60,000 元。"
    else:
        gross, extra = fen(facts["salary_cny"]), fen(facts["additional_deductions_cny"])
        base = max(0, gross - 6000000 - extra)
        if gross < 6000000 + extra:
            line = "收入低于可扣除额，全年应纳税所得额按 0 元计算。"
        else:
            deduction = " − " + cny(extra) if extra else ""
            line = f"全年应纳税所得额为 {cny(gross)} − 60,000 元{deduction} = {cny(base)}。"
    for limit, pct, offset in [(36000,3,0),(144000,10,2520),(300000,20,16920),
                               (420000,25,31920),(660000,30,52920),(960000,35,85920),
                               (None,45,181920)]:
        if limit is None or base <= limit * 100:
            break
    tax, rem = divmod(base * pct - offset * 10000, 100)
    if rem:
        raise Stop("OUT_OF_SCOPE", "此金额产生不足一分的税额。上游模型会截尾，尚未核对申报舍入规则，暂停出具金额。")
    return dict(base_fen=base, tax_fen=tax, rate_pct=pct, offset_yuan=offset,
                calculation=line + f"\n\n{cny(base)} × {pct}% − {offset:,} 元 = {cny(tax)}。")


def lean_binary():
    override = os.environ.get("LEAN_LAW_BIN")
    if override:
        candidates = [Path(override).expanduser()]
    else:
        cfg = ROOT / "local-lean.txt"
        candidates = [Path(cfg.read_text().strip()).expanduser()] if cfg.exists() else []
        if shutil.which("lean"):
            candidates.append(Path(shutil.which("lean")))
    for c in candidates:
        if c.is_absolute() and c.is_file() and os.access(str(c), os.X_OK):
            return str(c)
    raise Stop("LEAN_UNAVAILABLE", "没有可执行的 Lean 4。可将 LEAN_LAW_BIN 指向可信的 lean 绝对路径。")


def run(binary, folder, stage, *args):
    env = dict(os.environ)
    # Lean runs in temporary case folders, outside elan's project discovery.
    pin = ROOT / "lean-toolchain"
    if pin.is_file():
        env.setdefault("ELAN_TOOLCHAIN", pin.read_text(encoding="utf-8").strip())
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(k, None)
    try:
        p = subprocess.run([binary, *args], cwd=folder, env=env, capture_output=True,
                           text=True, timeout=45, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        raise Stop("LEAN_TIMEOUT", "Lean 超时", stage=stage)
    log = p.stdout + p.stderr
    if p.returncode or "warning:" in log or "error:" in log:
        raise Stop("LEAN_ERROR", log[-1800:], stage=stage, exit_code=p.returncode)
    return log.strip()


def describe(rule, value):
    unit = rule["unit"]
    if unit == "Bool":
        require(value in ("true", "false"), "Lean 应返回布尔值")
        return value == "true"
    require(value.isdecimal(), "Lean 应返回非负整数")
    if unit == "CNY_FEN":
        return cny(int(value))
    if unit == "EUR/10000":
        whole, frac = divmod(int(value), 10000)
        return f"{whole}.{frac:04d} EUR"
    require(unit == "EUR", "单位不在登记表")
    return value + " EUR"


def markdown(report, saved=False):
    status = report["status"]
    if status != "VERIFIED":
        if status == "NEED_FACTS":
            fields = report["fields"]
            hints = list(fields.values()) if isinstance(fields, dict) else [
                {"year":"适用年份", "jurisdiction":"法域", "facts":"关键事实", "queries":"需要判断的问题"}[f]
                for f in fields]
            return "**还需补充信息**\n\n" + "\n".join("- " + x for x in hints) + "\n\n尚未验证，不能推定缺失条件。\n"
        if status == "OUT_OF_SCOPE":
            return "**超出当前模型范围**\n\n" + report["detail"] + "\n\n未作法律判断。\n"
        return "**本次未完成验证**\n\n" + status + "。请核查输入、工具链或证明日志，不能据此判断主张不成立。\n"
    data = report["inputs"]
    f, rows = data["facts"], report["results"]
    year = data["year"]
    if data["jurisdiction"] == "CN":
        title = f"中国大陆 · {year} 年居民个人综合所得"
        conclusion = "减免前年度税额为 **" + rows[0]["answer"] + "**。"
        if "salary_cny" in f:
            facts = (f"全年仅有普通工资薪金 {cny(fen(f['salary_cny']))}，"
                     f"除基本减除费用外，已确认可扣除 {cny(fen(f['additional_deductions_cny']))}。")
        else:
            facts = f"全年应纳税所得额为 {cny(fen(f['taxable_cny']))}，已完成各项扣除。"
        reason = report["calculation"]["calculation"]
        verify = "速算法与逐档累加法给出的金额一致。"
    elif "taxable_eur" in f:
        title = f"奥地利 · {year} 年普通分档税额"
        conclusion = "。".join(row["title"] + "为 **" + row["answer"].replace("EUR", "欧元") + "**" for row in rows) + "。"
        facts = f"年度应税所得 {f['taxable_eur']} 欧元，按普通税率计算。"
        base = int(Decimal(f["taxable_eur"]) * 100)
        steps, due, last = [], 0, 0
        for top, rate in [(13539,0),(21992,20),(36458,30),(70365,40),(104859,48),(1000000,50),(None,55)]:
            part = min(base, top * 100 if top else base) - last
            if part > 0 and rate:
                steps.append(f"{Decimal(part)/100:,} × {rate}%")
                due += part * rate
            last += part
            if last == base:
                break
        reason = "前 13,539 欧元税率为 0%。"
        if steps:
            reason += "其余部分分档计算，" + " + ".join(steps) + f" = {Decimal(due)/10000:,} 欧元。"
        if "tax.rounded" in data["queries"]:
            reason += "模型在 0.50 欧元处进位。"
        for row in rows:
            expected = due if row["id"] == "tax.exact" else (due+5000)//10000
            if int(row["lean_value"]) != expected:
                raise Stop("CROSSCHECK_FAILED","展示算式与 Lean 结果不一致")
        verify = "已检查各项金额及单位。"
    else:
        title = f"奥地利 · {year} 年国民议会选举模型"
        conclusion = "。".join(("投票" if row["id"]=="election.vote" else "参选") +
                                ("**符合**已建模条件" if row["answer"] else "**不符合**已建模条件")
                                for row in rows) + "。"
        age = f["age_on_election_day"]
        facts = ("基准日" + ("具有" if f["citizen_on_record_date"] else "不具有") + "奥地利国籍，"
                 + ("已" if f["excluded_on_record_date"] else "未") + "被剥夺选举权，投票日满 " + str(age) + " 周岁。")
        reason = "投票需同时满足基准日国籍、未被剥夺选举权、投票日满 16 周岁。"
        if "election.stand" in data["queries"]:
            reason += "参选还要求投票日满 18 周岁。"
        verify = "已检查上述条件的布尔结果。"
    law = dict(pair for row in rows for pair in row["basis"])
    refs = " · ".join(f"[{label}]({url})" for label,url in law.items())
    code = " · ".join(f"[{row['id']}]({row['source']})" for row in rows)
    version = report["lean"].split(",")[0].replace("Lean (version ", "Lean ")
    trace = ("[本次命题](Case.lean) · [日志](lean.log) · [结构化结果](result.json)" if saved else "")
    parts = [f"# {title}","## 结论",conclusion,"## 事实与推导",facts,reason,"## 法律依据",refs,
             f"规则源码见 {code}。","## 验证结果与证明文件", f"{version} 验证通过。{verify}",
             report["limits"],"证明只适用于所列输入及形式模型。法条适用性、事实和规则译法仍需复核。",trace]
    return "\n\n".join(p for p in parts if p) + "\n"


def save(folder, probe, proof, data, report, log):
    summary = markdown(report, saved=True)
    dest = Path(folder).expanduser().resolve()
    try:
        dest.mkdir(parents=True, exist_ok=False, mode=0o700)
    except FileExistsError:
        raise Stop("OUTPUT_EXISTS", "输出目录已存在。请换用新的目录，避免覆盖其他案件。")
    files = {"answer.md": summary, "Evaluate.lean": probe, "Case.lean": proof, "lean.log": log,
             "input.json": json.dumps(data, ensure_ascii=False, indent=2) + "\n",
             "result.json": json.dumps(report, ensure_ascii=False, indent=2) + "\n",
             "LICENSE": (DB / "LICENSE").read_text(encoding="utf-8")}
    if data["jurisdiction"] == "CN":
        for label in ("NOTICE", "LICENSE"):
            files[label] = (DB / "CnLaw" / label).read_text(encoding="utf-8")
    for name, text in files.items():
        (dest / name).write_text(text, encoding="utf-8")
    return str(dest)


def check(data, out=None):
    m, original, expressions, args = prepare(data)
    ids = data["queries"]
    cn = data["jurisdiction"] == "CN"
    explanation = cn_explanation(data) if cn else None
    credit = ("lean-cn-law © 2026 Lean CN Law Community, Apache-2.0." if cn else
              "Austrian Law in Lean 4 (Harald Schilly and contributors), Apache-2.0. "
              "RIS https://www.ris.bka.gv.at/ (CC BY 4.0), BMF Findok (CC0).")
    attribution = ("-- Upstream: " + m.get("upstream", INDEX["upstream"]) + m["source"] +
                   "\n-- " + credit + "\n-- Upstream source follows. Local case appended below.\n")
    ns = m.get("namespace", m["source"][:-5].replace("/", "."))
    common = attribution + original + "\n-- Generated case, separate from upstream rules\nopen " + ns + "\n\n"
    probe = common + "".join("#eval " + term + "\n" for term in expressions)
    binary = lean_binary()
    with tempfile.TemporaryDirectory(prefix="law-lean-") as tmp:
        version = run(binary, tmp, "version", "--version")
        if not version.startswith("Lean (version 4."):
            raise Stop("LEAN_UNAVAILABLE", "需要 Lean 4")
        (Path(tmp) / "Evaluate.lean").write_text(probe, encoding="utf-8")
        evaluation = run(binary, tmp, "evaluate", "Evaluate.lean")
        vals = evaluation.splitlines()
        require(len(vals) == len(expressions), "Lean 返回结果数量异常")
        proof, results = common, []
        for ix, (rid, expr, value) in enumerate(zip(ids, expressions, vals), 1):
            rule = m["rules"][rid]
            display = describe(rule, value)
            theorem = "caseResult" + str(ix)
            statement = f"theorem {theorem} : {expr} = {value} := by decide"
            if cn:
                if str(explanation["tax_fen"]) != value:
                    raise Stop("CROSSCHECK_FAILED", "独立核算与 Lean 结果不同，停止输出税额")
                tax_base = (f"{args} = {explanation['base_fen']} ∧\n    "
                            if rid == "cn.salary" else "")
                statement = (f"theorem {theorem} : {tax_base}{expr} = {value} ∧\n"
                             f"    comprehensiveTaxBracketSumFen {args} = {value} := by decide")
            proof += statement + "\n#print axioms " + theorem + "\n"
            results.append(dict(id=rid, title=rule["title"], answer=display,
                                lean_value=value, unit=rule["unit"], proposition=statement,
                                basis=rule["law"], source=location(m, rule)))
        (Path(tmp) / "Case.lean").write_text(proof, encoding="utf-8")
        checklog = run(binary, tmp, "prove", "Case.lean")
        for i in range(1, len(ids) + 1):
            if f"'caseResult{i}' does not depend on any axioms" not in checklog.splitlines():
                raise Stop("LEAN_ERROR", "内置实例要求每项等式都无公理依赖，未通过检查", log=checklog[:900])
    report = dict(status="VERIFIED", inputs=data, snapshot=m["snapshot"], rule_sha256=m["sha256"],
                  lean=version, results=results, limits=m["boundary"], axioms=checklog,
                  case_sha256=hashlib.sha256(proof.encode()).hexdigest())
    if cn:
        report["calculation"] = explanation
    if out:
        log = f"{version}\nlean Evaluate.lean (exit 0)\n{evaluation}\nlean Case.lean (exit 0)\n{checklog}\n"
        report["evidence"] = save(out, probe, proof, data, report, log)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    lookup = modes.add_parser("search")
    lookup.add_argument("query", nargs="?", default="")
    lookup.add_argument("--jurisdiction", type=str.upper)
    add = modes.add_parser("store", help="validate and append a trusted local rule")
    add.add_argument("metadata")
    add.add_argument("source")
    show = modes.add_parser("show", help="read a stored rule without executing it")
    show.add_argument("id")
    show.add_argument("version")
    show.add_argument("--out", help="write source to a new .lean file")
    verify = modes.add_parser("check")
    verify.add_argument("--out", help="new private evidence directory, default temporary only")
    verify.add_argument("--markdown", action="store_true", help="print a Chinese answer instead of JSON")
    args = parser.parse_args()
    try:
        if args.mode == "search":
            result = search(args.query, args.jurisdiction)
        elif args.mode == "store":
            result = store_rule(args.metadata,args.source)
        elif args.mode == "show":
            result = show_rule(args.id,args.version,args.out)
        else:
            request = sys.stdin.read(8193)
            require(len(request) <= 8192, "输入过长。只传递最少的结构化事实。")
            result = check(json.loads(request, object_pairs_hook=unique), args.out)
            result["answer_markdown"] = markdown(result)
        code = 0
    except Stop as e:
        result = e.data
        code = 2 if result["status"] in ("NEED_FACTS", "OUT_OF_SCOPE", "INVALID_INPUT") else 3
    except (OSError, ValueError, RecursionError, sqlite3.Error) as e:
        result, code = dict(status="ERROR", detail=str(e)[:500]), 3
    if getattr(args, "markdown", False):
        print(result.get("answer_markdown") or markdown(result))
    else:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    return code


if __name__ == "__main__":
    sys.exit(main())
