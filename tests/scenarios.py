"""Run CN tax counterfactuals from a read-only, pinned SQLite rule snapshot.

The period/input/output convention follows OpenFisca's public test format:
https://openfisca.org/doc/coding-the-legislation/writing_yaml_tests.html
Use --json for an audit record. Amounts are integer fen. Null means unknown.
Only the literal constructors below can emit Lean. Titles, ids and URLs never do.
"""
import argparse
from datetime import date
import json
import os
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SKILL = Path(os.environ.get("LEAN_LAW_SKILL", ROOT.parent)).resolve()
sys.path.insert(0, str(SKILL / "scripts"))
import lean_law as ll

# Function, rule id, trusted release snapshot, output unit and exact input schema.
ADAPTERS = {
    "居民个人": ("cn.pit.residence", "examples/Residence", "是否", "有住所 境内完整天数 年度结束"),
    "个人养老金补扣": ("cn.pit.pension", "pit/Pension", "分", "先行地区 实缴分 有凭证 已扣分"),
    "新能源乘用车购置税": ("cn.ind.vehicle", "individual/Vehicle", "分", "不含税计税价格分"),
    "共有换房退税": ("cn.ind.repurchase", "individual/Repurchase", "分", "旧房总价分 新房总价分 本人已缴分 原产权百分比 新产权百分比"),
    "平台本月预扣": ("cn.pit.platform", "pit/Platform", "分", "上月收入分 本月收入分"),
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def fields(obj, names):
    require(isinstance(obj, dict) and set(obj) == set(names.split()), "字段应为 " + names)


def nat(x, least=0, limit=10**16):
    require(type(x) is int and least <= x <= limit, f"须为 {least} 至 {limit} 的整数")
    return str(x)


def boolean(x):
    require(type(x) is bool, "须为布尔值")
    return "true" if x else "false"


def opt(x, encode):
    return "none" if x is None else "(some " + encode(x) + ")"


def expression(key, when, data):
    """Closed adapters. No expression, symbol, number or comment comes from raw text."""
    schema = ADAPTERS[key][3]
    fields(data, schema)
    args = [data[k] for k in schema.split()]
    if key == "居民个人":
        home, days, closed = args
        return (f"CN.PIT.residentStatus {when.year} {opt(home,boolean)} "
                f"{opt(days,lambda n:nat(n,0,366))} {boolean(closed)}")
    if key == "个人养老金补扣":
        pilot, amount, voucher, used = args
        return (f"CN.PIT.Pension.assess {when:%Y%m%d} {opt(pilot,boolean)} (some true) "
                f"(.contribution {opt(amount,nat)} {opt(voucher,boolean)} {opt(used,nat)})")
    if key == "新能源乘用车购置税":
        return f"CN.Individual.Vehicle.purchaseFen {when.year} .nevPassenger {opt(args[0],nat)}"
    if key == "共有换房退税":
        sold, bought, paid, left, right = args
        # The test concerns only the amount. Eligibility was established separately.
        call = (f"CN.Ind.Repurchase.byShare {nat(sold,1)} {nat(bought,1)} {nat(paid)} "
                f"({nat(left,1,100)},100) ({nat(right,1,100)},100)")
        return call
    if key == "平台本月预扣":
        prev, now = args
        require(when.month >= 2 and when >= date(2025, 11, 1), "测试须覆盖同年两个月，且不早于政策起日")
        if prev is None:
            prior = "none"
        elif nat(prev, 0, 625000) == "0":
            prior = "some .gap"
        else:
            prior = f"some (.basic [{nat(prev)}])"
        # Prior month is the first possible earning month. Previous withholding is zero.
        return (f"CN.PIT.Platform.assess {when:%Y%m} (some true) (some true) "
                f"[{prior}, some (.basic [{nat(now,1)}])] (some 0)")
    raise ValueError("未登记的函数")


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=ll.unique)


def group(g, folder):
    fields(g, "name rule version unit premise law cases")
    key = g["name"]
    require(isinstance(key, str) and key in ADAPTERS, "场景未登记")
    rid, stem, unit, _ = ADAPTERS[key]
    require(g["rule"] == rid and g["unit"] == unit, "规则或单位不匹配")
    require(isinstance(g["version"], str) and isinstance(g["premise"], str) and g["premise"].strip(), "缺少版本或前提")
    row = ll.show_rule(rid, g["version"], None)
    m = row["metadata"]
    snapshot = SKILL / "rules" / stem
    require(m == read(snapshot.with_suffix(".json")) and
            row["source"] == snapshot.with_suffix(".lean").read_text(encoding="utf-8"),
            "数据库与发布快照不一致，拒绝执行")
    require(isinstance(g["law"], list) and g["law"] and
            all(pair in m["law"] for pair in g["law"]), "法源与所选版本不一致")
    cases = g["cases"]
    require(isinstance(cases, list) and 2 <= len(cases) <= 100, "每组需有基准和对照")
    items, proofs, results = [], [], []
    for i, c in enumerate(cases):
        fields(c, "id period input output reason")
        cid = c["id"]
        require(isinstance(cid, str) and re.fullmatch(r"[A-Z0-9_-]{1,48}", cid) and
                isinstance(c["reason"], str) and c["reason"].strip(), "需填写唯一编号与判断理由")
        require(isinstance(c["period"], str), cid + " 日期应按 YYYY-MM-DD 填写")
        day = date.fromisoformat(c["period"])
        require(day.isoformat() == c["period"] and m["effective_from"] <= c["period"] <=
                (m["effective_to"] or "9999-12-31"), cid + " 超出所选版本适用期")
        expr = expression(key, day, c["input"])
        expected = ("(.amount " + nat(c["output"]) + ")" if key == "共有换房退税"
                    else opt(c["output"], boolean if unit == "是否" else nat))
        if i:
            base = cases[0]
            changed = [k for k in c["input"] if c["input"][k] != base["input"][k]]
            if c["period"] != base["period"]:
                changed.append("日期")
            require(len(changed) == 1, cid + " 对照场景须仅改变基准的一个条件")
        items.append(dict(c, changed=changed[0] if i else "基准"))
        # Generated names depend only on the ordinal. If proof fails we also run
        # evaluation separately, so failures retain both the case id and actual value.
        proofs.append(f"theorem scenario{i} : {expr} = {expected} := by decide\n#print axioms scenario{i}")
        if key == "共有换房退税":
            expr = f"(match {expr} with | .amount x => some x | _ => none)"
        results.append(f"#eval {expr}")
    require(len({r["id"] for r in items}) == len(items), "组内编号重复")

    def execute(lines):
        (folder / "Scenarios.lean").write_text(row["source"] + "\n" + "\n".join(lines) + "\n", encoding="utf-8")
        return ll.run(ll.lean_binary(), folder, "scenarios", "Scenarios.lean").splitlines()

    try:
        log = execute(proofs)
    except ll.Stop as err:
        if err.data["status"] != "LEAN_ERROR":
            raise
        actual = execute(results)
        for c, value in zip(items, actual):
            wanted = opt(c["output"], boolean if unit == "是否" else nat).strip("()")
            if wanted != value:
                raise ValueError(f"{c['id']} {key} {c['period']} 预期 {wanted}，得到 {value}，单位为{unit}") from err
        raise
    for i, c in enumerate(items):
        require(f"'scenario{i}' does not depend on any axioms" in log, c["id"] + " 未通过公理检查")
    return dict(g, digest=row["digest"], cases=items)


def run(paths):
    with tempfile.TemporaryDirectory(prefix="cn-scenario-") as tmp:
        groups = []
        for path in paths:
            try:
                groups.append(group(read(path), Path(tmp)))
            except (ValueError, ll.Stop) as e:
                raise ValueError(f"{path.name} {e.data if isinstance(e, ll.Stop) else e}") from e
    ids = [c["id"] for g in groups for c in g["cases"]]
    require(ids and len(set(ids)) == len(ids), "没有场景或出现重复编号")
    return dict(status="OK", passed=len(ids), controls=len(ids)-len(groups), groups=groups)


def main():
    p = argparse.ArgumentParser(description="按版本重放中文法规场景。仅输入场景 JSON，默认运行全部。")
    p.add_argument("files", nargs="*", type=Path)
    p.add_argument("--json", action="store_true", help="输出可审计的 JSON 结果")
    a = p.parse_args()
    try:
        data = run(a.files or sorted((ROOT / "scenarios").glob("*.json")))
    except (ValueError, OSError, ll.Stop) as e:
        print(e.data if isinstance(e, ll.Stop) else e, file=sys.stderr)
        return 1
    if a.json:
        print(json.dumps(data, ensure_ascii=False, indent=2))
    else:
        for g in data["groups"]:
            print(g["name"], g["rule"], "v"+g["version"], g["digest"][:12])
            for c in g["cases"]:
                result = {None:"未确定", True:"是", False:"否"}.get(c["output"]) if g["unit"] == "是否" else (
                    "未确定" if c["output"] is None else str(c["output"])+" 分")
                print(" ", c["id"], c["period"], c["changed"], result, c["reason"])
        print(f"共通过 {data['passed']} 项，其中 {data['controls']} 项为单条件对照。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
