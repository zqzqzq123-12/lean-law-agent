# 新增与复用法律规则

[第 3 步](../SKILL.md)发现规则缺口、条文变动或需要扩充规则库时使用。仅输入事实变化时复用现有版本。多个已有定义能够回答问题时，编写[组合命题](compose.md)。

## 查证原文

1. 用 `lean_law.py search` 和[定理索引](theorems.md)检索法名、条号、别名和争点，阅读候选模块源码。
2. 按法域和条号查官方原文。中国法律可查[国家法律法规数据库](https://flk.npc.gov.cn/)和[国务院政策文件库](https://www.gov.cn/zhengce/zhengceku/)，涉税配套文件查[国家税务总局政策法规库](https://fgk.chinatax.gov.cn/)。核对发布机关、条次、施行及失效日期、修改决定、适用对象、转引条款和例外。检索词排除身份信息及案情材料。
3. 在独立草稿目录 `$DRAFT` 记录法律条件、对应定义、需外部认定的输入及未覆盖分支。原文无法核实、存在未解冲突或关键例外缺失时保留草稿。只登记边界明确且可独立使用的部分。

## 定义模块

参照 [Residence.lean](../rules/examples/Residence.lean) 和 [Residence.json](../rules/examples/Residence.json)，分别编写 `Rule.lean` 和 `Rule.json`。共享规则库只保存通用条件和人工构造的测试数据。

`Rule.lean` 使用独立命名空间，明确输入和返回类型，区分零、未知、冲突、例外和范围外状态。至少提供三个不同的具名测试定理，覆盖正例、反例及边界值。根据原文独立推导预期结果。跨期、例外和金额规则增加一组只改变一项事实的测试，记录日期、依据和变化原因。

| `Rule.json` 字段 | 要求 |
|---|---|
| `id`、`version`、`jurisdiction` | 稳定编号、字符串版本和大写法域代码。不得遮盖内置查询编号。 |
| `title`、`keywords` | 规则标题与检索词数组。 |
| `effective_from`、`effective_to`、`checked_on` | 日期用 `YYYY-MM-DD`。未查到失效日时可用 `null` 作为终期，使用时仍需核实。最后一项填实际查阅日期。 |
| `law` | 每项为法名及条号、官方原文 URL 组成的二元数组。 |
| `symbol`、`fields`、`result` | 函数全限定名、输入字段的类型和单位说明、返回值含义。 |
| `mapping`、`boundary` | 逐项对应法律要件与实现的短句数组，以及未覆盖情况的说明。 |
| `tests`、`annotations` | 测试定理的全限定名数组，以及按本版逐条记录的中文释义与法源。 |

### 定理标注

新增模块的 `annotations` 键覆盖 `tests` 中的全部名称。`laws` 对应本版 `law` 数组中从 1 开始的序号，不重复。纯技术检查用空数组。以下摘取居民身份模块的三项作为格式示例。

```json
{
  "annotations": {
    "CN.PIT.atThreshold": {"label":"无住所个人达到年度 183 天门槛","laws":[1,3]},
    "CN.PIT.belowThreshold": {"label":"无住所个人全年不足 183 天","laws":[1,3]},
    "CN.PIT.invalidDays": {"label":"拦截超过全年上限的天数","laws":[]}
  }
}
```

每个新版本重新核实条款、例外和序号。同名定理也须核对版本及摘要。尚未核实的法律映射保留在草稿中。

## 验证与入库

首次使用在仓库根目录运行 `python3 tools/build_db.py`。默认库为 `rules/local.sqlite3`。需要独立工作库时，将 `LEAN_LAW_DB` 设为该库的绝对路径，并在后续命令中保持一致。定理索引固定写入工作库所在目录的 `theorems.sqlite3`，不同工作库使用独立目录。

`store` 仅接受经过源码审查、无外部导入的纯 Lean 模块。编译时检查目标函数及登记定理的公理依赖。复杂工程按[外部工程说明](compose.md)验证。文本检查无法隔离不可信代码，命令也不会联网审查法律依据。

```sh
python3 scripts/lean_law.py store "$DRAFT/Rule.json" "$DRAFT/Rule.lean"
```

| 状态 | 后续操作 |
|---|---|
| `STORED` | 保存模块、元数据、摘要和 Lean 验证记录后重建索引。 |
| `UNCHANGED` | 相同编号、版本和内容已存在，复用该记录。 |
| `VERSION_CONFLICT` | 同一编号和版本对应不同内容。核对变更，需要修订时追加新版本，保留原记录。 |
| 其他失败 | 按第 7 步记录诊断、修复并复验。禁止直接写 SQL 或改索引绕过入库检查。 |

## 回读与复用

以下示例针对 `cn.pit.residence`。新增模块按实际编号、版本、定理名和关键词替换。将 `$EXPORT` 设为尚不存在的文件路径。

```sh
python3 scripts/theorems.py build
python3 scripts/theorems.py stats
python3 scripts/theorems.py search --law '个人所得税法 第1条' --on 2025-12-31
python3 scripts/theorems.py show CN.PIT.atThreshold --module cn.pit.residence --version 1
python3 scripts/lean_law.py search '183天' --jurisdiction CN
python3 scripts/lean_law.py show cn.pit.residence 1 --out "$EXPORT"
cmp "$DRAFT/Rule.lean" "$EXPORT"
```

核对 `store`、`search`、`show` 中的编号、版本和摘要，确认导出源码逐字一致。`show` 只读或导出，不执行代码。另建 `Case.lean` 副本，追加针对具体输入的命题并运行 Lean。例如，假设无住所个人在已结束的 2025 年有 184 个合规居住日。

```lean
theorem caseResident2025 :
    CN.PIT.residentStatus 2025 (some false) (some 184) true = some true := by decide
#print axioms caseResident2025
```

技术附件列明法源、代码、适用边界、验证与回读记录。新增记录为 `legal_review=PENDING`，独立的法律复核结论另行记录。
