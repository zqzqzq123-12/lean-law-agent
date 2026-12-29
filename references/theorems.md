# 定理检索与复用

用于[第 3 步](../SKILL.md)。首次检出仓库后，先从根目录运行 `python3 tools/build_db.py`。默认规则库 `rules/local.sqlite3` 保存通用源码、元数据、摘要和 Lean 验证记录。同目录的 `theorems.sqlite3` 是可重建的定理索引。两者都不存个案输入。

## 从争点查到定义

以下命令在仓库根目录执行。仅传入去标识化的关键词。

```sh
python3 scripts/theorems.py stats
python3 scripts/theorems.py search --law '税收征收管理法 第63条' --on 2020-06-30
python3 scripts/theorems.py search --law '实施条例 第17条' --module cn.ind.foreign_home
python3 scripts/theorems.py search --law '国家职业资格目录' --limit 5
python3 scripts/theorems.py search '外籍雇员 90天' --year 2025 --limit 5
python3 scripts/theorems.py show CN.Individual.CrossBorder.atMostNinety --module cn.ind.crossborder --version 1
python3 scripts/lean_law.py show cn.ind.crossborder 1
python3 scripts/tax_case.py plan --module cn.ind.performance --on 2020-12-31 --on 2021-01-01
```

| 参数 | 检索含义 |
|---|---|
| 位置关键词 | 多词取交集，匹配中文标签、声明、名称、直接依据和模块关键词。 |
| `--law` | 同一条直接标注的法源须同时匹配各词。文号与条号分开检索。支持第 1 至 999 条的中文和阿拉伯数字，以及题名中的并列或连续条号。 |
| `--on YYYY-MM-DD`、`--year YYYY` | 二选一。前者按当天筛选，后者保留与该年有交集的模块。用 `plan` 进一步检查年内变化和重叠版本。 |
| `--kind parameterized`、`--kind assertion` | 按声明语法区分带显式参数或假设的命题与其他断言。实际可复用范围取决于命题的量词、前提及单位。 |
| `--module`、`--version` | 固定模块和版本，与定理全限定名共同定位一条记录。 |

例如，`atMostNinety` 只证明给定天数不超过 90 时 `nonresidentBand` 的分档结果。居民身份和工资金额需另行判断。`day90` 只验证特定输入。换用新的工资资料时，应先核实住所、天数、任职、资金负担和协定，再调用 `assess` 编写个案命题。

## 读取索引

- `modules` 保存模块版本、摘要和登记期间。`theorems` 保存声明、证明、标签、行号和公理检查记录。定义位置按命题中显式名称定位，完整依赖和例外须阅读源码。
- `laws` 和 `module_laws` 记录模块的全部法源。`theorem_laws` 记录逐条命题的直接依据，`direct_laws` 视图给出对应条文和链接。一个条目可能合并多个条款，命中后须逐条核对。
- `direct` 表示有直接法源标注，`engineering` 表示技术检查，`unmapped` 表示尚未标注。`axiom_free` 说明登记声明的 Lean 检查结果。法律适用、事实真伪和裁量仍需独立核实。

## 重建索引

新增模块按[入库规范](library.md)在元数据中逐条填写 `annotations`。仓库中独立维护的 [theorem-labels.json](../rules/theorem-labels.json) 和 [theorem-laws.json](../rules/theorem-laws.json) 用全限定名关联中文标签和 `law` 序号。法源序号从 1 开始，技术检查用空数组，未审阅则留缺。映射只适用于匹配的源码和元数据摘要。新增版本应重新核对。

规则或标签变化后，查询可能返回 `INDEX_STALE`。保持建库时的 `LEAN_LAW_DB` 设置，运行以下命令，再用 `search` 和 `show` 复查版本、原文和证明。

```sh
python3 scripts/theorems.py build
python3 scripts/theorems.py stats
```

索引只涵盖登记的声明。检查新增模块时还需阅读未登记的辅助引理。
