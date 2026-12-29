# Lean Law Agent

面向中国大陆自然人涉税问题的 Agent Skill 与 Lean 4 规则库。给出一段案情，Agent 按所得年度和交易日期筛选规则，核对条文，把事实写成带单位的变量。Lean 检查个案命题，报告中的金额可以回查到计算函数、规则版本和引文。

[使用 Skill](SKILL.md) · [查阅规则与法源](references/sources.md) · [扩充规则库](references/library.md) · [运行与排错](docs/operations.md)

## 一个问题，两种用法

> 我在中国内地工作，和配偶共同卖掉了境外的一套公寓。当地已经收过所得税，在中国还需要申报或缴税吗？如果前一年有一次离境超过 30 天，会影响判断吗？

**交给 Agent 办理。** 在支持本地 Skill、命令行和文件读写的 Agent 中打开仓库，按 [SKILL.md](SKILL.md) 处理问题。先核对税收住所、居住记录和所得来源，再查付款方、共有份额、成本及境外完税凭证。对仍缺材料的部分，说明哪项事实会改变判断。使用匿名争点查官方原文，业务材料留在私有目录。

**从命令行复现。** [模拟底稿](examples/foreign-sale/brief.json)与[个案命题](examples/foreign-sale/Claim.lean)提供一组完整输入。下面的命令可以在没有模型服务的环境里运行，覆盖检索、编译、重放和金额追溯。处理新案时，需要 Agent 或经办人根据实际材料重新编写这两个文件。

## 快速开始

使用 Python 3.9+ 和 [Lean 4](https://lean-lang.org/install/)。仓库通过 [lean-toolchain](lean-toolchain) 指定版本。建库和证明只依赖 Python 标准库与 Lean，生成 PDF 另需 ReportLab 和中文字体。

### 1. 从规则源码建库

```sh
git clone https://github.com/zqzqzq123-12/lean-law-agent.git
cd lean-law-agent
lean --version
python3 tools/build_db.py
```

每个模块包含一份 Lean 源码和一份 JSON 法源说明。构建工具先在临时库编译并检查所有模块，再写入本地 SQLite。重复运行会保留已有版本和本地新增的规则。

### 2. 用业务日期筛选规则

```sh
printf '%s' '无住所个人出售境外公寓，如何抵免境外所得税' |
  python3 scripts/tax_case.py plan --on 2025-12-15

python3 scripts/theorems.py search --law '实施条例 第4条' --on 2025-12-15
python3 scripts/lean_law.py show cn.ind.overseas_scope 1
```

`plan` 列出候选模块及待核事项。用 `show` 阅读具体条件和例外，再核对法条的有效期间。需要浏览全部专题时，运行 `python3 tools/build_catalog.py`，从 `build/catalog/` 打开办案索引和定理库。

### 3. 检查底稿并验证个案

```sh
DRAFT=examples/foreign-sale
CASE=build/cases/foreign-sale

python3 scripts/tax_case.py lint "$DRAFT"
python3 scripts/tax_case.py build "$DRAFT" --out "$CASE" --no-pdf
python3 scripts/tax_case.py audit "$CASE"
python3 scripts/tax_case.py trace "$CASE" --amount amountDue
```

`lint` 检查底稿、日期和引注。`build` 执行 Lean，`audit` 按固定版本重放，`trace` 追溯指定金额。再次运行 `build` 时，给 `CASE` 换一个尚不存在的目录。复核原卷可直接运行 `audit`。

### 4. 按需生成中文报告

```sh
python3 -m pip install -r requirements.txt
python3 scripts/tax_case.py pdf "$CASE" --out build/foreign-sale.pdf
```

报告先列处理意见，再逐项对照条文要点、案件事实和计算过程。技术附件独立保留。字体设置和完整字段见[报告规范](references/pit.md)。

## 系统分工

| 组件 | 负责什么 | 入口 |
|---|---|---|
| Agent Skill | 明确争点、补齐事实、查官方原文、编写并修订命题 | [SKILL.md](SKILL.md) |
| 规则库 | 按模块与版本管理适用期、字段、法源、Lean 定义和测试 | [个税](rules/pit) · [涉外及其他事项](rules/individual) |
| 定理索引 | 由条号、中文释义或 Lean 名称找到声明与证明 | [检索方法](references/theorems.md) |
| 个案工具 | 组装规则与个案命题，验证金额并保留复核材料 | [tax_case.py](scripts/tax_case.py) |
| 场景测试 | 改动单项事实，检查边界、例外和资料不足的分支 | [测试输入](tests/scenarios) |

税种索引用于筛查事项，各模块只覆盖其法源说明列出的条件。Lean 检验给定前提下的形式推论。原始证据、法律解释、协定待遇及本地政策的适用性仍需经办人核实。

## 开发与复核

```sh
python3 tests/scenarios.py
python3 -m unittest discover -s tests -v
```

完整测试包含 PDF 排版，运行前请配置字体。新增规则请阅读[贡献指南](CONTRIBUTING.md)，第三方代码和授权信息见[来源说明](THIRD_PARTY.md)。
