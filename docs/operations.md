# 初次配置与试用

查阅[官方规定](../references/sources.md)或使用[换购住房退税复核清单](repurchase.md)无需安装软件。要让 AI 助手分析材料、调用规则复算并生成报告，请先在本地准备运行环境。

## 第一次使用

1. 在[项目首页](https://github.com/zqzqzq123-12/lean-law-agent)点击 **Code → Download ZIP**，[下载并解压项目](https://docs.github.com/en/repositories/working-with-files/using-files/downloading-files-from-github#downloading-a-repositorys-files)。保留完整文件夹。
2. 用能读写本地文件、运行命令的 AI 助手打开解压后的文件夹。如果助手支持加载 Skill，可直接选择这个文件夹。否则，请它先读 [SKILL.md](../SKILL.md) 中的工作指引。
3. 把下面这段话发给助手。若需要安装运行环境，可将本页后面的操作交给技术同事。核对法规时，还需要能访问官方原文。

> 请阅读项目里的 SKILL.md，按 docs/operations.md 检查环境并建立规则库。用 README 里换购住房的例子试一次，复核当事人能否全额退税。材料只写到了月份，不要自行补出交易日。请把计算过程、条文依据和仍需核对的凭证写进复核意见。

办理真实事项时，另开一个私有工作目录。先提供脱敏的案情摘要，标明哪些是当事人口述，哪些已有材料支持。外部检索仅使用法规名称、条号和匿名关键词。

## 快速开始

以下操作供配置环境或核查计算过程的人使用。命令适用于 macOS 或 Linux 的常用终端。需要 Git、Python 3.9 以上版本和 [Lean 4](https://lean-lang.org/install/)。建库和验证只使用 Python 标准库与 Lean。PDF 另需 ReportLab 和中文字体。

### 1. 下载项目并建立本地规则库

```sh
git clone https://github.com/zqzqzq123-12/lean-law-agent.git
cd lean-law-agent
lean --version
python3 tools/build_db.py
python3 scripts/theorems.py stats
```

已有项目目录时，直接在该目录执行后三条命令。使用 elan 时，`lean --version` 会按 [lean-toolchain](../lean-toolchain) 选择版本。若使用独立安装的 Lean 4.35.0，请将 `LEAN_LAW_BIN` 设为可执行文件的绝对路径，并用 `"$LEAN_LAW_BIN" --version` 检查版本。

建库时，程序先在临时目录逐项编译规则。检查通过后才把缺少的版本写入本地 SQLite 数据库。再次运行会保留已登记的版本和本地新增的规则。

### 2. 查到首页算例对应的条款和计算方法

```sh
printf '%s' '共有住房换购退税，出售和新购时的产权份额不同' |
  python3 scripts/tax_case.py plan --on 2023

python3 scripts/theorems.py search --law '换购住房 第二条' --year 2023 --limit 5
python3 scripts/theorems.py show CN.Ind.Repurchase.officialBoth --module cn.ind.repurchase --version 1
python3 scripts/lean_law.py show cn.ind.repurchase 1
```

`plan` 按年度筛选规则。`search` 按条款检索。第三条命令定位[总局解读例 3](https://fgk.chinatax.gov.cn/zcfgk/c100015/c5200918/content.html)中的金额复算，最后一条查看完整规则。算例中只给出买卖月份，所以复算只涉及价格、份额和税额。办理实际案件还要逐项查明交易日期和其他退税条件。

如需浏览全部规则，运行 `python3 tools/build_catalog.py`，从 `build/catalog/` 打开办案索引或定理库。

### 3. 用完整的模拟底稿试跑

仓库附有两组模拟输入。无需连接模型服务即可运行下列命令。处理新案时，助手需要根据本案材料重新写底稿和证明。

| 事项 | 案情和依据 | 计算与证明 | 可追溯的金额 |
|---|---|---|---|
| 个税年度汇算 | [底稿](../examples/cn-pit/brief.json) | [证明](../examples/cn-pit/Claim.lean) | `amountRefund` |
| 境外房产转让 | [底稿](../examples/foreign-sale/brief.json) | [证明](../examples/foreign-sale/Claim.lean) | `amountDue` |

在同一个终端依次运行。以下选用个税年度汇算。

```sh
DRAFT=examples/cn-pit
CASE=build/cases/cn-pit
python3 scripts/tax_case.py lint "$DRAFT"
python3 scripts/tax_case.py build "$DRAFT" --out "$CASE" --no-pdf
python3 scripts/tax_case.py audit "$CASE"
python3 scripts/tax_case.py trace "$CASE" --amount amountRefund
```

`lint` 先检查底稿、日期和引注。`build` 调用 Lean 验证命题并保存案卷。`audit` 按原卷记录的版本重新验证。`trace` 可以追查某笔金额用了哪些定义和引文。重新构建时换一个尚不存在的输出目录。复查既有文件时直接执行 `audit`。

## 生成 PDF

在同一终端继续运行，报告保存到案卷目录外。

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 scripts/tax_case.py pdf "$CASE" --out build/cn-pit.pdf
```

默认字体路径适配 macOS，其他环境需指定可嵌入、支持所用文字的 TrueType 字体。各变量填写字体文件的绝对路径。

| 环境变量 | 用途 |
|---|---|
| `PIT_FONT_CN`、`PIT_FONT_CNM` | 中文常规字与中等字重 |
| `PIT_FONT_SONG`、`PIT_FONT_TEXT` | 宋体与正文，正文未设置时沿用宋体配置 |
| `PIT_FONT_NUMBER` | 数字和金额 |
| `PIT_PDF_PYTHON` | 安装了 ReportLab 的 Python 解释器 |

缺少字体时，使用 `build --no-pdf` 保留证明与底稿，再用 `pdf --out` 将报告输出到案卷目录外。含 PDF 的案卷可以在相同字体和依赖环境下使用 `audit --render` 复核排版。

## 分开存放不同工作区的规则

默认规则库位于 `rules/local.sqlite3`。每个工作区请使用独立目录，因为同一目录内的规则库共用 `theorems.sqlite3` 这个索引文件名。

```sh
mkdir -p "$HOME/.local/share/lean-law-agent/review"
export LEAN_LAW_DB="$HOME/.local/share/lean-law-agent/review/local.sqlite3"
python3 tools/build_db.py
```

切回默认库可运行 `unset LEAN_LAW_DB`。迁移自建规则前，保留每个版本的源码和法源说明。索引可从规则库重新生成。

## 常见问题

| 现象 | 处理方法 |
|---|---|
| 命令行能运行 Lean，个案中找不到工具链 | 检查 `ELAN_TOOLCHAIN` 是否覆盖仓库版本，或设置 `LEAN_LAW_BIN` 的绝对路径。 |
| 首次建库中断 | 核对报错中的模块、文件对和目录权限，再次运行 `python3 tools/build_db.py`。 |
| 相同编号和版本已有不同内容 | 对比本地与仓库源码。保留旧版，按[版本规则](../references/library.md)登记新的版本。 |
| 定理索引缺失或过期 | 确认 `LEAN_LAW_DB` 后运行 `python3 scripts/theorems.py build`。 |
| 编译失败 | 根据 Lean 报错核查命名空间、输入类型、单位和命题前提。若问题来自缺失事实，回到材料核实环节。 |
| 重放时发现文件或金额已改变 | 与原始案卷核对差异，从可信底稿构建新卷，勿手动改写校验记录。 |

## 开发与测试

完整测试涉及 PDF 排版，先配置上面的依赖和字体。新增规则时按[贡献指南](../CONTRIBUTING.md)准备测试。

```sh
python3 tests/scenarios.py
python3 -m unittest discover -s tests -v
```
