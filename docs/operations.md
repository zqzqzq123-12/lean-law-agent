# 本地运行与复核

从[快速开始](../README.md#快速开始)建库。在仓库根目录运行命令，示例使用 POSIX shell。

## 选择运行环境

首次运行 `lean --version` 时，elan 会按 [lean-toolchain](../lean-toolchain) 选择工具链。离线环境可通过 `LEAN_LAW_BIN` 指定已安装的 Lean 4.35.0 可执行文件。先单独确认它能启动，再运行建库命令。

```sh
"${LEAN_LAW_BIN:-lean}" --version
python3 tools/build_db.py
python3 scripts/theorems.py stats
```

默认规则库位于 `rules/local.sqlite3`。每个工作区请使用独立目录，因为同一目录内的规则库共用 `theorems.sqlite3` 这个索引文件名。

```sh
mkdir -p "$HOME/.local/share/lean-law-agent/review"
export LEAN_LAW_DB="$HOME/.local/share/lean-law-agent/review/local.sqlite3"
python3 tools/build_db.py
```

切回默认库可运行 `unset LEAN_LAW_DB`。迁移自建规则前，保留每个版本的源码和法源说明。索引可从规则库重新生成。

## 从材料到案卷

1. 按 [Skill](../SKILL.md) 核对事实。将真实材料保存在仓库外的私有目录，用代号代替身份信息。缺少交易日期、证据或金额时，列出需补材料和受影响的判断。
2. 参考[模拟底稿](../examples/foreign-sale/brief.json)创建 `brief.json`。按[组合命题](../references/compose.md)编写 `Claim.lean`，逐项检查事实、单位、规则版本和证明。只编译已审查、来源可信的代码。
3. 运行 `lint` 检查底稿和引用关系。通过后再执行 `build` 编译命题。选择新的目标目录，保留历次修订。
4. 用 `audit` 重放既有案卷，用 `trace` 回查金额。核对原始凭证、条文有效期和例外后，再交付报告。

## 常见问题

| 现象 | 处理方法 |
|---|---|
| 命令行能运行 Lean，个案中找不到工具链 | 检查 `ELAN_TOOLCHAIN` 是否覆盖仓库版本，或设置 `LEAN_LAW_BIN` 的绝对路径。 |
| 首次建库中断 | 核对报错中的模块、文件对和目录权限，再次运行 `python3 tools/build_db.py`。 |
| 相同编号和版本已有不同内容 | 对比本地与仓库源码。保留旧版，按[版本规则](../references/library.md)登记新的版本。 |
| 定理索引缺失或过期 | 确认 `LEAN_LAW_DB` 后运行 `python3 scripts/theorems.py build`。 |
| 编译失败 | 根据 Lean 报错核查命名空间、输入类型、单位和命题前提。若问题来自缺失事实，回到材料核实环节。 |
| 重放时发现文件或金额已改变 | 与原始案卷核对差异，从可信底稿构建新卷，勿手动改写校验记录。 |

## 生成 PDF

先安装 [ReportLab](../requirements.txt)。默认字体路径适配 macOS，其他环境需指定可嵌入、支持所用文字的 TrueType 字体。各变量填写字体文件的绝对路径。

| 环境变量 | 用途 |
|---|---|
| `PIT_FONT_CN`、`PIT_FONT_CNM` | 中文常规字与中等字重 |
| `PIT_FONT_SONG`、`PIT_FONT_TEXT` | 宋体与正文，正文未设置时沿用宋体配置 |
| `PIT_FONT_NUMBER` | 数字和金额 |
| `PIT_PDF_PYTHON` | 安装了 ReportLab 的 Python 解释器 |

缺少字体时，使用 `build --no-pdf` 保留证明与底稿，再用 `pdf --out` 将报告输出到案卷目录外。含 PDF 的案卷可以在相同字体和依赖环境下使用 `audit --render` 复核排版。
