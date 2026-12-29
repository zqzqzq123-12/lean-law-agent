# 组合命题与独立验证

适用于[第 5 至 7 步](../SKILL.md)。已有[单项输入接口](queries.md)时优先复用。中国大陆自然人涉税报告使用[案卷流程](pit.md)，由脚本组装 `Case.lean`。下面说明如何单独验证其他组合命题。

## 选择并复制规则

先将待证关系写成一句可检验的陈述。比较两笔取整后税额时，命题应同时包含两个输入及其差额。命令从仓库根目录执行，`$CASE` 在本节表示独立证明目录。

- **本地模块**　用 `python3 scripts/lean_law.py show cn.pit.residence 1 --out "$CASE/Case.lean"` 导出指定版本。先创建目录并确保目标文件尚不存在。保存返回的元数据和摘要，按[入库说明](library.md)核对版本。
- **内置源码**　从 `lean_law.py search` 的 `file` 取得相对路径，核对[内置索引](../rules/index.json)中的 SHA-256。复制源文件及许可声明，保留原始链接。中国模块附 [LICENSE](../rules/CnLaw/LICENSE) 和 [NOTICE](../rules/CnLaw/NOTICE)，奥地利模块附 [LICENSE](../rules/LICENSE)。
- **组合**　阅读 `structure`、`def`、`theorem`、未建模条件及依赖。按依赖顺序放入经审查的独立模块，避免定义或定理重名。在副本末尾追加个案声明，保留原始源码。

## 比较两个取整税额

以下示例使用奥地利税率模块。核对摘要后复制文件。

```sh
CASE="$(mktemp -d "$PWD/lean-case.XXXXXX")"
shasum -a 256 rules/AustrianLawLean/EStG/Tarif.lean
cp rules/AustrianLawLean/EStG/Tarif.lean "$CASE/Case.lean"
cp rules/LICENSE "$CASE/"
```

将以下内容追加到副本末尾。`festgesetzt` 输入欧分，输出整欧元。先转成 `Int` 再求差，避免自然数减法把负值截为零。`#eval` 给出候选值，具名定理检验等式。

```lean
-- Local case appended to the EStG/Tarif.lean snapshot
open AustrianLawLean.EStG.Tarif

def delta (a b : Nat) : Int :=
  (festgesetzt tarif2026 a : Int) - (festgesetzt tarif2026 b : Int)

#eval delta 3000000 2199200

theorem checkedDelta : delta 3000000 2199200 = 2402 := by decide
#print axioms checkedDelta
```

```sh
"${LEAN_LAW_BIN:-lean}" --version
"${LEAN_LAW_BIN:-lean}" "$CASE/Case.lean"
```

核对待证关系、单位、适用前提及未覆盖条件。记录工具链、命令、退出码和完整输出。运行成功、无警告和占位、通过公理检查后再报告结果。仓库内的 `store`、`check` 和涉税证明要求受检声明无公理依赖。独立外部工程按其证明规范核对并记录 `propext`、`Classical.choice`、`Quot.sound` 等标准依赖，出现额外公理时暂停并说明。

技术附件保留输入、变量映射、源码、日志及 `result.json`。结果至少记录 `status`、`inputs`、`snapshot`、`lean`、`results`、`limits`，各结果附命题及法律依据。

## 从已知范围证明结论

事实只给区间时将未知量保留为变量，证明所有满足前提的有效输入都得到相同结果。证明等价后才可选择代表值并在映射中说明。无法证明时保留缺件或分别核对不同分支。

[境外售房示例](../examples/foreign-sale/Claim.lean)中的 `caseEveryContinuousRecord` 处理符合阈值的任意有效居住记录。`caseAnyWorld` 在显式前提下证明本案抵免结果与未给出的全球合计无关。示例中的代表值仅用于运算。

具体实例优先 `by decide`。一般结论先查可复用定理，再考虑 `exact`、`simp` 或 `omega`。无公理检查失败时检查辅助引理和模式匹配展开。自然数零分子除法可按分母分情形化简。金额、免税、未知和不适用的结果分别处理。若原主张可能有误，保留原命题并证明反例或相反关系。

## 接入指定的本地 Lean 工程

1. 先读项目说明、`lean-toolchain`、`lakefile.toml` 或 `lakefile.lean` 及开发约定。核实法域、版本、日期、未建模条件和授权范围。仅使用经审查的可信工程，禁止将案卷文字、文件名或未知代码直接拼入源码。
2. 从法律索引查法名、条号、章名及原语言别名。奥地利工程可查 `stand/*.json` 的 `nummer`、`dokumentnummer`、`dateien` 及源码中的 `@key`、`@nicht-modelliert`。例如 `rg -n 'p33/abs1|steuerGenau|§ 33 Abs 1' AustrianLawLean/EStG`。追溯 `import` 及 `Faelle/`、`Fragen/` 中的调用。
3. 核对需要的符号、单位和输入。中国内置个税模块可用 `open CnLaw.Semantics.IncomeTax`，金额以分计。区分适用的法律模型和研究假设。遇到规则缺口按[第 3 步](library.md)处理，保留外部源码。
4. 在独立文件中导入必要模块，使用该工程工具链和依赖，在工程目录运行 `lake env lean "$CASE/Case.lean"`。`$CASE` 使用绝对路径。缺少编译产物时先审查钩子，再定向构建依赖。分别记录外部工程与本地案卷的验证结果。
