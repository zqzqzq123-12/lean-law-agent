# 内置单项查询

`lean_law.py check` 为[第 4 至 6 步](../SKILL.md)提供六项固定接口。中国大陆自然人涉税报告按[案卷与报告规范](pit.md)生成，以下两项中国个税查询可用于交叉核算。

从仓库根目录执行命令，先核对[来源与适用范围](sources.md)、源码和事实。一次请求限同一模块，独立问题分目录保存。

## 选择输入

| 场景 | 规则 | 映射和限制 |
|---|---|---|
| 中国大陆 2025 或 2026 年居民个人已知全年综合所得应纳税所得额 | `cn.annual` | `taxable_cny` 是扣除后的税基，不重复扣基本减除费用。 |
| 同期居民个人全年综合所得仅有普通工资薪金 | `cn.salary` | `salary_cny` 是全年税前普通工资。`additional_deductions_cny` 包含全部已核定的其他扣除，排除 6 万元基本减除费用。仅当明确无其他扣除时填零。 |
| 奥地利 2026 年普通分档税额 | `tax.exact`、`tax.rounded` | `taxable_eur` 为全年应税所得。分别返回万分之一欧元和整欧元。不能直接使用税前年薪或月薪。 |
| 奥地利 2026 年国民议会选举 | `election.vote`、`election.stand` | 国籍与是否被剥夺选举权看基准日，周岁看投票日。选民登记和另外的参选排除情形未覆盖。 |

人民币和欧元金额均用非负十进制字符串，整数最多 15 位，小数最多两位。金额由工具转成整数分或欧分。只提交所需字段。以下为独立的模拟输入，缺失值需另行核实。单次请求最多 8,192 个字符。

```json
{"jurisdiction":"CN","year":2026,"queries":["cn.salary"],"facts":{"resident":true,"salary_only":true,"salary_cny":"120000.00","additional_deductions_cny":"0"}}
```

```json
{"jurisdiction":"CN","year":2025,"queries":["cn.annual"],"facts":{"resident":true,"taxable_cny":"55200"}}
```

```json
{"jurisdiction":"AT","year":2026,"queries":["tax.exact","tax.rounded"],"facts":{"taxable_eur":"30000.00"}}
```

```json
{"jurisdiction":"AT","year":2026,"queries":["election.vote","election.stand"],"facts":{"citizen_on_record_date":true,"age_on_election_day":17,"excluded_on_record_date":false}}
```

## 运行与复核

以第二组输入为例。通过标准输入提交 JSON，输出目录须尚不存在。

```sh
CASE="$PWD/build/cases/annual-$(date +%Y%m%d-%H%M%S)"
python3 scripts/lean_law.py check --out "$CASE" <<'JSON'
{"jurisdiction":"CN","year":2025,"queries":["cn.annual"],"facts":{"resident":true,"taxable_cny":"55200"}}
JSON
```

运行后检查状态。若为 `VERIFIED`，核对 `result.json`、`Case.lean` 末尾的命题、`lean.log` 和计量单位。工具将原始规则嵌入 `Evaluate.lean` 及 `Case.lean`，另存 `input.json`、`result.json`、`answer.md` 和许可文件。补写 `mapping.md` 并复核答复。`--markdown` 可在标准输出显示中文答复，省略 `--out` 时仅在临时目录验证。

| 状态 | 处理方式 |
|---|---|
| `NEED_FACTS` | 回第 2 步补充事实。 |
| `OUT_OF_SCOPE` | 回第 3 步复查法域、年份和覆盖范围。 |
| `INVALID_INPUT` | 回第 4 步检查字段、类型和单位。 |
| `OUTPUT_EXISTS` | 选用新的输出目录。 |
| `SOURCE_CHANGED`、`LEAN_UNAVAILABLE` | 分别核对源码摘要和 Lean 可执行路径。 |
| `LEAN_ERROR`、`LEAN_TIMEOUT`、`CROSSCHECK_FAILED` | 保存诊断，按第 7 步修正并重试。失败时可能仅返回诊断 JSON。 |

两项中国个税查询只验证减免前年度税额。单独计税奖金、非居民、经营所得或不足一分的税额舍入均在查询范围外。判断实际补退税还需核实减免和预缴。
