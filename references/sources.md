# 法源、上游代码与适用范围

[内置单项查询](queries.md)由[规则索引](../rules/index.json)固定上游文件、摘要及适用范围，每次请求限同一模块。[中国大陆自然人涉税模块](#中国大陆自然人涉税模块)按独立编号和版本管理。仓库采用 Lean 4.35.0，以下分别列出上游工具链和来源。

## 奥地利

Harald Schilly 及贡献者的 [Austrian Law in Lean 4](https://github.com/haraldschilly/austrian-law-lean/tree/8d1e27ee323d96afa28aad776c62326dcf5a958a/) 固定在 `8d1e27ee`。上游使用 Lean 4.37.0-rc1，两个源文件均按 [Apache License 2.0](../rules/LICENSE) 授权。

| 模块 | 上游源文件 | 官方依据 |
| --- | --- | --- |
| 个税分档 | [Tarif.lean](https://github.com/haraldschilly/austrian-law-lean/blob/8d1e27ee323d96afa28aad776c62326dcf5a958a/AustrianLawLean/EStG/Tarif.lean) | [EStG §33](https://ris.bka.gv.at/Dokumente/Bundesnormen/NOR40279893/NOR40279893.html)、[§39](https://ris.bka.gv.at/Dokumente/Bundesnormen/NOR40263365/NOR40263365.html)、[财政部年度税率表](https://www.bmf.gv.at/themen/steuern/arbeitnehmerveranlagung/steuertarif-steuerabsetzbetraege/steuertarif-steuerabsetzbetraege.html) |
| 国民议会选举 | [Wahlrecht.lean](https://github.com/haraldschilly/austrian-law-lean/blob/8d1e27ee323d96afa28aad776c62326dcf5a958a/AustrianLawLean/NRWO/Wahlrecht.lean) | [NRWO §21](https://www.ris.bka.gv.at/Dokumente/Bundesnormen/NOR40245532/NOR40245532.html)、[B-VG 第26条](https://www.ris.bka.gv.at/eli/bgbl/1930/1/A26/NOR40188240) |

内置接口提供 2026 年的四项查询。

- `tax.exact` 和 `tax.rounded` 均从已确定的年度应税所得计算抵免前普通分档税额。前者保留精确值，后者简化地将 §39 的整欧元取整规则用于抵免前税额。未处理所得认定、特殊税率、抵免、工资代扣和补退税。
- `election.vote` 和 `election.stand` 分别核对投票和参选条件。国籍和选举权排除情况按基准日确定，年龄按投票日确定。未处理选民登记、参选特别排除事由、日期推定和法院裁量。

法律引文来自 [奥地利联邦法律信息系统 RIS](https://www.ris.bka.gv.at/)，按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 标注，部分节选由上游缩略。税务行政指引来自 [BMF Findok](https://findok.bmf.gv.at/)，据[原项目授权说明](https://github.com/haraldschilly/austrian-law-lean/blob/8d1e27ee323d96afa28aad776c62326dcf5a958a/README.md#L185-L194)适用 [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/)。

## 中国大陆

Lean CN Law Community 的 [lean-cn-law](https://github.com/lean-cn-law/lean-cn-law/tree/94f3c852575f2ee70607901de7abab53d03b5631/) 固定在 `94f3c852`。上游使用 Lean 4.36.0，源文件按 [Apache License 2.0](../rules/CnLaw/LICENSE) 授权。官方规范性文本说明和第三方署名见 [NOTICE](../rules/CnLaw/NOTICE)。

| 模块 | 上游源文件 | 官方依据 |
| --- | --- | --- |
| 居民综合所得年度计税 | [IncomeTax.lean](https://github.com/lean-cn-law/lean-cn-law/blob/94f3c852575f2ee70607901de7abab53d03b5631/CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L155-L189) | [《个人所得税法》第三、六、十一条及税率表一](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/grsds/201809/t441789.html)、[《个人所得税综合所得汇算清缴管理办法》第三条](https://shanghai.chinatax.gov.cn/tax/zcfw/zcfgk/grsds/202502/t475327.html)、[广东税务年度税率及速算扣除数，第 21 页](https://guangdong.chinatax.gov.cn/gdsw/sszc123/2026-12/04/7f1fee10ced74f71abdd263049462de8/files/96958eaca2e542c3b5a3f1291d82d623.pdf#page=21) |

内置接口提供 2025、2026 年居民个人综合所得的两项查询，结果均为减免前年度税额。

- `cn.salary` 适用于综合所得仅有普通工资薪金的情形。输入全年工资和 6 万元基本减除费用以外已核定的扣除总额，其他扣除为零时须明确填零。模型另行减除 6 万元。
- `cn.annual` 直接输入扣除后的全年应纳税所得额，模型不再扣除 6 万元或其他费用。

两项查询都不核定扣除资格，不扣减减免税额和已预缴税额，无法直接确定补退税。非居民个人、经营所得和单独计税的年终奖均在范围外。上游的年终奖补丁属于非官方研究假设，两项查询均未采用。

## 居民身份规则示例

`cn.pit.residence` 第 1 版根据[个税法第一条](https://shanghai.chinatax.gov.cn/zcfw/zcfgk/grsds/201809/t441789.html)、[实施条例第二条](https://www.chinatax.gov.cn/chinatax/n810219/n810744/n3752930/n3752974/c3963364/content.html)及[财政部 税务总局公告 2019 年第 34 号第二、三条](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5202334/content.html)编写。查阅[规则说明及变量表](../rules/examples/Residence.json)和[Lean 定义及测试](../rules/examples/Residence.lean)。仅判定国内法个税居民身份。住所与按自然日满 24 小时累计的天数由外部核定。模型未判断税收协定、境外所得豁免或申报义务。技术验证记录见 `lean_law.py show cn.pit.residence 1`，法律含义待复核。

## 中国大陆自然人涉税模块

下表仅列仓库中的源码及登记期间。打开模块编号对应的 JSON 查看法名、条次、原文链接、核对日、适用边界和输入说明。终期未登记时仍需核实修订和失效情况。按[涉税事项](individual.md)与[个税规则](pit.md)选择候选模块，再用 `plan`、`show` 核对实际业务日期、版本和函数条件。

| 争点 | 条款与输入 | 登记期间 | 源码与证明 |
|---|---|---|---|
| 经营所得个人所得税五级税率及个体工商户200万元以内部分减半 | [cn.ind.business](../rules/individual/Business.json) | 2023-01-01 至 2027-12-31 | [第 1 版](../rules/individual/Business.lean) |
| 个人利息股息红利、财产租赁、财产转让和偶然所得按次计税 | [cn.ind.classified](../rules/individual/Classified.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/Classified.lean) |
| 中国境内自然人的跨境个税身份、无住所六年规则、普通工资来源与非居民月税额、外籍居民津补贴选择 | [cn.ind.crossborder](../rules/individual/CrossBorder.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/CrossBorder.lean) |
| 个人进境行李、寄递物品综合征税、一般进口货物三税、消费税主体及船舶吨税执照（2026） | [cn.ind.customs](../rules/individual/Customs.json) | 2026-01-01 至 2026-12-31 | [第 1 版](../rules/individual/Customs.lean) |
| 居民个人境外所得分国抵免限额、当年抵免与五年结转补扣 | [cn.ind.foreign_credit](../rules/individual/ForeignCredit.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/ForeignCredit.lean) |
| 居民个人直接出售境外不动产的所得来源、分人计税和抵免前税额 | [cn.ind.foreign_home](../rules/individual/ForeignHome.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/ForeignHome.lean) |
| 境内个人住房买卖的卖方增值税、买方契税优惠和卖方财产转让个人所得税 | [cn.ind.housing](../rules/individual/Housing.json) | 2024-12-01 至 未记终期 | [第 1 版](../rules/individual/Housing.lean) |
| 自然人境外来源非工资所得的征税范围、无住所个人此前六年与境外支付免税 | [cn.ind.overseas_scope](../rules/individual/OverseasScope.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/OverseasScope.lean) |
| 纳税人偷税罚款幅度及公开金额勾稽 | [cn.ind.penalty](../rules/individual/Penalty.json) | 2016-01-01 至 未记终期 | [第 1 版](../rules/individual/Penalty.lean) |
| 境内表演劳务来源与中加协定活动地征税权（2019至2020） | [cn.ind.performance](../rules/individual/Performance.json) | 2019-01-01 至 2020-12-31 | [第 1 版](../rules/individual/Performance.lean) |
| 境内自然人不动产的房产税、城镇土地使用税、土地增值税及印花税 | [cn.ind.property](../rules/individual/Property.json) | 2023-01-01 至 2027-12-31 | [第 1 版](../rules/individual/Property.lean) |
| 六税两费减半的项目范围和叠加顺序 | [cn.ind.relief](../rules/individual/Relief.json) | 2023-01-01 至 2027-12-31 | [第 1 版](../rules/individual/Relief.lean) |
| 居民换购住房个人所得税退税资格和按产权份额计算的退税金额 | [cn.ind.repurchase](../rules/individual/Repurchase.json) | 2022-10-01 至 2027-12-31 | [第 1 版](../rules/individual/Repurchase.lean) |
| 换购住房个税退税后合同解除、撤销或无效导致资格丧失的缴回本金和期限 | [cn.ind.repurchase_return](../rules/individual/RepurchaseReturn.json) | 2022-10-01 至 2027-12-31 | [第 1 版](../rules/individual/RepurchaseReturn.lean) |
| 自然人资源税、水资源税、耕地占用税、环境保护税及烟叶税主体筛查和单项计算 | [cn.ind.resources](../rules/individual/Resources.json) | 2026-01-01 至 未记终期 | [第 1 版](../rules/individual/Resources.lean) |
| 自然人、个人独资、合伙企业与公司的所得税归属 | [cn.ind.subject](../rules/individual/Subject.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/individual/Subject.lean) |
| 境内自然人及小规模个体工商户增值税起征点、简易计税、单位扣缴与城市维护建设税 | [cn.ind.vat](../rules/individual/Vat.json) | 2026-01-01 至 2027-12-31 | [第 1 版](../rules/individual/Vat.lean) |
| 自然人车辆购置税、车船税和车艇零售消费税分项核算（含外籍个人） | [cn.ind.vehicle](../rules/individual/Vehicle.json) | 2024-01-01 至 2027-12-31 | [第 1 版](../rules/individual/Vehicle.lean) |
| 居民个人全年一次性奖金单独计税与并入综合所得的年度总税额比较 | [cn.pit.bonus](../rules/pit/Bonus.json) | 2024-01-01 至 2027-12-31 | [第 1 版](../rules/pit/Bonus.lean) |
| 居民个人四项综合所得的年度收入额、应纳税所得额和减免前税额 | [cn.pit.comprehensive](../rules/pit/Comprehensive.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/pit/Comprehensive.lean) |
| 居民综合所得年度汇算更正后的税款本金差额与已核定期间的滞纳金试算 | [cn.pit.correction](../rules/pit/Correction.json) | 2022-01-01 至 未记终期 | [第 1 版](../rules/pit/Correction.lean) |
| 居民个人继续教育专项附加扣除：境内学历学位、48个月期限、职业资格目录和取证年度 | [cn.pit.education](../rules/pit/Education.json) | 2022-01-01 至 未记终期 | [第 1 版](../rules/pit/Education.lean) |
| 居民个人多处任职的预扣减除费用与年度合并税基 | [cn.pit.employers](../rules/pit/Employers.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/pit/Employers.lean) |
| 居民个人专项附加扣除年度合计（子女教育、3岁以下婴幼儿照护、赡养老人、住房租金与住房贷款利息） | [cn.pit.family](../rules/pit/Family.json) | 2023-01-01 至 未记终期 | [第 1 版](../rules/pit/Family.lean) |
| 2022、2023所得年度居民综合所得汇算差额 | [cn.pit.historical_balance](../rules/pit/HistoricalBalance.json) | 2022-01-01 至 2023-12-31 | [第 1 版](../rules/pit/HistoricalBalance.lean) |
| 居民个人大病医疗专项附加扣除的年度逐人计算与申报人选择 | [cn.pit.medical](../rules/pit/Medical.json) | 2022-01-01 至 2027-12-31 | [第 1 版](../rules/pit/Medical.lean) |
| 个人所得税住房贷款利息专项附加扣除：换房时一次限制与首套利率两项筛查 | [cn.pit.mortgage](../rules/pit/Mortgage.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/pit/Mortgage.lean) |
| 个人养老金缴存税前扣除余额与领取单独计税（先行地区及全国实施） | [cn.pit.pension](../rules/pit/Pension.json) | 2022-01-01 至 2026-12-31 | [第 1 版](../rules/pit/Pension.lean) |
| 互联网平台企业为居民从业人员按连续收入月份累计预扣劳务报酬个人所得税 | [cn.pit.platform](../rules/pit/Platform.json) | 2025-10-01 至 未记终期 | [第 1 版](../rules/pit/Platform.lean) |
| 中国个人所得税法第一条的居民个人身份判断 | [cn.pit.residence](../rules/examples/Residence.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/examples/Residence.lean) |
| 远洋船员在船工作日数、登记身份与工资薪金减按一半计入的条件 | [cn.pit.seafarer](../rules/pit/Seafarer.json) | 2019-01-01 至 2027-12-31 | [第 1 版](../rules/pit/Seafarer.lean) |
| 居民个人综合所得年度汇算的补退差额、退税申请和办理义务（2024至2027所得年度） | [cn.pit.settlement](../rules/pit/Settlement.json) | 2024-01-01 至 2027-12-31 | [第 1 版](../rules/pit/Settlement.lean) |
| 居民工资薪金按单位累计预扣及首次领薪、简便减除费用 | [cn.pit.wage](../rules/pit/Wage.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/pit/Wage.lean) |
| 居民个人劳务报酬、稿酬、特许权使用费按次或按月常规预扣预缴 | [cn.pit.withholding](../rules/pit/Withholding.json) | 2019-01-01 至 未记终期 | [第 1 版](../rules/pit/Withholding.lean) |

## 核验范围

`lean_law.py check` 先用 Lean 求值，再构造并检查个案等式。两次执行复用同一规则，中国个税单项查询还会对照独立算式。事实真伪、规则解释和适用版本仍须对照证据及官方原文确认。更新规则时应复查例外、适用日期和回归样例，并同步更新索引中的来源与文件摘要。
