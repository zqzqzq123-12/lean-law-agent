"""由项目内的法源、规则登记和税种分流表生成离线工作页。"""
import json
import re
import sys
from pathlib import Path
from urllib.parse import urlsplit

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / 'build' / 'catalog'
sys.path.insert(0, str(BASE / 'scripts'))
import lean_law as ll


# 仅为阅卷时建议调取的材料，不作为法定要件。顺序决定导航顺序。
INDEX = """
cn.ind.foreign_home|涉外与进境|境外房产单次转让|房产所在地区、权属登记、共有份额及交易日期|购入凭证、转让合同、价款结算与合理费用明细|币种与折算底稿、境外完税凭证和抵免记录
cn.ind.crossborder|涉外与进境|跨境工资与外籍津补贴|本年及往年出入境记录、单次离境时长|境内外劳动合同、派遣函、逐日工作及休假记录|境内外工资单、代付与费用分摊凭证|备案、协定待遇及津补贴选择资料
cn.pit.residence|涉外与进境|税收居民身份|家庭、户籍及经济利益关系材料|按公历年度整理的出入境记录及完整停留日明细
cn.ind.overseas_scope|涉外与进境|境外非工资所得与无住所个人六年规则|按年核对税收住所、完整居住天数及单次离境记录|所得项目、来源地、支付主体与收款路径的证明|境内备案、税收协定及享受优惠的相关资料
cn.ind.performance|涉外与进境|跨境演艺劳务与中加税收协定|演出合同、履约地和各方收付款记录|报酬归属、协定居民身份证明及官方文化交流文件
cn.ind.foreign_credit|涉外与进境|境外所得税收抵免|居民身份、所得来源国或地区及纳税年度资料|分国分项收入、境内外所得和税额计算底稿|境外申报表、完税凭证、税款退还或调整记录|按来源地和发生年度列明已抵免额及结转余额的台账
cn.pit.seafarer|涉外与进境|远洋船员工资薪金|船员证书、劳动合同和船舶资料|航行及上下船记录、工资与扣缴凭证
cn.ind.customs|涉外与进境|进境行李、进口与船舶吨税|旅客身份、往返记录、购物票据及寄递单|进口报关单、归类估价及税款凭证|船舶证书、净吨位和进出港记录
cn.pit.comprehensive|个人所得|四项综合所得|全年收入明细、劳务及稿酬合同|免税及扣除资料、各项扣缴记录
cn.pit.wage|个人所得|工资薪金累计预扣|劳动合同、入离职证明和各月工资表|按扣缴单位汇总的费用、专项扣除、专项附加扣除及减免资料|当年累计预扣和更正记录、适用特殊预扣方法的证明
cn.pit.employers|个人所得|多处任职与预扣|入离职证明、各单位逐月工资单|各单位预扣及全年汇算明细
cn.pit.withholding|个人所得|劳务、稿酬及特许权使用费预扣|劳务、稿酬或特许权许可合同及收款记录|按项目、支付方和月份整理的收入与已预缴明细|平台结算、实习身份和预扣方法证明、扣缴申报表
cn.pit.platform|个人所得|平台从业人员劳务报酬预扣|平台服务协议、实际业务和收入性质证明|分平台逐月订单、结算明细、退款及收款流水|连续取得收入的月份、累计预扣及申报凭证
cn.pit.bonus|个人所得|全年一次性奖金|奖金制度、发放凭证及当年计税选择记录|全年其他收入与扣除明细
cn.pit.family|个人所得|家庭与住房专项附加扣除|亲属关系及学籍材料、赡养分摊协议|租赁或贷款合同、夫妻双方历年申报记录
cn.pit.medical|个人所得|大病医疗专项附加扣除|按患者和医保记录年度整理的医疗费用结算单|医保报销、目录内个人自付及目录外费用明细|患者与申报人关系、家庭成员扣除选择及实际申报记录
cn.pit.education|个人所得|继续教育专项附加扣除|教育类别、学籍及入学和结束时间证明|职业资格证书、发证日期与资格目录核对材料|本人与家庭成员的历年申报及扣除选择记录
cn.pit.pension|个人所得|个人养老金|个人养老金账户及资金账户记录|分年缴费明细、扣除凭证及扣缴申报资料|领取流水和相关扣缴记录
cn.pit.mortgage|个人所得|换房与贷款利息扣除|新旧住房贷款合同、首套利率证明|还款凭证及夫妻双方历史扣除记录
cn.pit.settlement|个人所得|年度汇算与退补税|年度申报表、收入及减免明细|预扣预缴凭证、漏报说明及退税申请记录
cn.pit.correction|个人所得|汇算更正、补退税与滞纳金|原申报和历次更正申报表、税务机关通知|各项收入和扣除调整的依据、预扣预缴凭证|逐笔补税、退库及缴回记录与银行流水|核定的缴纳期限、顺延或延期证明和实际入库日
cn.ind.penalty|个人所得|偷税处罚与罚款倍数|税务处理、处罚决定书及认定事实|分项少缴税款与计罚基数、实际罚款、滞纳金明细及缴款凭证|原始金额单位与公开材料列示精度
cn.pit.historical_balance|个人所得|2022、2023 年度汇算差额|分年度申报原件、更正记录|完税凭证、税务通知与退补税流水
cn.ind.classified|个人所得|分红、租赁、转让与偶然所得|收益分配决议、合同及收款凭证|原值、修缮费和相关税费凭证
cn.ind.subject|经营与交易|公司、独资与合伙人|登记档案、章程及合伙协议|分配决议、收款账户及资金流向
cn.ind.business|经营与交易|经营所得与个体户减免|各经营主体账簿及成本费用凭证|年度汇总申报、扣除归属与减免明细
cn.ind.vat|经营与交易|增值税、代扣与城建税|纳税人登记、合同、发票及收款记录|分期销售明细、代办代扣与完税记录
cn.ind.relief|经营与交易|六税两费减半|主体资格资料、分税费申报表|其他减免及本项优惠历史记录
cn.ind.housing|财产与资源|住房买卖与契税|买卖双方合同、权属登记与契税凭证|家庭住房查询、面积证明、原值及费用票据
cn.ind.repurchase|财产与资源|换购住房个人所得税退税|原住房转让合同、完税凭证和产权份额证明|新购住房合同、发票及网签或权属登记资料|房屋所在城市、买卖时点与双方计税价格核对表|退税申请、受理及后续变更资料
cn.ind.repurchase_return|财产与资源|换购住房退税款缴回|原出售与换购合同、产权登记及退税申请资料|实际退税凭证、到账金额与日期|合同解除、撤销或无效的证明和资格变化材料|事由发生日期、核实后的缴回期限和已缴回凭证
cn.ind.property|财产与资源|不动产持有、出租与转让|权属及用途证明、面积和土地地段资料|租赁及转让合同、价款与扣除凭证、地方政策
cn.ind.vehicle|财产与资源|车辆、船艇与消费税|购置发票、登记及技术参数、车型目录|生产进口日期、交强险和代缴凭证
cn.ind.resources|财产与资源|资源开发、用地与排放|许可、地类用途与区域标准|开采取水、占地、排污计量或烟叶购销记录
"""
GUIDE = {r[0]: r[1:] for r in (s.split('|') for s in INDEX.strip().splitlines())}

def readable(s):
    """将登记说明中的实现名称转换为办案用语。"""
    s = s.replace('；','。').replace('：','，')
    for a, b in [
        ('foreignSource year direct abroad ', ''),
        ('将该结果传入 cn.ind.overseas_scope。', '据此核查境外所得的征税范围。'),
        ('将 taxBeforeCredit 的确定值', '将已核定的抵免前税额'),
        ('作为 cn.ind.foreign_credit 的 Local.classifiedTax', '作为核算该国（地区）抵免限额时的分类所得应纳税额合计'),
        ('来源未定返回 needSource', '来源未定时先补充来源地证据'),
        ('有住所与非居民结论冲突时返回 invalid', '有住所与非居民结论冲突时，先复核身份'),
        ('返回 needFiling，另查', '应核查备案情况，另查'),
        ('再由 income 合并同一支付月', '再按同一支付月合并'),
        ('本版核验上界', '本专题核验上界'), ('本版合并适用范围', '本专题合并适用范围'),
        ('本版暂停另核', '应另行核查'), ('版本核验范围', '本专题核验范围'),
        ('2016年是模型下限','本专题从2016年起收录'),('不决定倍数，不推定公告精度','不代替裁量，不推定公告精度'),
        ('单独的 reconcile、overdueDays 和 exactFee 仅作算术辅助','分项算术仅供参考'),
        ('元数据日期按原换购政策覆盖范围登记','收录日期按原换购政策覆盖范围登记'),
        ('程序只接受普通期限','本专题仅适用普通期限'),('试算本金或滞纳金不超过100分','试算本金或滞纳金不超过1元'),
        ('trigger 将二者分开','须分开核实相关事由与资格丧失'),
        ('nominalDate 以事由发生月为基准','未调整的日期以事由发生月为基准'),
        ('base100 用','计算累计税基时，用'),('tax10000 按表一','按预扣率表一'),
        ('tax100 按预扣率表一','按预扣率表一'),('后用 .ordinary','后按普通法处理'),
        ('与 cn.pit.employers 组合时','核对多处任职时'),
        ('cn.pit.comprehensive 计算减免前年度税额，cn.pit.settlement 另取','核算综合所得时先计算减免前年度税额，再取'),
        ('assess 按实扣记录，simulate 按历月足额扣缴假设','申报时按实扣记录，试算时假设历月均足额扣缴'),
        ('officialSequence 用','本专题用'),
        ('不同项目或月份分别调用','不同项目或月份分别计算'),
        ('第八条对应 net100','第八条'),('net100 的单位是百分之一分','收入额按百分之一分核算'),
        ('未选且已确认常规方法时用 labor','未选择累计法且已确认适用常规方法时，按劳务报酬常规方法处理'),
        ('使用 cn.pit.comprehensive 时传折算前年度收入','核算综合所得时应从折算前年度收入起算'),
        ('此函数仅标识税收覆盖范围。','以上日期仅用于判断税收优惠覆盖范围。'),
        ('仅用 assess 作完整入口。',''),('过期或异国旧账拒绝整次输入，应先分离归档。','应先把到期或其他国家的余额分离归档。'),
        ('各国分别运行','各国分别核算'),('可传仍在期限内的','可核对仍在期限内的'),
        ('在输入前核准','在核算前核准'),('个人为主体。assess 只处理','个人为主体。每次只核对'),
        ('personal 和 accumulate 按','按'),('辅助函数只作年度内分项判断，不独立校验适用年份。','分项核查时应另核适用年度。'),
        ('应传入未知','应继续核实'),('拒绝同一患者重复出现','不得重复列入同一患者'),
        ('对应 sameCity 和 owner','要求核对是否同城及产权人身份'),
        ('退税为 p × min(x,y) / x。numerator 是这个精确分数的分子，refundCap 证明分子不超过 p × x。实际输出只在可整除时化为整数分。','退税按 p 乘以 x 与 y 中的较小值再除以 x 计算。保留精确比例，结果不超过已缴个税。金额不足整分时另核舍入口径。'),
        ('总局解读例2和例3的四个金额分别由 officialFull、officialLower、officialHalf、officialBoth 复算。其余实例为合成数据。','总局解读例2和例3可供核对金额与产权份额。'),
        ('第七条第三项对应 filingFor 的首个分支。所列原因','第七条第三项所列原因'),
        ('此结果不得再调用 cn.ind.relief 减半。','不得重复适用六税两费减半政策。'),
        ('，前三项为人民币分',''),('按 .business 在经营所得','在经营所得'),
        ('仅接收已核定的天数','需核实完整居住日数'),('未知、错误或未完结时的 none 是对证据不足的处理，并非法定的第三种身份。','资料不全或年度未结束时，暂缓判断不构成第三种法定身份。'),
        ('按输入额','按核定金额'),('annual1000 ',''),('走 exempt','按免税处理'),
        ('passengerRangeYuan ','乘用车地方税额审查'),
        ('house 对','房产税对'),('urbanLand 对','城镇土地使用税对'),('landGain 对','土地增值税对'),('stamp 对','印花税对'),
        ('reduced 对','减半优惠对'),('loanFen 和 housingFen ','住房贷款利息扣除'),
        ('toLawfulTreatment ','集中处理情形'),('compliantSolidStorage ','合规贮存处置情形'),
        ('farmingExceptLargeBreeding ','此处农业生产情形'),('须选待核分支','应另查'),('分支','情形'),
        ('annual 限制年份，任一组未知或计算失败均无合计。','缺少必要资料时暂不汇总。'),
        ('2027年为工资模型核验上界','本页仅核对至2027年的工资政策'),
        ('税基以分输入','税基以分计'),('输入按各税分别取数','按各税分别取数'),
        ('这个判断作为外部输入','应就此单独核实'),('输入','填写'),
        ('辅助算式不检查适用性，个案须调用 compareTax。',''),('只用 annual 出具年度结论。',''),
        ('仅 taxFen 检查适用年度。','应单独核对适用年度。'),('可选辅助函数 booksBase income costsExpensesLosses otherDeductions allocation','经营所得余额核算'),
        ('对应 compareTax 的 year、resident、eligible','用于核查年度、居民身份和奖金资格'),
        ('用 .major ',''),('cn.ind.relief','六税两费减半规定'),
        ('返回 true','选择相容'),('返回 none','暂不作结论'),('返回 unknown','仍待核实'),
        ('返回 outside','超出本项范围'),('返回 noDeedPreference','不适用本项优惠'),
        ('缺失传 none','缺失时补证'),('未知传 none','未知时补证'),('调用方','经办人'),('调用人','经办人'),
        ('停止调用','先补证'),('代码检查','须核实'),('本模型','本项'),('模块','专题'),('模型','核算范围'),
        ('可返回居民','可认定为居民'),('返回非居民','认定为非居民'),
        ('usedOther 为真','已对其他住房享受过扣除'),('firstRate 为假','不符合首套利率条件'),
        ('据 none','据材料缺失'),('mustFile','必须办理汇算'),('exact 遇','遇'),('goodsTaxes','进口货物三税'),
        ('saleNet','不含税价核算'),('的 net。','的计税价格。'),('otherDeductions','其他扣除'),('extraDeductions','额外扣除'),
        ('eligibleBase','减半对应税基'),('reduction','减免额'),('income 合并','合并'),('taxable','计算应纳税所得额时'),
        ('grossIncome','原始收入合计'),(' .business','经营所得项'),(' .comprehensive','综合所得项'),('选经营所得项','选择经营所得项'),
        ('.unknown 和 .repeated','归属未知或重复扣除时'),('none 是','暂缓判断是'),
        ('12000000分','12万元'),('40000分','400元'),('6000000分','6万元')]:
        s = s.replace(a,b)
    s = re.sub(r'对应 [a-zA-Z0-9.]+(?:(?:、| 和 )[A-Za-z0-9.]+)*','',s)
    return re.sub(r'(?<=[\u3400-\u9fff]) +(?=[\u3400-\u9fff])','',s).strip()

def assemble():
    taxes = json.loads((ll.DB / 'tax-map.json').read_text(encoding='utf-8'))
    # 与定理库使用同一数据库及别名，读取时校验每条规则的摘要。
    rows = sorted((meta for meta, *_ in ll.stored_rules()),
                  key=lambda d: (d['id'], d['version']))
    if not rows:
        raise ll.Stop('NO_LIBRARY', '未找到已登记的规则。')
    data = []
    for d in rows:
        key = d['id']
        group,short,*evidence = GUIDE.get(key,['其他事项', d['title']])
        linked = [i for i,t in enumerate(taxes) if key in t['modules']]
        if key in {'cn.ind.housing','cn.pit.seafarer','cn.pit.historical_balance','cn.ind.foreign_credit','cn.pit.medical',
                    'cn.pit.education','cn.pit.pension','cn.pit.withholding','cn.ind.repurchase','cn.ind.repurchase_return',
                    'cn.pit.wage','cn.pit.platform','cn.pit.correction','cn.ind.performance','cn.ind.penalty','cn.ind.foreign_home','cn.ind.overseas_scope'}:
            linked += [i for i,t in enumerate(taxes) if t['tax']=='个人所得税' and i not in linked]
        if key=='cn.ind.relief':
            linked += [i for i,t in enumerate(taxes) if t['tax'] in d['keywords'] and i not in linked]
        for label,url in d['law']:
            u = urlsplit(url)
            if not label or u.scheme not in ('http','https') or not u.hostname:
                raise ValueError((key,label,url))
        notes = []
        for line in d['mapping']:
            if line.startswith('fourSources'): continue
            if line.startswith('exactFen'):
                line='折算前的四项收入合计、折算后的收入额和税基不可混用，尤其不得未经核定直接代入免办汇算等门槛。'
            # 仅省略已知的辅助函数名，避免吞掉正文中未识别的名称或缩写。
            line = re.sub(
                r'(?<![\w.])(?:Share\.monthly|childrenFen|rentBase|gainHundredths|withinYear|'
                r'deductible|amountFor|combine|assess|advance|payable|current|balance|timing) ',
                '', readable(line))
            notes.append(line)
        data.append(dict(module=key,version=d['version'],group=group,short=short,evidence=evidence,taxes=linked,title=d['title'],
                         start=d['effective_from'],end=d['effective_to'],check=d['checked_on'],
                         law=d['law'],keys=d['keywords']+ll.ALIASES.get(key,[]),limits=readable(d['boundary']),notes=notes,
                         order=list(GUIDE).index(key) if key in GUIDE else len(GUIDE)))
    data.sort(key=lambda r:r['order'])
    for row in data:
        del row['order']
    return [data,[{k:v for k,v in t.items() if k!='modules'} for t in taxes]]

PAGE = r'''<!doctype html>
<html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>自然人涉税办案索引</title>
<style>
*{box-sizing:border-box}body{margin:0;color:#342f29;background:#fdfbf7;font:15px/1.8 -apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif;--blue:#29271f;--jade:#964932;--line:#ded8cf}
button,input,select{font:inherit;color:inherit;background:#fdfbf7;border:0}a,button,select{cursor:pointer}a{text-decoration:none;color:var(--jade)}a:hover{text-decoration:underline}button{padding:5px 12px;border-radius:2px}button:hover,button[aria-pressed=true]{background:#f3e8df;color:#7f351e}button[aria-pressed=true]{font-weight:600}:focus-visible{outline:3px solid #b87158}
header{border-top:5px solid var(--blue);border-bottom:1px solid var(--line)}
.wrap,main{max-width:1270px;padding:0 4%;margin:auto}.row,.tools,nav{display:flex;align-items:center;gap:12px;flex-wrap:wrap}.row{justify-content:space-between;padding:22px 0 14px}
h1,h2,h3,p{margin:0}h1,h2{font-family:"Songti SC","STSong","SimSun",serif;color:var(--blue);line-height:1.4}h1{font-size:29px;letter-spacing:.06em}h2{font-size:28px;margin:6px 0 12px}h3{font-size:18px;margin:24px 0 10px;border-left:4px solid var(--jade);padding-left:10px;line-height:1.35}
small,.hint,aside p{font-size:13px;color:#73685b}.row a,.row button{font-size:14px;color:var(--jade)}.tools{gap:9px}.tools input,.tools select{min-width:0;border:1px solid #d6ccc2;border-radius:2px;padding:9px 13px;height:47px}.tools input{flex:1 1 320px}.tools select{width:210px}.tools button{border:1px solid var(--line);height:45px}nav{gap:5px;padding:11px 0 13px;font-size:14px}nav button:nth-child(2){color:var(--jade);font-weight:650}
main{display:grid;grid-template-columns:260px minmax(0,1fr);gap:4%}aside{padding:20px 13px 35px 0;position:sticky;top:0;max-height:100vh;overflow:auto;border-right:1px solid var(--line)}aside p{padding-left:10px}aside strong{display:block;color:#756b61;font-size:12px;letter-spacing:.12em;margin:15px 10px 4px}aside button{display:block;text-align:left;width:100%;line-height:1.5;font-size:14px;padding:9px 10px}aside button[aria-pressed=true]{border-left:3px solid var(--jade)}
article{min-width:0;padding:26px 0 80px}article b{color:var(--jade);font-size:13px;letter-spacing:.05em}section{border-radius:8px;background:#f1f8f7;padding:14px 19px;margin-top:16px;font-size:14px}section p+p{margin-top:6px}section span{font-weight:600;color:#97472c;margin-right:12px}label{cursor:pointer;display:flex;align-items:flex-start;gap:10px;padding:5px 0}input[type=checkbox]{width:17px;height:17px;flex-shrink:0;accent-color:var(--jade);margin:5px 0}label:has(:checked){color:#7f6343}
details{border-block:1px solid var(--line);padding:12px 0;margin-top:16px}summary{font-weight:600;cursor:pointer;color:var(--jade)}ol{padding-left:26px}li{padding-left:4px;margin:9px 0}li::marker{color:var(--jade)}
.source{display:grid;grid-template-columns:26px 1fr 20px;gap:7px;align-items:start;padding:12px 0;border-bottom:1px solid var(--line);font-size:14px;line-height:1.7}.source small{font-variant-numeric:tabular-nums}.source em{font-style:normal}.source span{color:var(--blue)}mark{background:#fff0b1;color:inherit}footer{margin-top:20px;color:#746a60;font-size:13px}
@media(max-width:760px){main{display:block}.wrap,main{padding:0 5%}aside{position:static;max-height:210px;border-right:0;border-bottom:1px solid var(--line);padding:10px 0}aside button{width:auto;display:inline-block}aside strong{display:none}h1{font-size:24px}h2{font-size:22px}.row{gap:6px;padding-top:14px}nav{gap:1px}nav button{padding:5px 7px}.tools select{flex:1}article{padding-top:16px}}
@media print{aside,nav,.tools,.row div,summary{display:none}main{display:block}body{font-size:11pt}.source,label,li{break-inside:avoid}h3{break-after:avoid}details:not([open])>*{display:block}}
.row .actions{display:flex;flex-wrap:wrap;align-items:center;gap:10px 18px}
.actions a.feature{display:inline-block;background:#893c25;color:white;font-weight:600;padding:8px 15px;border-radius:3px}
.actions a.feature:hover{background:#672a1b;text-decoration:none}
@media(max-width:760px){.row .actions{gap:6px 14px}.actions a.feature{width:100%;text-align:center}.actions button{padding-inline:0}}
@media print{.row .actions{display:none}}
.tools label{align-items:center;padding:0;gap:7px;white-space:nowrap}
.tools label input{flex:none;width:165px}.dateNote{margin:7px 0 0}
.sourceRow{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:12px;align-items:center;border-bottom:1px solid var(--line)}
.sourceRow .source{border:none;overflow-wrap:anywhere}
.sourceRow .jump{font-size:13px;min-width:68px}article .status{color:#8a4028}
@media(max-width:760px){.tools input[type=search]{flex-basis:100%}.tools select{width:145px}.tools label input{width:145px}.sourceRow{gap:6px}}
@media print{.sourceRow .jump,.dateNote{display:none}}
</style></head>
<body><noscript>请启用 JavaScript 后离线查阅专题。</noscript><header><div class="wrap"><div class="row"><h1>自然人涉税办案索引</h1><div class="actions"><a class="feature" href="../../examples/foreign-sale/brief.json" target="_blank" rel="noopener">境外售房示例输入 ↗</a><a id="catalog" href="Lean定理库.html">定理查阅</a><button id="print">打印本专题</button></div></div>
<div class="tools"><input type="search" maxlength="160" id="q" aria-label="检索专题" placeholder="检索场景、凭证、法规或文号，例如 六年规则、外籍、满五唯一"><select id="tax" aria-label="按税种筛选"><option value="">全部税种</option></select><label>业务日<input type="date" id="asof" min="0001-01-01" max="9999-12-31" aria-describedby="periodHelp"></label><button id="reset">清除筛选</button></div>
<p id="periodHelp" class="hint dateNote">按业务日（YYYY-MM-DD）筛选模块收录期间，含首尾两日。未填时显示全部期间。各条法规的施行日和适用条件需另核。</p>
<nav id="groups" aria-label="专题分组"></nav></div></header>
<main><aside id="list" aria-label="专题目录"></aside><article id="detail" aria-label="审查要点与法源"></article></main>
<script>
const [items,taxes]=__DATA__;
const $=id=>document.getElementById(id),q=$('q'),tax=$('tax'),list=$('list'),detail=$('detail');
const esc=t=>String(t).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const groups=['全部专题',...new Set(items.map(d=>d.group))],checks=new Set();
let group=groups[0],active=0,words=[];
taxes.forEach((t,i)=>tax.add(new Option(t.tax,i)));
const norm=s=>s.normalize('NFKC').toLowerCase().replace(/\s/g,'');
function mark(t){
 if(!words.length)return esc(t);
 const exp=new RegExp('('+words.map(w=>w.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')).join('|')+')','ig');
 return t.split(exp).map((s,i)=>i%2?'<mark>'+esc(s)+'</mark>':esc(s)).join('');
}
const asof=$('asof');
const within=d=>!asof.validity.badInput&&asof.validity.valid&&(!asof.value||(d.start<=asof.value&&(!d.end||d.end>=asof.value)));
function catalogLink(d,ref){
 const params=new URLSearchParams({module:d.module,version:d.version});
 if(asof.value)params.set('on',asof.value);
 if(ref)params.set('ref',String(ref));
 return 'Lean定理库.html#'+esc(params.toString());
}
const versions=new Map();
for(const d of items)versions.set(d.module,(versions.get(d.module)||0)+1);
function show(){
 const d=items[active];
 $('catalog').href='Lean定理库.html'+(asof.value?'#on='+asof.value:'');
 if(!d){detail.innerHTML='<h2>没有匹配的专题</h2><p>试试更短的关键词，或清除筛选后重新查找。未列入索引的情形需另行查证。</p>';return}
 const ts=d.taxes.filter(i=>tax.value===''||+tax.value===i).map(i=>taxes[i]);
 const period=d.start+' 至 '+(d.end||'未设截止日');
 const version=versions.get(d.module)>1?'模块 v'+esc(d.version)+'　·　':'';
 detail.innerHTML='<b>'+esc(d.group)+'　/　'+esc(d.short)+'</b><h2>'+mark(d.title)+'</h2>'+
 '<p class="hint">'+version+'收录期间 '+esc(period)+'　·　资料核对日 '+esc(d.check)+'　<a href="'+catalogLink(d)+'">查看本专题定理 →</a></p>'+
 '<p class="hint status">'+(asof.value?'业务日 '+asof.value+'　·　':'')+'尚未完成独立法律复核。'+(asof.value>d.check?'业务日晚于资料核对日，请先查后续修订。':'请按所属期与交易地核对具体条款。')+'</p>'+
 '<section><b>适用范围与另查事项</b><p>'+mark(d.limits)+'</p></section>'+
 (ts.length?'<h3>按税种核对当事人</h3>'+ts.map(t=>'<p><b>'+mark(t.tax)+'</b>　'+mark(t.role)+'。'+mark(t.ask)+'</p>').join(''):'')+
 (d.evidence.length?'<h3>建议调取的材料</h3><p class="hint">勾选已核对的材料，刷新页面后清空。清单仅供取证参考。</p>'+d.evidence.map((e,i)=>'<label><input type="checkbox" value="'+active+'-'+i+'" '+(checks.has(active+'-'+i)?'checked':'')+'><span>'+mark(e)+'</span></label>').join(''):'')+
 '<details '+(words.length?'open':'')+'><summary>审查要点与依据对照　'+d.notes.length+' 项</summary><p class="hint">以下为登记资料摘要，具体表述以原文为准。</p><ol>'+d.notes.map(n=>'<li>'+mark(n)+'</li>').join('')+'</ol></details>'+
 '<h3>法规与参考资料　'+d.law.length+' 条</h3><p class="hint">点文件名联网读原文，点“查定理”离线查看直接标注该资料的命题。问答、解读与案例仅供参考。</p>'+
 d.law.map(([name,url],i)=>'<div class="sourceRow"><a class="source" target="_blank" rel="noopener noreferrer" href="'+esc(url)+'"><small>'+String(i+1).padStart(2,'0')+'</small><span>'+mark(name)+'</span><em>↗</em></a><a class="jump" href="'+catalogLink(d,i+1)+'" aria-label="查询资料 '+(i+1)+' 的直接关联定理">查定理 →</a></div>').join('')+
 '<footer>本页仅整理已收录的有限场景，未穷尽涉税事项。缺少事实或依据时，应补充调查后再作判断。</footer>';
}
function render(keep=false){
 words=[...new Set(q.value.trim().replace(/(外籍|外国)雇员/g,'外籍').replace(/([0-9]+) 天/g,'$1天').split(/\s+/).filter(Boolean))];
 $('groups').innerHTML=groups.map((g,i)=>'<button data-group="'+i+'" aria-pressed="'+(group===g)+'">'+esc(g)+'</button>').join('');
 const hits=items.map((d,i)=>{
 const ts=d.taxes.map(j=>taxes[j]),base=norm([d.module,d.short,d.title,...d.keys,...ts.map(t=>t.tax)].join('|'));
 const primary=norm([d.short,d.title,...d.keys,...d.law.map(l=>l[0])].join('|'));
 const all=norm([base,d.group,d.limits,...d.notes,...d.evidence,...d.law.map(l=>l[0]),...ts.flatMap(t=>[t.role,t.ask,...t.signals])].join('|'));
 return {i,d,score:words.reduce((a,w)=>a+(primary.includes(norm(w))?3:base.includes(norm(w))?2:all.includes(norm(w))?1:-1000),0)};
 }).filter(({d,score})=>score>=0&&within(d)&&(group===groups[0]||group===d.group)&&(tax.value===''||d.taxes.includes(+tax.value)));
 if(keep!==true||!hits.some(x=>x.i===active))active=hits.slice().sort((a,b)=>b.score-a.score)[0]?.i??-1;
 let prev='';
 list.innerHTML='<p aria-live="polite">找到 '+hits.length+' 个专题</p>'+hits.map(({d,i})=>{
 const h=prev!==d.group?'<strong>'+esc(d.group)+'</strong>':'';prev=d.group;
 return h+'<button data-index="'+i+'" aria-pressed="'+(active===i)+'">'+mark(d.short)+(versions.get(d.module)>1?' · v'+esc(d.version):'')+'</button>'
 }).join('');
 list.scrollTop=0;show();
 const focus=list.querySelector('[aria-pressed="true"]');
 if(focus)list.scrollTop=Math.max(0,focus.offsetTop-list.clientHeight/3);
}
$('groups').onclick=e=>{if(e.target.dataset.group!==undefined){group=groups[+e.target.dataset.group];render()}};
list.onclick=e=>{const b=e.target.closest('button');if(!b)return;active=+b.dataset.index;list.querySelectorAll('button').forEach(el=>el.setAttribute('aria-pressed',el===b));show();if(detail.getBoundingClientRect().top<0)window.scrollTo(0,0)};
detail.onchange=e=>{if(e.target.checked)checks.add(e.target.value);else checks.delete(e.target.value)};
q.oninput=tax.onchange=render;asof.oninput=()=>render(true);
$('reset').onclick=()=>{q.value=tax.value=asof.value='';group=groups[0];render();q.focus()};
let opened;window.onbeforeprint=()=>{const n=detail.querySelector('details');if(n){opened=n.open;n.open=true}};
window.onafterprint=()=>{const n=detail.querySelector('details');if(n)n.open=opened};
$('print').onclick=()=>window.print();
function openTopic(){
 const params=new URLSearchParams(location.hash.slice(1));
 group=groups[0];q.value=tax.value='';
 asof.value=params.get('on')||'';
 active=items.findIndex(d=>d.module===params.get('module')&&d.version===params.get('version'));
 if(params.get('on')!==null&&params.get('on')!==asof.value){
  list.innerHTML='';detail.textContent='业务日无效，请重新填写日期或清除筛选。';return;
 }
 if(params.has('module')&&(active<0||!within(items[active]))){
  list.innerHTML='';detail.textContent='指定版本未收录或不覆盖该业务日。请更改日期或清除筛选。';return;
 }
 render(true);
}
window.addEventListener('hashchange',openTopic);openTopic();
</script></body></html>'''


def write_page(info):
    payload = json.dumps(info, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / '自然人涉税办案索引.html').write_text(PAGE.replace('__DATA__', payload), encoding='utf-8')


if __name__ == '__main__':
    try:
        info = assemble()
    except ll.Stop as exc:
        raise SystemExit(exc.data['detail'])
    write_page(info)
    print(f'{len(info[0])} 个专题，{len(info[1])} 个税种，{sum(len(x["law"]) for x in info[0])} 条参考资料。')
