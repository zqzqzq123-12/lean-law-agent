"""生成离线定理库。逐条复用只读 show 查询，页面不执行 Lean。"""
from argparse import Namespace
from contextlib import closing
from pathlib import Path
import json
import sqlite3
import sys

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / 'build' / 'catalog'
sys.path.insert(0, str(BASE / 'scripts'))
import theorems as catalog


# 只为人工逐项核对过的组合提供阅读提示。每行须同时满足：
#   该条定理已有的全部指定法源编号，原命题显式引用的定义之一，原模块解说的开头。
# 编号仅是所在模块法源表的序号。这里不创建定理与法条的关联。
EXCERPTS = {
    'cn.ind.performance': [
        ((1,), 'domestic', '实施条例第三条，个人境内劳务'),
        ((1,), 'failsForeignSource', '第四条的境外来源条件'),
        ((2,), 'mayTax', '协定居民与活动范围由外部核定'),
    ],
    'cn.ind.penalty': [
        ((1,), 'rateOK implied', '税务机关先定性'),
        ((1,), 'implied', '罚款除以倍数'),
    ],
    'cn.pit.correction': [
        ((1,2,3), 'balance reconcile', '先算更正后的最终应纳税额减去平时预缴'),
        ((4,5), 'lateFee overdueDays', '征管法第三十二、五十二条及细则第七十五条'),
    ],
    'cn.ind.repurchase_return': [
        ((1,), 'balance', '已触发且实收额已核的，向主管税务机关主动缴回'),
        ((1,), 'next15 nominalDate', 'nominalDate 以事由发生月为基准'),
        ((1,7,8), 'timing', '实施细则第一百零九条有其适用范围'),
    ],
    'cn.pit.wage': [
        ((4,5), 'allowance assess', '2020年第13号公告自2020年7月1日起施行'),
        ((6,7), 'allowance assess', '2020年第19号公告自2021年起施行'),
        ((2,3), 'tax100', 'taxable 减除免税收入'),
        ((2,), 'current', 'current 从累计减免前税额中减'),
    ],
    'cn.pit.platform': [
        ((1,2), 'advance', 'advance 遇到核实无收入的整月'),
        ((1,3,4), 'tax10000', 'tax10000 按表一'),
        ((1,2,3), 'payable', 'payable 减去本段累计减免税额'),
    ],
    'cn.pit.residence': [
        ((1,), 'residentStatus', '个税法第一条规定有住所或累计满183天'),
        ((2,), 'residentStatus', '实施条例第二条要求按习惯性居住'),
    ],
    'cn.pit.bonus': [
        ((1,2), 'bonusTax100 bracket', '第30号公告第一条及月表对应'),
        ((4,), 'annualTax100', '个税法第三、六条与税率表一对应'),
        ((1,4), 'compareTax', '个税法第二、六、十一条及第30号公告第二条对应'),
    ],
    'cn.pit.comprehensive': [
        ((1,), 'incomeAmount', '个税法第六条对应 incomeAmount'),
        ((1,), 'taxHundredths', '个税法第三条和税率表一对应 taxHundredths'),
    ],
    'cn.pit.employers': [
        ((2,), 'gap', '61号公告第六条按每家单位'),
        ((1,), 'annualBase gap', '个税法第六条按同一居民个人'),
    ],
    'cn.pit.family': [
        ((4,), 'childFen monthsFrom', '操作办法第三条第一、七项对应'),
        ((2,4), 'elderFen elderMonths', '暂行办法第二十二、二十三条和操作办法第三条第六项'),
        ((6,), 'sharedMonthly', '2023年第14号公告第二、三项对应'),
        ((2,4), 'rentFen', '暂行办法第十七至十九条和操作办法第三条第五项'),
        ((2,4), 'loanFen', '暂行办法第十四至十六条和操作办法第三条第四项'),
        ((2,), 'housingFen', '暂行办法第十八、二十条对应 housingFen'),
    ],
    'cn.pit.settlement': [
        ((2,), 'settlement', '第57号令第三、四条对应 settlement'),
    ],
    'cn.pit.education': [
        ((1,2), 'studyFen coveredMonths', '暂行办法第八、九条及操作办法第三条'),
        ((1,2), 'certFen', '暂行办法第八、十条及操作办法第三、十三条'),
        ((7,), 'certFen', '重庆典型案例三仅核对'),
    ],
    'cn.pit.medical': [
        ((2,), 'deductible', 'personal 和 accumulate 按医保系统归属年度'),
        ((3,4), 'amountFor', 'amountFor 按亲属关系和申报选择'),
        ((11,), 'annual', '2025年上海税务算例中夫妻'),
    ],
    'cn.pit.pension': [
        ((4,5), 'access', '先行启动信息与人社部发〔2024〕87号第一条对应'),
    ],
    'cn.pit.withholding': [
        ((1,), 'net100', '第八条对应 net100'),
        ((1,2), 'labor10000', '表二对应 labor10000'),
    ],
    'cn.ind.crossborder': [
        ((2,3), 'priorSix consecutive scope', '实施条例第四条和2019年第34号公告第一项对应'),
        ((2,4), 'domesticSource', '实施条例第三条、2019年第35号公告第一项对应'),
        ((2,4), 'allocated', '实施条例第五条和2019年第35号公告第二项对应'),
        ((1,4,6), 'nonresidentTax tax100 result', '个税法第三、六、十一条及2019年第35号公告第三项对应'),
        ((8,), 'allowanceCompatible', '2023年第29号公告对应 allowanceCompatible'),
    ],
    'cn.ind.foreign_credit': [
        ((1,2), 'assess', '个税法第七条及条例第二十至二十二条'),
        ((3,), 'share limit', '第3号公告第二、三条对应'),
        ((2,3), 'useNow eligible draw settle', '条例第二十一条及第六条对应'),
    ],
    'cn.ind.customs': [
        ((2,), 'allowance luggage', '办法第十一、十二、二十、二十一条对应'),
        ((3,4), 'shopWithin', '第7号公告及第19号公告对应'),
        ((2,), 'parcel', '办法第六至十、十三、二十条对应'),
        ((1,6,7,8), 'goodsTaxes', '关税法第二十三条、消费税暂行条例第九条'),
        ((7,), 'excisePayer', '消费税暂行条例第一、四条对应'),
        ((10,), 'tonnage', '船舶吨税法第一至十一条对应'),
    ],
    'cn.ind.business': [
        ((1,), 'taxHundredths', '税率表二对应 taxHundredths'),
        ((4,5), 'eligibleBase reduction', '个体工商户不区分征收方式。eligibleBase'),
    ],
    'cn.ind.housing': [
        ((3,), 'saleNet', '实施条例第十六条对应 saleNet'),
        ((9,11), 'fiveOnly', '财税字〔1999〕278号第四条及国税发〔2007〕33号第三条对应'),
    ],
    'cn.ind.relief': [
        ((1,), 'payable', '第二条列举六税两费'),
        ((1,), 'payable', '第四条准予叠加'),
    ],
    'cn.ind.subject': [
        ((1,), 'route', '企业所得税法第一条排除'),
    ],
    'cn.ind.vat': [
        ((1,3), 'threshold assess', '第10号公告第一条及增值税法第二十三条对应'),
        ((8,9,10,11), 'cityBase cityTax', '城建税法第二至五条及2021年第28、26号公告对应'),
    ],
}

# 同一计算入口可能处理不同争点。下列段落须再命中相应中文题意，
# 例如房贷月数与租贷冲突共用 housingFen，不能把冲突说明带到月数判断。
TOPICS = {
    ('cn.pit.family', '暂行办法第十八、二十条'): ('租金','租贷'),
    ('cn.pit.settlement', '第57号令第三、四条'): ('汇算差额为税额','补退差额','计算差额'),
    ('cn.pit.correction', '先算更正后的最终应纳税额'): ('收付','本金','申请金额','实缴记录'),
    ('cn.ind.crossborder', '2023年第29号公告'): ('互斥','同时选择','年内变更'),
    ('cn.ind.customs', '办法第十一、十二'): ('限额','全额','旅客','旅途','可拆分'),
    ('cn.ind.customs', '船舶吨税法'): ('执照','核验','续办'),
    ('cn.ind.relief', '第二条列举'): ('水资源税','证券交易印花税'),
    ('cn.ind.relief', '第四条准予'): ('减半至','叠加'),
    ('cn.ind.subject', '企业所得税法'): ('个人独资','境内公司自身'),
    ('cn.ind.vat', '第10号公告第一条'): ('千元','月销售额','季度销售额','月计税例外'),
}


def matched_excerpts(info):
    """按原样摘录模块登记文字。缺少任一条件或有多个候选段落时不展示。"""
    if info['law_status'] != 'direct':
        return []
    direct = {r['law_no'] for r in info['direct_laws']}
    definitions = {r['full_name'].rsplit('.',1)[-1] for r in info['definition_locations']}
    found = []
    for refs, names, start in EXCERPTS.get(info['module_id'], ()):
        if not direct.issuperset(refs) or definitions.isdisjoint(names.split()):
            continue
        if any(module == info['module_id'] and start.startswith(prefix)
               and not any(topic in (info['label'] or '') for topic in topics)
               for (module,prefix),topics in TOPICS.items()):
            continue
        matches = [(i,s) for i,s in enumerate(info['context']['mapping'],1) if s.startswith(start)]
        if len(matches) == 1:
            i,s = matches[0]
            found.append(dict(paragraph=i, numbers=list(refs), text=s))
    return found


def assemble():
    """同一次快照生成全部条目。只接受与规则、标注和别名一致的定理库。"""
    status = catalog.run(Namespace(command='stats'))
    rows, _, links, fingerprint = catalog.snapshot()
    sources = {(m['id'],m['version']):source.split('\n') for m,source,*_ in rows}
    annotations = {(m['id'],m['version']):m.get('annotations',{}) for m,*_ in rows}
    mods = []
    path = catalog.ll.library().with_name('theorems.sqlite3')
    with closing(sqlite3.connect(path.as_uri()+'?mode=ro',uri=True)) as db:
        db.row_factory = sqlite3.Row
        db.execute('BEGIN')
        digest = db.execute('SELECT content_digest FROM catalog').fetchone()[0]
        if digest != fingerprint or status['content_digest'] != fingerprint:
            raise ValueError('定理库与规则或标注版本不一致，请重建定理库。')
        for row in db.execute("SELECT * FROM modules ORDER BY module_id!='cn.ind.foreign_home',module_id,version"):
            m = dict(row)
            key = m['module_id'],m['version']
            lines = sources[key]
            m.update(items=[],definitions={},module_laws=[])
            m['terms'] = [r[0] for r in db.execute(
                'SELECT term FROM module_terms WHERE module_id=? AND version=? ORDER BY term',key)]
            for r in db.execute('SELECT full_name FROM theorems WHERE module_id=? AND version=? ORDER BY line_start',key):
                args = Namespace(name=r[0],module=key[0],version=key[1])
                info = catalog.show(db,args,rows)
                if not m['items']:
                    m['module_laws'] = info['module_laws']
                direct = info['direct_laws']
                revision, numbers = links.get(args.name, (None, None))
                expected = numbers if revision in (None,m['digest']) else None
                if args.name in annotations[key]:
                    expected = annotations[key][args.name]['laws']
                expected_status = 'unmapped' if expected is None else ('direct' if expected else 'engineering')
                if (info['law_status'] != expected_status or
                    [x['law_no'] for x in direct] != sorted(expected or []) or
                    any(x not in m['module_laws'] for x in direct)):
                    raise ValueError('本条直接法源与登记不符 '+args.name)
                item = {k:info[k] for k in ('module_id','version','full_name','label','kind','statement','proof',
                        'line_start','line_end','axiom_free','receipt_line','law_status','direct_laws','definition_locations')}
                item['module_notes'] = matched_excerpts(info)
                for loc in item['definition_locations']:
                    a,b = loc['line_start'],loc['line_end']
                    if not 1 <= a <= b < item['line_start'] <= len(lines):
                        raise ValueError('定义定位超出范围 '+args.name)
                    # 定位只来自原命题命中的名称。按同模块行号取源码，禁止跨模块猜测。
                    m['definitions'][str(a)] = '\n'.join(lines[a-1:b])
                m['items'].append(item)
            mods.append(m)
    if len(mods) != status['modules'] or sum(len(m['items']) for m in mods) != status['theorems']:
        raise ValueError('模块数或定理数与定理库不一致')
    if catalog.snapshot()[-1] != fingerprint:
        raise ValueError('生成过程中规则库发生变化，请重新生成')
    public = {k:status[k] for k in ('modules','theorems','kinds','law_coverage')}
    return mods, public


PAGE = r'''<!DOCTYPE html><html lang="zh-CN"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>自然人涉税 · Lean 定理库</title>
<style>
:root{--ink:#29271f;--soft:#746d62;--a:#97472c;--line:#ded8cf;--serif:'Songti SC','STSong','Noto Serif CJK SC',serif}
*{box-sizing:border-box}body{margin:0;background:#fbf9f5;color:var(--ink);font:15px/1.78 -apple-system,'PingFang SC',sans-serif}
main{max-width:1440px;margin:auto;padding:26px 5vw 45px}header,nav,aside,section{min-width:0}a{color:var(--a);text-underline-offset:4px}header{display:flex;align-items:center;justify-content:space-between;flex-wrap:wrap;border-bottom:1px solid #403a34;padding:0 0 15px}header a{margin-left:20px;text-decoration:none}header span{font:600 17px var(--serif);letter-spacing:.08em}h1,h2,h3,p{margin:0}h1{font:700 32px/1.45 var(--serif);margin:26px 0 4px}h2{font:700 26px/1.43 var(--serif);margin:9px 0 14px}h3{font:700 19px/1.6 var(--serif);margin:26px 0 8px}small,.note{color:var(--soft);font-size:13px}.bar{display:flex;gap:12px;margin:20px 0;flex-wrap:wrap}input,select,button{font:inherit;color:inherit;border-radius:0}input,select{padding:9px 12px;border:1px solid #cdc6bc;background:#fff;max-width:100%}input{flex:1 1 280px}select{min-width:150px;max-width:min(100%,300px)}button{cursor:pointer;border:0;background:transparent}button:hover{color:var(--a)}.grid{display:grid;grid-template-columns:minmax(260px,32%) 1fr;border-top:1px solid var(--line)}aside{height:calc(100dvh - 268px);min-height:400px;overflow:auto;border-right:1px solid var(--line);position:sticky;top:0}aside>p{padding:9px 12px}aside button{width:100%;padding:13px 18px;text-align:left;display:block;line-height:1.6;border-top:1px solid var(--line);font-family:var(--serif);font-size:16px;font-weight:600}aside small{display:block;font-family:system-ui;font-weight:400;margin:0 0 4px}aside button.on{background:#f3e8df;box-shadow:inset 3px 0 var(--a);color:#7f351e}section{padding:20px 0 20px clamp(15px,3.8vw,66px);overflow-wrap:anywhere}pre{border-left:2px solid #b16a4f;background:#f3efe7;overflow-wrap:anywhere;white-space:pre-wrap;padding:16px 18px;font:14px/1.68 Menlo,monospace}section a{display:block;margin:8px 0;font-size:14px}details{margin-top:20px}summary{cursor:pointer;font-weight:600}section strong{color:var(--a);font-weight:500}summary::marker{color:var(--a)}@media(max-width:780px){.grid{display:block}aside{height:220px;min-height:0;border-right:0;border-bottom:1px solid #9b9386;position:static}section{padding-left:0}header a{margin:0 12px 0 0}nav{margin-top:5px}h1{font-size:26px}h2{font-size:21px}input,select{flex-grow:1}}
.bar{margin:17px 0;gap:9px}.bar input{flex:1 1 320px}.bar select{min-width:124px}.bar #mod{max-width:230px}
aside{height:calc(100dvh - 300px)}aside small{font-size:12px;color:#6b5d50}
section .law{display:grid;grid-template-columns:34px 1fr 16px;padding:9px 0;gap:5px;border-bottom:1px solid var(--line);margin:0}
.law b,.law em{font-style:normal;font-weight:500}.law b{font-variant-numeric:tabular-nums;font-size:13px;padding-top:1px}
.sourceBox{padding:13px 18px 15px;background:#f6f1e9;border-left:3px solid var(--a);margin:19px 0 15px}
.sourceBox h3{margin:0 0 5px}.sourceBox .law:last-child{border:0}details p{margin-top:9px}
.definition{margin:8px 0}.definition summary{font-size:14px;font-weight:500}.definition pre{margin:7px 0 12px}
mark{background:#fae2b4;color:#452f1b}:focus-visible{outline:2px solid var(--a);outline-offset:2px}
@media(max-width:780px){aside{height:220px}.bar #mod{max-width:100%}header nav{display:flex;flex-wrap:wrap;font-size:14px}.sourceBox{padding:12px}h1{margin-top:20px}}
header nav{display:flex;flex-wrap:wrap;align-items:center;gap:8px 20px}header nav a{margin:0}
header .feature{display:inline-block;background:#893c25;color:white;font-weight:600;padding:8px 15px;border-radius:3px}
header .feature:hover{background:#672a1b}header nav a:not(.feature):hover{text-decoration:underline}
.extract{margin:12px 0 0;padding:12px 14px;background:#fffdf9;border:1px solid var(--line);font-size:14px}
.extract summary{color:#753724}.extract p{margin:6px 0}.extract blockquote{margin:10px 0 0}.extract small{display:block;color:var(--a)}
@media(max-width:780px){header nav{gap:6px 14px;width:100%}header .feature{width:100%;text-align:center}}
.dateBar{display:flex;align-items:center;gap:8px 18px;flex-wrap:wrap;margin:8px 0 16px}
.dateBar label{display:flex;align-items:center;gap:8px;white-space:nowrap}.dateBar input{flex:none;width:166px}
.dateBar .note{flex:1 1 300px}.dateBar label[hidden]{display:none}
.dateBar select{max-width:min(32vw,410px)}.status{color:#8a4028;margin:4px 0}
.bar{margin-bottom:9px}.bar #mod{flex:1 1 196px}
aside{height:calc(100dvh - 344px)}.law > span{overflow-wrap:anywhere}
@media(max-width:780px){aside{height:220px}.dateBar label{width:100%}.dateBar select{max-width:calc(100% - 50px);min-width:0}.dateBar input{flex:1}.bar #mod{max-width:100%}.dateBar{gap:8px}}
</style></head>
<body><main><noscript>请启用 JavaScript 后离线检索定理。</noscript><header><span>自然人涉税研究资料</span><nav><a class="feature" href="../../examples/foreign-sale/brief.json" target="_blank" rel="noopener">境外售房示例输入 ↗</a><a id="guide" href="自然人涉税办案索引.html">办案索引</a></nav></header>
<h1>自然人涉税 Lean 定理库</h1>
<p class="note" id="summary"></p>
<div class="bar">
<input type="search" id="q" maxlength="160" placeholder="争点、定理名、文号或条文，如个税法第1条" aria-label="搜索定理">
<select id="scope" aria-label="检索范围"><option value="">综合检索</option><option value="direct">只查直接法源</option><option value="defs">只查定义名</option><option value="excerpts">查模块解说摘录</option><option value="refs">查模块资料</option></select>
<select id="law" aria-label="法源标注"><option value="">全部标注</option><option value="direct">有直接标注</option><option value="engineering">工程断言</option><option value="unmapped">待标注法源</option></select>
<select id="kind" aria-label="证明类别"><option value="">全部类型</option><option value="parameterized">带参数的声明</option><option value="assertion">其他断言</option></select>
<select id="mod" aria-label="模块"><option value="">全部模块</option></select><button id="reset">重置</button></div>
<div class="dateBar">
<label>业务日<input type="date" id="asof" min="0001-01-01" max="9999-12-31" aria-describedby="periodHelp"></label>
<label id="byRef" hidden>依据<select id="ref" aria-label="按本模块直接标注的资料筛选"></select></label>
<p id="periodHelp" class="note">业务日（YYYY-MM-DD）仅筛选模块收录期间，含首尾两日。各条法规的施行日和适用条件需另核。</p></div>
<div class="grid"><aside id="list" aria-label="匹配定理"></aside><section id="detail" aria-label="定理内容与依据"></section></div></main>
<script>
const mods=__DATA__,statusData=__STATS__,lawIndex=__LAW_INDEX__;
const $=id=>document.getElementById(id),q=$('q'),kind=$('kind'),mod=$('mod'),law=$('law'),scope=$('scope'),list=$('list'),detail=$('detail');
const esc=s=>String(s??'').replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const normal=s=>String(s??'').normalize('NFKC').toLowerCase().replace(/\s+/g,'');
const type=t=>t.kind==='parameterized'?'带参数的声明':'其他断言';
const badge={direct:'有直接标注',engineering:'工程断言',unmapped:'待标注法源'};
const coverage=statusData.law_coverage;
const asof=$('asof'),ref=$('ref');
const within=m=>asof.validity.valid&&(!asof.value||(m.effective_from<=asof.value&&(!m.effective_to||m.effective_to>=asof.value)));
function updateRefs(){
 $('byRef').hidden=mod.value==='';
 ref.replaceChildren(new Option('本模块全部资料',''));
 if(mod.value!==''){
  const m=mods[Number(mod.value)];
  for(const r of m.module_laws){
   const count=m.items.filter(t=>t.direct_laws.some(d=>d.law_no===r.law_no)).length;
   ref.add(new Option(String(r.law_no).padStart(2,'0')+' · '+count+' 条　'+r.article,String(r.law_no)));
  }
 }
}
$('summary').textContent=statusData.modules+' 个模块　·　'+statusData.theorems+' 条登记记录　·　'+(statusData.kinds.parameterized||0)+' 条带参数的声明　·　'+(statusData.kinds.assertion||0)+' 条其他断言，含算例和边界检查。直接标注 '+coverage.direct+' 条，工程断言 '+coverage.engineering+' 条，待标注 '+coverage.unmapped+' 条。';
const versions=new Map();
for(const m of mods)versions.set(m.module_id,(versions.get(m.module_id)||0)+1);
mods.forEach((m,i)=>mod.add(new Option(m.title+(versions.get(m.module_id)>1?' · v'+m.version:''),String(i))));
// 条号命中范围由生成器调用命令行检索器计算。多词查法源时，所有词须落在同一条登记资料。
function lawToken(word){
 const raw=word.replace(/[《》]/g,'').replaceAll('个税法','个人所得税法');
 const m=raw.match(/^(.*?)第([1-9][0-9]{0,2}|[零一二三四五六七八九十百]+)条$/);
 return m?{title:m[1],number:lawIndex.numbers[m[2]]||Number(m[2])}:{raw};
}
function lawMatch(term,r){
 const source=lawIndex.sources[r.article];
 // 与命令行相同，个税法实施条例的标题包含个税法全称，二者条号不能混用。
 if((term.title??term.raw).endsWith('个人所得税法')&&source.title.includes('个人所得税法实施条例'))return false;
 if('number' in term)return source.title.includes(term.title)&&source.articles.includes(term.number);
 return term.raw!==''&&(source.title.includes(term.raw)||normal(r.url).includes(term.raw));
}
const matchesSource=(terms,r)=>terms.every(term=>lawMatch(term,r));
const items=mods.flatMap((m,i)=>m.items.map(t=>({m,t,i,
 main:normal([t.label,t.full_name].join('|')),
 defs:normal(t.definition_locations.map(l=>l.full_name).join('|')),
 excerpts:normal(t.module_notes.map(n=>n.text).join('|')),
 code:normal(t.statement+'|'+t.proof),context:normal([m.title,m.module_id,...m.terms].join('|'))})));
let words=[],lawWords=[],articleWords=[],pattern;
function mark(s){
 if(!pattern)return esc(s);
 return String(s??'').split(pattern).map((w,i)=>i%2?'<mark>'+esc(w)+'</mark>':esc(w)).join('');
}
function links(refs){
 return refs.map(r=>{
 const matched=articleWords.length&&matchesSource(articleWords,r);
 const label='<b>'+esc(String(r.law_no).padStart(2,'0'))+'</b><span>'+(matched?'<mark>'+esc(r.article)+'</mark>':mark(r.article))+'</span>';
 return /^https?:\/\//i.test(r.url)?'<a class="law" href="'+esc(r.url)+'" target="_blank" rel="noopener noreferrer">'+label+'<em>↗</em></a>':'<div class="law">'+label+'</div>';
 }).join('');
}
function extracts(t){
 if(!t.module_notes.length||t.law_status!=='direct')return '';
 return '<details class="extract" open><summary>模块解说摘录</summary><p class="note">以下摘自所属模块的登记说明，仅供理解计算口径。引用时请核对上列法源原文。</p>'+
 t.module_notes.map(n=>'<blockquote><small>模块说明第 '+n.paragraph+' 段　·　对照资料 '+n.numbers.map(x=>String(x).padStart(2,'0')).join('、')+'</small>'+mark(n.text)+'</blockquote>').join('')+'</details>';
}
function basis(t){
 if(t.law_status==='direct'&&t.direct_laws.length)
  return '<h3>本条直接标注的法源</h3><p class="note">编号沿用所属模块的资料顺序。点击联网查看原文，适用条款与案件事实仍须核对。</p>'+links(t.direct_laws)+extracts(t);
 return t.law_status==='engineering'?'<h3>工程断言</h3><p>本条用来检验实现或计算边界，未单独列示法源。</p>':'<h3>法源待标注</h3><p>本条尚未登记直接依据。引用前请逐项核对适用条款。</p>';
}
function definitions(t,m){
 const locations=t.definition_locations;
 if(!locations.length)return '<p class="note">本条原命题未定位到同一命名空间内显式引用的定义。</p>';
 return '<h3>原命题显式引用的定义</h3><p class="note">仅列同一模块、同一命名空间内匹配的定义名。展开查看登记源码。此处未追踪间接依赖。</p>'+
 locations.map(l=>'<details class="definition" '+(scope.value==='defs'?'open':'')+'><summary>'+mark(l.full_name)+'　<small>'+(l.private?'私有定义　':'')+'第 '+l.line_start+'–'+l.line_end+' 行</small></summary><pre>'+esc(m.definitions[String(l.line_start)])+'</pre></details>').join('');
}
function guideLink(m){
 const params=new URLSearchParams({module:m.module_id,version:m.version});
 if(asof.value)params.set('on',asof.value);
 return '<a href="自然人涉税办案索引.html#'+esc(params.toString())+'">查看本专题的适用范围与取证清单 →</a>';
}
function show(k){
 const item=items[k];
 if(!item&&mod.value!==''&&!within(mods[Number(mod.value)])){detail.textContent='该模块不覆盖所选业务日。请更改日期或选择其他版本。';return}
 if(!item&&ref.value){detail.innerHTML='<h2>该资料没有匹配的直接标注</h2><p>'+esc(ref.selectedOptions[0].textContent)+'</p><p class="note">可在上方切换依据或清除其他条件。模块列入的参考资料不一定有单独标注的定理。</p>'+guideLink(mods[Number(mod.value)]);return}
 if(!item){detail.innerHTML='<h2>没有匹配的定理</h2><p>请缩短关键词，或重置筛选条件。只查直接法源时，工程断言和待标注条目均不列入结果。</p>';return}
 const {t,m}=item;
 detail.innerHTML='<strong>'+type(t)+'　/　'+esc(m.module_id)+(versions.get(m.module_id)>1?'　·　v'+esc(t.version):'')+'</strong><h2>'+mark(t.label||t.full_name)+'</h2>'+
 '<p class="note">'+mark(t.full_name)+'　·　登记源码第 '+t.line_start+'–'+t.line_end+' 行</p>'+
 '<p class="note">收录期间 '+esc(m.effective_from)+' 至 '+esc(m.effective_to||'未设截止日')+'　·　资料核对日 '+esc(m.checked_on)+'</p>'+
 '<p class="note status">尚未完成独立法律复核。'+(asof.value>m.checked_on?'业务日晚于资料核对日，请先查后续修订。':'')+'</p>'+
 '<div class="sourceBox">'+basis(t)+'</div>'+
 '<h3>命题</h3><pre>'+mark(t.statement)+'</pre>'+definitions(t,m)+
 '<details open><summary>证明</summary><pre>'+mark(t.proof)+'</pre></details><p class="note">'+(t.axiom_free?'核验记录显示该声明不依赖公理。':'本条未收录完整的公理检查。')+'形式核验仅涉及命题和证明，法律含义需另行复核。</p>'+
 '<h3>所属规则</h3><p>'+mark(m.title)+'</p>'+
 guideLink(m)+
 '<details '+(scope.value==='refs'?'open':'')+'><summary>模块参考资料　'+m.module_laws.length+' 条</summary><p class="note">此处列出整个模块的资料，仅供进一步核查。逐条标注情况请以上方说明为准。</p>'+links(m.module_laws)+'</details>'+
 '<details><summary>Lean 核验记录</summary><pre>'+esc(m.lean_version)+'\n'+esc(t.receipt_line)+'\n'+esc(m.digest)+'</pre></details>';
 for(const a of list.querySelectorAll('button')){a.classList.toggle('on',Number(a.dataset.key)===k);a.setAttribute('aria-pressed',Number(a.dataset.key)===k)}
}
function rank(item){
 const {main,context,defs,code,i,t}=item;
 if(!within(item.m)||ref.value&&!t.direct_laws.some(d=>d.law_no===Number(ref.value)))return -1;
 if(kind.value&&t.kind!==kind.value||mod.value!==''&&+mod.value!==i||law.value&&t.law_status!==law.value)return -1;
 const sources=ref.value?t.direct_laws.filter(d=>d.law_no===Number(ref.value)):t.direct_laws;
 if(scope.value==='direct')return sources.some(r=>matchesSource(lawWords,r))?1:-1;
 if(scope.value==='refs')return item.m.module_laws.some(r=>matchesSource(lawWords,r))?1:-1;
 if(scope.value){const text=item[scope.value];return text&&words.every(w=>text.includes(w))?1:-1}
 if(articleWords.length&&!sources.some(r=>matchesSource(articleWords,r)))return -1;
 let score=0;
 for(const [j,w] of words.entries()){
  if('number' in lawWords[j])score+=12;
  else if(main.includes(w))score+=20;
  else if(sources.some(r=>lawMatch(lawWords[j],r)))score+=12;
  else if(defs.includes(w))score+=8;
  else if(code.includes(w))score+=4;
  else if(item.excerpts.includes(w))score+=2;
  else if(context.includes(w))score++;
  else return -1;
 }
 return score;
}
function render(){
 $('guide').href='自然人涉税办案索引.html'+(asof.value?'#on='+asof.value:'');
 const tokens=q.value.trim().replace(/(外籍|外国)雇员/g,'外籍').replace(/([0-9]+) 天/g,'$1天').split(/\s+/).filter(Boolean);
 words=tokens.map(normal);
 lawWords=words.map(lawToken);
 articleWords=lawWords.some(w=>'number' in w)?lawWords.filter(w=>'number' in w||/(法|条例|细则)$/.test(w.raw)):[];
 pattern=tokens.length?new RegExp('('+tokens.map(w=>w.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')).join('|')+')','ig'):null;
 const hits=items.map((item,k)=>({k,t:item.t,score:rank(item)})).filter(x=>x.score>=0).sort((a,b)=>b.score-a.score);
 const hint=scope.value==='refs'?'　按模块资料查找':articleWords.length&&(!scope.value||scope.value==='direct')?'　条号按直接标注的资料检索，含合并列示的条文范围。':'';
 list.innerHTML='<p class="note" aria-live="polite">'+hits.length+' 条匹配'+hint+'</p>'+hits.map(({t,k})=>'<button data-key="'+k+'"><small>'+badge[t.law_status]+'　·　'+esc(t.module_id)+'</small>'+mark(t.label||t.full_name)+'</button>').join('');
 list.scrollTop=0;show(hits[0]?.k);
}
list.onclick=e=>{const b=e.target.closest('button');if(b){show(Number(b.dataset.key));if(detail.getBoundingClientRect().top<0)window.scrollTo(0,0)}};
kind.onchange=law.onchange=scope.onchange=q.oninput=asof.oninput=ref.onchange=render;
mod.onchange=()=>{updateRefs();render()};
function reset(){kind.value=law.value=mod.value=scope.value=q.value=asof.value='';updateRefs()}
$('reset').onclick=()=>{reset();render();q.focus()};
function openModule(){
 const params=new URLSearchParams(location.hash.slice(1));
 const index=mods.findIndex(m=>m.module_id===params.get('module')&&m.version===params.get('version'));
 reset();asof.value=params.get('on')||'';
 if(index>=0){mod.value=String(index);updateRefs()}
 ref.value=params.get('ref')||'';
 if((params.has('on')&&asof.value!==params.get('on'))||(params.has('module')&&index<0)||(params.has('ref')&&ref.value!==params.get('ref'))){
  list.innerHTML='';detail.textContent='指定日期、模块版本或资料编号无效。请核对链接或重置筛选。';return;
 }
 render();
}
window.addEventListener('hashchange',openModule);openModule();
</script></body></html>'''


def payload(d):
    return json.dumps(d,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')


def law_index(mods):
    """直接复用 CLI 解析合并条号、区间和文号。只索引登记资料，不给定理添加法源。"""
    sources = {}
    for m in mods:
        for r in m['module_laws']:
            title = r['article']
            if title not in sources:
                sources[title] = {
                    'title': catalog.norm(title).replace('《', '').replace('》', ''),
                    'articles': [n for n in catalog.ARTICLES.values()
                                 if catalog.law_match(f'第{n}条', title, r['url'])],
                }
    return dict(numbers=catalog.ARTICLES, sources=sources)


def write_page(mods, status):
    html = (PAGE.replace('__STATS__', payload(status))
            .replace('__LAW_INDEX__', payload(law_index(mods)))
            .replace('__DATA__', payload(mods)))
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'Lean定理库.html').write_text(html, encoding='utf-8')


if __name__ == '__main__':
    try:
        mods, status = assemble()
    except catalog.ll.Stop as exc:
        raise SystemExit(exc.data['detail'])
    write_page(mods, status)
    print(json.dumps(status, ensure_ascii=False))
