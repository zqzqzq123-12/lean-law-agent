#!/usr/bin/env python3
"""Assemble reviewed rule snapshots and an agent-written claim, check, then publish one case.
The calling skill reads the natural language and reviews the law. Never run untrusted Lean.
"""
import sys, os, re, json, shutil, tempfile, argparse, hashlib, sqlite3, subprocess
from pathlib import Path
from datetime import date
from urllib.parse import urlsplit
sys.dont_write_bytecode = True
import lean_law as ll
import tax_evidence as ev
import tax_review as review
from decimal import Decimal

def digest(b):
    return hashlib.sha256(b).hexdigest()

def write_json(p,x):
    p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n',encoding="utf-8")

def read(p):
    return json.loads(p.read_text(encoding="utf-8"),object_pairs_hook=ll.unique)

def check(ok,text):
    if not ok: raise ValueError(text)

def clean(s):
    return isinstance(s,str) and s.strip() and not re.search(r'[\x00-\x1f]',s)

_PLACE = r'(?:境外|海外|国外|外国|[a-z甲乙丙丁某]国|美国|英国|加拿大|日本|澳大利亚|新加坡|法国|德国|香港|澳门|台湾)'
_HOME = r'(?:不动产|公寓|住宅|别墅|住房(?!补贴|贷款|租金)|房屋|房产(?!税)|房子|套房|房(?!产税|贷|款|租|价|东|补))'
_ABROAD_HOME = re.compile(
    # Bind the place to the property. An employer, account or nationality is not a location.
    rf'{_PLACE}(?:各|还)?(?:持有|拥有|有|出售|转让|卖掉|卖出|卖|售|购入|购买|买)?了?的?'
    rf'(?:这|那)?(?:[一二两三四五六七八九十\d]*[套处栋幢])?(?:自住|二手|唯一)?{_HOME}'
    rf'|{_HOME}的?(?:所在地|坐落地|位置)?(?:位于|坐落[在于]?|在|是|为|地处){_PLACE}'
    rf'|(?:位于|坐落[在于]|地处){_PLACE}[\u4e00-\u9fff]{{1,5}}的(?:一套)?{_HOME}')

def _focus_hits(q, rules):
    """Keep amount, year and generic keyword matches in the wider reading list."""
    specific=re.sub(r'(?<!\d)(?:(?:19|20)\d{2}年度?|\d[\d,.]*[万亿元块])', ' ', q)
    generic={'外籍个人','外籍自然人','外籍人士','纳税人','预扣预缴','专项附加扣除',
             '按次','按期','按日','按月','按季','产权份额','合并计税'}
    primary={'居民个人':'cn.pit.residence','年度汇算':'cn.pit.settlement'}
    salient,secondary=set(),set()
    for m in rules:
        key=m['id']
        terms=m['keywords']+ll.ALIASES.get(key,[])+[key,m['title'],m['symbol']]+[x[0] for x in m['law']]
        for word in terms:
            word=re.sub(r'\s+', '', word).casefold()
            if word not in specific or primary.get(word,key)!=key:
                continue
            if word in generic:
                secondary.add(key)
            else:
                salient.add(key)
                break
    return salient,secondary

def triage(text, selected=()):
    # Local candidate retrieval only. Supplied words are neither facts nor a verdict.
    q=re.sub(r"\s+", "", text).casefold()
    abroad_home=_ABROAD_HOME.search(q)
    # Look for a separate transaction, including questions about both locations.
    other=_ABROAD_HOME.sub('；',q)
    near=r'[^，,。；;！？!?]{0,12}'
    sale=re.search(rf'(?:卖|出售|转让){near}{_HOME}|{_HOME}{near}(?:卖掉|卖了|卖出|出售|售出|转让)',other)
    purchase=re.search(rf'(?:买|购买|购入|购置){near}{_HOME}',other)
    table=read(ll.DB/'tax-map.json')
    matched=[]
    for row in table:
        words=[x for x in row['signals'] if x in q]
        if row['tax']=='城市维护建设税' and '附加' in words and '附加' not in q.replace('专项附加',''):
            words.remove('附加')
        if not words:
            if sale and '卖房' in row['signals']:
                words=[sale.group()]
            elif purchase and '买房' in row['signals']:
                words=[purchase.group()]
            elif abroad_home and row['tax']=='个人所得税':
                words=[abroad_home.group()]
        if row['tax'] in ('增值税','城市维护建设税') and '增值税' in words:
            if '增值税' not in re.sub(r'(?:不含|未含|扣除|不包括|剔除|土地)增值税','',q):
                words.remove('增值税')
        if not q or words:
            matched.append({**{k:row[k] for k in ('tax','role','ask','modules')},'matched':words})
    foreign=any(t in q for t in ('外国','外籍','非居民','境外','境内居住','协定','派驻','离境','无住所','183天','跨境','港澳台','海外','外派','国籍','驻华','入境','来华','在华工作','涉外','派往中国','非中国籍','在华居留','港澳','台湾','境外雇主','双重居民'))
    extras=['cn.pit.residence','cn.ind.crossborder'] if foreign else []
    if any(x in q for x in ('经营','个体','合伙','股东','公司','独资')): extras+=['cn.ind.subject','cn.ind.relief']
    search=ll.search(q,'CN')['candidates']
    rules=[m for m,*_ in ll.stored_rules()]
    active={m['id'] for m in rules}
    hits=list(dict.fromkeys(a['id'] for a in search if a['id'] in active)) if q else []
    priority=[]
    if abroad_home:
        foreign=True
        priority+=['cn.pit.residence','cn.ind.foreign_home','cn.ind.overseas_scope','cn.ind.foreign_credit']
    if sale or purchase:
        priority+=['cn.ind.housing']
    if foreign and re.search(r'工资|工薪|薪酬|薪资|月薪|雇主|受雇|津补贴|住房补贴|在华工作|来华工作',q):
        priority+=['cn.ind.crossborder']
    salient,secondary=_focus_hits(q,rules)
    if not abroad_home and 'cn.ind.foreign_home' not in q:
        salient.discard('cn.ind.foreign_home')
    if abroad_home and not (sale or purchase or re.search(r'境内房|国内房|契税|满五唯一|cn\.ind\.housing',other)):
        salient.discard('cn.ind.housing')
    if (sale or purchase or abroad_home) and 'cn.ind.crossborder' not in priority and 'cn.ind.crossborder' not in q:
        salient.discard('cn.ind.crossborder')
    if (sale or purchase) and not abroad_home and not re.search(r'境外来源|境外所得|六年|离境|境外股息|境外付款人|cn\.ind\.overseas_scope',q):
        salient.discard('cn.ind.overseas_scope')
    direct=[k for k in hits if k in salient]
    ranked=[k for k in direct if any(a in q for a in ll.ALIASES.get(k,()))]+direct
    if foreign:
        ranked.append('cn.pit.residence')
    if not priority and not ranked:
        ranked=extras or [k for k in hits if k in secondary]
    focus=list(dict.fromkeys(priority+ranked))[:6]
    keys=list(dict.fromkeys(focus+extras+hits+[k for row in matched for k in row['modules']]))
    needs={
        'cn.ind.housing':'先核房产坐落地、买卖双方、交易日期、持有年限和家庭住房情况。不能根据国籍、雇主或收款账户推断房产所在地。',
        'cn.ind.performance':'查表演劳务实际发生地、个人报酬归属和支付路径。中加协定另查协定居民、官方文化交流项目。2019—2020 年以外须重查版本。',
        'cn.ind.penalty':'区分已定性偷税与其他少缴。分别核对行为、处罚基数、倍数、公告列示精度及决定书金额。',
        'cn.ind.overseas_scope':'先核所得来源。无住所居民须查此前六年中断记录、支付主体及备案。境外收款账户不能代替付款人。',
        'cn.ind.foreign_home':'查房产所在国和是否直接出售，再按本人份额核实单次价款、原值、费用、折算、特殊优惠与完税凭证。',
        'cn.pit.residence':'查税收住所、纳税年度和符合计日标准的境内居住天数。国籍不直接决定身份。',
        'cn.ind.crossborder':'核对境内实际工作、收入期间、支付和负担主体、协定适用与优惠选择。境内居住日不等同于工作日。',
        'cn.pit.correction':'核对原申报结果、实退到账和已补缴金额，不能用已申请退税代替已收到退税。滞纳金另查法定期限及适用条件。',
        'cn.pit.wage':'先确定扣缴单位和预扣办法，核对当年入职月、累计工资与扣除、减免及此前预扣。',
        'cn.pit.platform':'报酬由哪个平台支付？逐月核对同一平台收入、是否中断和已扣税额。普通劳务和平台累计预扣分开。',
        'cn.ind.repurchase_return':'请区分仅撤销网签、合同解除及资格实际丧失，核对退税到账、已经缴回的款项与主管机关确认的期限。',
        'cn.ind.foreign_credit':'先核居民身份和来源国。按国别核对本年合格实缴、全球税额和前五年逐年抵免记录。',
        'cn.ind.repurchase':'同一人卖出和买入的法定时点、所在城市、各自产权份额、不含增值税价格和本人原缴税额分别是多少？',
        'cn.pit.medical':'请按患者和结算年度核对医保目录内个人自付金额、亲属关系及各方申报选择。',
        'cn.pit.education':'学历继续教育须核同一项目已占用月份。职业资格须核证书名称、取得时间及当时有效目录。',
        'cn.pit.pension':'请分清缴费或领取。核实个人养老金账户、业务时间、本年缴费凭证和已申报扣除额。',
        'cn.pit.withholding':'请分清报酬性质、同一项目当月支付记录、平台或其他特殊预扣情形。要算预扣还是年度汇算？'}
    if selected:
        focus=list(dict.fromkeys(selected))
        matched=[r for r in matched if set(r['modules']).intersection(focus)]
    return dict(focus=focus,checks={k:needs[k] for k in focus if k in needs},candidate_taxes=matched,reading_order=[k for k in keys if k in active],
                missing=[k for k in keys if k not in active],cross_border_check=foreign,
                note='自动聚焦最多六项，其余候选见 reading_order。关键词仅用于检索。逐方审查交易、法域、所得来源、有效日期及地方差异。国籍不能直接决定税收居民身份。')

def validate(d,legacy=False):
    check(isinstance(d,dict), 'brief.json 最外层必须是一个对象')
    for k in ['title','question','kind','period','as_of','decision','scope','proof_scope','checklist','analysis_title']:
        check(clean(d.get(k)), '缺少单行文本 '+k)
    check(date.fromisoformat(d['as_of']).isoformat()==d['as_of'],'as_of 请写 YYYY-MM-DD')
    check(isinstance(d.get('money',{}),dict),'money 须为金额变量与人民币元字符串的对应表')
    for var,raw in d.get('money',{}).items():
        check(re.fullmatch('amount[A-Za-z0-9_]+',var) and isinstance(raw,str)
              and re.fullmatch(r'(?:0|[1-9][0-9]{0,14})(?:\.[0-9]{1,2})?',raw),'金额应为 amountXxx 及人民币元字符串')
    check(d.get('mode') in ('verified','conditional','incomplete'), 'mode = verified / conditional / incomplete')
    check(isinstance(d.get('rules'),dict) and (d['rules'] or d['mode']=='incomplete'),'需指定规则版本')
    for key,v in d['rules'].items():
        check(re.fullmatch(r'cn\.(?:pit|ind)\.[A-Za-z0-9_.-]+',key) and clean(v) and re.fullmatch(r'[A-Za-z0-9_.-]+',v),'规则格式如 {"cn.pit.comprehensive":"1"}')
    check(isinstance(d.get('rule_dates',{}),dict),'rule_dates 应按模块列出业务日期')
    for key,when in d.get('rule_dates',{}).items():
        check(key in d['rules'] and isinstance(when,list) and when,'请为选用的规则指定交易日期列表')
        for val in when:
            check(isinstance(val,str) and date.fromisoformat(val).isoformat()==val,'日期应为 YYYY-MM-DD')
    for key,cols,low,high in [('facts',3,2,6),('reasons',2,1,4),('ledger',3,0,7)]:
        rows=d.get(key)
        check(isinstance(rows,list) and low<=len(rows)<=high,f'{key} 需 {low} 至 {high} 行')
        for row in rows:
            check(isinstance(row,list) and len(row)==cols and all(clean(c) for c in row),f'{key} 每行应有 {cols} 个非空单行字符串')
    if not legacy:ev.validate_authorities(d)
    else:
        check(all(isinstance(r,list) and len(r)==3 for r in d['citations']),'旧案引注格式异常')
    ev.validate_refs(d)
    check(isinstance(d.get('bindings'),dict) and (d['bindings'] or d['mode']=='incomplete'),'bindings 请记录关键事实与变量、单位')
    for k,v in d['bindings'].items():
        check(clean(k) and clean(v),'bindings 的键和值均为单行字符串')
    g=d.get('diagram')
    check(g is None or isinstance(g,dict),'diagram 需为图表对象')
    if g:
        check(g.get('type') in ('join','fork','compare','path','bars') and clean(g.get('title')),'请注明判断图类型和标题')
        check(isinstance(g.get('nodes'),list) and len(g['nodes'])==(4 if g['type']=='compare' else 3),'图中节点数与图型不符')
        for node in g['nodes']:
            check(isinstance(node,list) and len(node)==3 and all(clean(a) for a in node),'每个节点需三项单行文字')
        if g['type']=='bars':
            check(all(re.fullmatch(r'\{\{amount[A-Za-z0-9_]+\}\}',n[2]) for n in g['nodes']),'条形图末项须用金额变量')
            check(all(n[2][2:-2] in d.get('money',{}) for n in g['nodes']),'条形图引用的金额变量未在 money 中定义')
            check(any(Decimal(d['money'][n[2][2:-2]])>0 for n in g['nodes']),'条形图至少一项为正')
    check(len(d.get('refs',{}).get('scope',[]))<=2,'请为案情保留一至两个直接出处')
    for k in ('chapter','route','synopsis'):
        if k in d:check(clean(d[k]),'请用单行文字填写 '+k)
    check(type(d.get('before',0)) is int and 0<=d.get('before',0)<=len(d['reasons']),'before 超出理由段数')
    cols=d.get('heads',['项目','金额依据','结果'])
    check(isinstance(cols,list) and len(cols)==3 and all(clean(c) for c in cols),'请提供三列表头')
    check(clean(d.get('topic','涉税事项')) and clean(d.get('action_title','后续核对')),'请填写专题与末段题名')
    visible=[d[k] for k in ('title','kind','period','decision','scope','checklist','analysis_title')]
    visible+=cols+[d.get('topic',''),d.get('action_title',''),d.get('chapter',''),d.get('route',''),d.get('synopsis','')]
    for k in ('reasons','ledger'):
        visible.extend(s for row in d[k] for s in row if not s.startswith('http'))
    if not legacy:
        visible.append(d.get('law_title',''))
        visible.extend(row[x] for row in d['citations'] for x in ('rule','application','title','kind'))
    if g:visible.extend([g['title']]+[s for node in g['nodes'] for s in node])
    check(not any(re.search(r'(?i)\bLean\b|Lean[ 4]|公理依赖|PENDING|VERIFIED|\.lean\b|cn\.(pit|ind)\.|不构成法律意见|仅供参考|模型验证',s) for s in visible),'请将技术状态和通用免责声明移出律师正文')
    if d['mode']=='incomplete':
        check(not d.get('money'),'材料不足时不能生成金额证明')
        check(all("验证通过" not in d[k] for k in ('proof_scope','decision','scope')),'材料不足，不能写验证通过')
    for var in d.get('money',{}):
        check(any('{{'+var+'}}' in s for s in visible),'报告未引用金额变量 '+var)

def resolve_money(d):
    def convert(value):
        if isinstance(value,list):return [convert(x) for x in value]
        if isinstance(value,dict):return {k:convert(v) for k,v in value.items()}
        if isinstance(value,str):
            for k,v in d.get('money',{}).items():
                n=Decimal(v)
                display=(f'{n:,.0f}' if n==int(n) else f'{n:,.2f}')+' 元'
                value=value.replace('{{'+k+'}}',display)
            check('{{' not in value and '}}' not in value,'报告存在未绑定金额变量')
        return value
    result=convert(d)
    g=d.get('diagram') or {}
    if g.get('type')=='bars':
        result['diagram']['values']=[int(Decimal(d['money'][n[2][2:-2]])*100) for n in g['nodes']]
    return result

def markdown(d,res):
    def table(head,rows):
        def row(xs):
            return '| '+' | '.join(s.replace('|',r'\|') for s in xs)+' |'
        return '\n'.join([row(head),row(['---']*len(head))]+[row(a) for a in rows])
    md=['# '+d['title'],d['question'],'**结论**　'+d['decision'],d['scope'],'## 事实和出处',
        table(['要点','已知内容或假设','依据'],d['facts']),'## 判断理由']
    if isinstance(d['citations'][0],dict):return ev.opinion_md(d,md,table)
    def note(key):
        return ''.join(' [〔'+str(i)+'〕]('+d['citations'][i-1][1]+')' for i in d.get('refs',{}).get(key,[]))
    md += ['**'+a+'**　'+b+note('reason'+str(i+1)) for i,(a,b) in enumerate(d['reasons'])]
    if d['ledger']:md += ['## '+d['analysis_title'],table(d.get('heads',['项目','计算或核对方法','结果']),d['ledger'])]
    if d.get('diagram'):md += ['## '+d['diagram']['title']]+[' · '.join(row) for row in d['diagram']['nodes']]
    md+=['## 出处与适用依据']
    md += ['〔'+str(i+1)+'〕['+a+']('+url+')　'+why for i,(a,url,why) in enumerate(d['citations'])]
    md += ['## 经办建议',d['checklist']]
    return '\n\n'.join(md)+'\n'

def verify(d,claim,dest):
    """Use dest=None to preflight without executing Lean or writing a packet."""
    pieces,versions,modules=[],{},{}
    for key,v in d['rules'].items():
        r=ll.show_rule(key,v,None)
        meta=r['metadata']
        years=[int(y) for y in re.findall(r'(?:19|20)\d\d',d['period'])]
        explicit=d.get('rule_dates',{}).get(key,[])
        start=meta['effective_from']
        end=meta['effective_to'] or '9999-12-31'
        if d['mode']!='incomplete':
            check(explicit or years, key+' 请在 period 指定年份或提供 rule_dates')
        for val in explicit:
            if years:
                check(min(years)<=int(val[:4])<=max(years),key+' 日期不在所述年度范围')
            check(start<=val<=end, key+' 所选日期不在版本适用期间')
        if not explicit and years:
            check(min(years)>=int(start[:4]) and max(years)<=int(end[:4]),
                  key+' 所属期与规则冲突。跨期问题请按适用期拆分，并注明 rule_dates')
        src=r['source']
        # Use trusted distribution files or a separately inspected local module.
        local=ll.DB/('examples' if key=='cn.pit.residence' else 'individual' if key.startswith('cn.ind.') else 'pit')
        matches=[p for p in local.glob('*.json') if read(p)==r['metadata']]
        ok=any(p.with_suffix('.lean').read_text(encoding='utf-8')==src for p in matches)
        ref=claim.parent/'reviewed'/(key+'-'+v+'.lean')
        if not ok or ref.is_file():
            check(ref.is_file() and ref.read_text(encoding='utf-8')==src,
                  '新增规则必须先按规范对照法条、审阅实际源码，放入 reviewed/ 并核对版本 '+key)
            if dest is not None:
                (dest/'reviewed').mkdir(exist_ok=True)
                (dest/'reviewed'/ref.name).write_text(src,encoding='utf-8')
        modules[key]=src
        versions[key]=dict(version=v,digest=r['digest'],metadata=r['metadata'],legal_review=r['legal_review'])
        pieces.append('-- '+key+' v'+v+' '+r['digest']+'\n'+src+'\n')
    res=dict(status="NEED_FACTS",rules=versions,legal_review="PENDING",scope=d["proof_scope"])
    if d["mode"]=='incomplete':
        check(not claim.exists(),'incomplete 不执行命题，需要作条件证明时改用 conditional')
        return res
    check(claim.is_file(),'缺少 Claim.lean，请为本案编写具名命题')
    source=claim.read_text(encoding="utf-8")
    names=re.findall(r'(?m)^theorem\s+(case[A-Za-z0-9_]+)\b',source)
    check(names and len(names)==len(set(names)), '请写顶层 theorem caseXxx，不要手写 #print')
    check(not re.search(r'(?m)^\s*#|\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|namespace|macro|elab|import|set_option|initialize|extern|implemented_by)\b',source),
          '仅允许已人工检查的纯 Lean 定义、open 和具名证明')
    extras=[]
    for var,raw in d.get('money',{}).items():
        name='caseMoney_'+var
        check(name not in names, name+' 由工具自动生成，请删除重复命题')
        names.append(name)
        extras.append(f'theorem {name} : ({var} : Option Nat) = some {int(Decimal(raw)*100)} := by decide')
    for i,ref in enumerate(d.get('citations',[]),1):
        if isinstance(ref,dict):
            for name in ref.get('claims',[]):
                check(name in names,f'出处 {i} 引用了未声明的命题 {name}')
    if dest is None:
        return dict(status='READY_FOR_LEAN',theorems=names,rules=d['rules'])
    case='\n'.join(pieces)+'\n-- 本案命题\n'+source+'\n'+'\n'.join(extras)+'\n'+'\n'.join('#print axioms '+k for k in names)+'\n'
    (dest/'Case.lean').write_text(case,encoding='utf-8')
    if claim.resolve()!=(dest/'Claim.lean').resolve():
        (dest/'Claim.lean').write_text(source,encoding='utf-8')
    binary=ll.lean_binary()
    ver=ll.run(binary,dest,'version','--version')
    check(ver.startswith('Lean (version 4.'),'需要 Lean 4')
    log=ll.run(binary,dest,'verify','Case.lean')
    for name in names:
        check("'"+name+"' does not depend on any axioms" in log.splitlines(),'定理未通过无公理检查 '+name+'\n'+log[-600:])
    (dest/'lean.log').write_text(ver+'\nlean Case.lean (exit 0)\n'+log+'\n',encoding='utf-8')
    links=ev.trace(binary,dest,case,names,modules)
    res['definition_links']=links
    res.update(status='VERIFIED',lean=ver,theorems=names,case_sha256=digest(case.encode()),claim_sha256=digest(source.encode()))
    return res

def prepare(src,legacy=False,replay_format=None):
    original=read(src/'brief.json')
    validate(original,legacy)
    fmt=replay_format or ('CN-TAX 1.2' if legacy else review.LATEST)
    check(fmt in ('CN-TAX 1.2','CN-TAX 1.3',review.LATEST),'未知的案卷版本')
    if fmt==review.LATEST:review.check_versions(original,replay_format is not None)
    return original,resolve_money(original),fmt

def publish(src,dest,do_pdf=True,quiet=False,legacy=False,replay_format=None):
    check(not dest.exists(),'输出目录已存在。请给新案件或新修订版使用新目录。')
    original,d,fmt=prepare(src,legacy,replay_format)
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent,prefix='.pit-') as tmp:
        p=Path(tmp)
        res=verify(d,src/'Claim.lean',p)
        write_json(p/'draft.json',original)
        if not legacy:ev.validate_claims(d,res)
        res.update(mode=d['mode'],as_of=d['as_of'],format=fmt)
        write_json(p/'evidence.json',dict(references=ev.sources(d),definitions=res.get('definition_links',{}),
                  amounts={k:dict(yuan=v,claim='caseMoney_'+k) for k,v in d.get('money',{}).items()},
                  rule_dates=d.get('rule_dates',{})))
        write_json(p/'brief.json',d)
        write_json(p/'input.json',{k:d[k] for k in ['question','period','as_of','facts','bindings','rules']})
        res['brief_sha256']=digest((p/'brief.json').read_bytes())
        write_json(p/'result.json',res)
        (p/'answer.md').write_text(markdown(d,res),encoding='utf-8')
        mapping=['# 个案技术附件','',d['proof_scope'],'','法律复核状态待定。']
        if res['status']=='VERIFIED':
            mapping += ['',res['lean'],'','[个案证明](Case.lean) · [日志](lean.log) · [结果](result.json)',
                        '在本目录运行 `lean Case.lean` 重放。']
        else:
            mapping+=['','信息不足，未运行个案证明。']
        mapping+=['','## 事实与输入','']+['- **'+k+'**　'+v for k,v in d['bindings'].items()]
        for key,r in res['rules'].items():
            m=r['metadata']
            mapping+=['','## '+key+' v'+r['version'],'',m['title'],'']+['- '+t for t in m['mapping']]+['',m['boundary'],'',r['digest']]
        if res.get('definition_links'):
            mapping+=['','## 命题引用的规则定义','','以下按命题陈述的定义依赖列示。是否忠实反映案件与法条仍需核对。']
            for name,links in res['definition_links'].items():
                mapping+=['','### '+name,'']+(['- '+k+'　'+', '.join(a) for k,a in links.items()] or ['辅助命题，无规则函数引用。'])
        if d.get("refs"):
            mapping+=['','## 段落引注','']
            labels={**{'reason'+str(j+1):x[0] for j,x in enumerate(d['reasons'])},'action':d.get('action_title','处理意见'),
                    'ledger':d['analysis_title'],'scope':'案情来源','diagram':(d.get('diagram') or {}).get('title')}
            mapping+=['- '+labels[k]+'　'+', '.join(str(i) for i in ids) for k,ids in d['refs'].items()]
        if fmt==review.LATEST:
            packet=review.trace_packet(d,res,original)
            write_json(p/'trace.json',packet)
            mapping+=review.render_trace(packet)
        (p/'mapping.md').write_text('\n'.join(mapping)+'\n',encoding='utf-8')
        if do_pdf:
            import tax_pdf
            tax_pdf.make([p],p/'report.pdf',publishing=True)
        write_json(p/'manifest.json',dict(format=fmt,files=ev.files(p)))
        p.rename(dest)
    if quiet:return
    print(json.dumps({'status':res['status'],'case':str(dest),'checks':res.get('theorems',[]),'legal_review':'PENDING'},ensure_ascii=False))

def audit(folder,render=False):
    check(ev.check_packet(folder),'旧案无核对清单。请先从原始底稿另存为新版。')
    d=read(folder/'draft.json')
    old=read(folder/'result.json')
    with tempfile.TemporaryDirectory(prefix="law-replay-") as tmp:
        src=Path(tmp)/'src'
        src.mkdir()
        shutil.copyfile(folder/'draft.json',src/'brief.json')
        if (folder/'Claim.lean').is_file():shutil.copyfile(folder/'Claim.lean',src/'Claim.lean')
        for key,version in d['rules'].items():
            check(re.fullmatch(r'cn\.(?:pit|ind)\.[A-Za-z0-9_.-]+',key) and re.fullmatch(r'[A-Za-z0-9_.-]+',version),'规则标识无效')
            ref=folder/'reviewed'/(key+'-'+version+'.lean')
            if ref.is_file():
                (src/'reviewed').mkdir(exist_ok=True)
                shutil.copyfile(ref,src/'reviewed'/ref.name)
        out=Path(tmp)/'replayed'
        publish(src,out,render,True,old.get('format')=='CN-TAX 1.2',old['format'])
        now=read(out/'result.json')
        for k in ('lean','status','rules','theorems','definition_links','mode','brief_sha256','case_sha256','claim_sha256','scope','legal_review','as_of','format'):
            check(now.get(k)==old.get(k),'重放结果不同 '+k)
        for name,h in ev.files(out).items():
            check((folder/name).is_file() and ev.digest(folder/name)==h,'重放文件不同 '+name)
    print(json.dumps(dict(status=old['status'],checked=True,rendered=render,claims=len(old.get('theorems',[])),case=str(folder)),ensure_ascii=False))

def question():
    query=sys.stdin.read(32001)
    check(len(query)<=32000,'争点超过 32000 字，请按事项分开检索。未截断处理。')
    return query

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='cmd',required=True)
    sub.add_parser('triage',help='read one anonymised question from stdin, or an empty string for the tax map')
    p=sub.add_parser('plan',help='从标准输入取得去标识争点，按业务日期筛选候选版本')
    p.add_argument('--on',dest='periods',action='append',default=[],help='YYYY-MM-DD 或 YYYY，可重复')
    p.add_argument('--module',action='append',default=[],help='仅核对指定模块，可重复')
    p=sub.add_parser('trace',help='只读查询已归档案件的金额、规则定义和引注')
    p.add_argument('folder',type=Path)
    p.add_argument('--amount')
    p=sub.add_parser('audit',help='replay a trusted, reviewed case against the pinned rule versions')
    p.add_argument('folder',type=Path)
    p.add_argument('--render',action='store_true',help='also compare the PDF in the same font and Python environment')
    p=sub.add_parser('lint',help='预查草稿、规则期间、引注与命题名，不执行 Lean，不写案卷')
    p.add_argument('source',type=Path)
    p=sub.add_parser('build')
    p.add_argument('source',type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--no-pdf',action='store_true')
    p=sub.add_parser('pdf')
    p.add_argument('cases',nargs='+',type=Path)
    p.add_argument('--edition',help='optional volume title for combined cases')
    p.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    if args.cmd in ('plan','triage','lint','build','audit') and not ll.library().is_file():
        raise ll.Stop('NO_LIBRARY','未找到规则库。请在项目根目录执行 python3 tools/build_db.py 并核对 LEAN_LAW_DB。')
    if args.cmd=='lint':
        _,d,_=prepare(args.source)
        result=verify(d,args.source/'Claim.lean',None)
        print(json.dumps(dict(status=result['status'],lean_executed=False,
              rules=d['rules'],claims=result.get('theorems',[])),ensure_ascii=False,indent=2))
        return
    if args.cmd=='plan':
        query='' if args.module else question()
        print(json.dumps(review.plan(triage(query,args.module),args.periods,args.module),ensure_ascii=False,indent=2))
        return
    if args.cmd=='trace':
        print(json.dumps(review.trace(args.folder,args.amount),ensure_ascii=False,indent=2))
        return
    if args.cmd=='triage':
        print(json.dumps(triage(question()),ensure_ascii=False,indent=2))
        return
    if args.cmd=='audit' and not args.render:
        return audit(args.folder)
    if not getattr(args,'no_pdf',False):
        import importlib.util
        if not importlib.util.find_spec('reportlab'):
            py = os.environ.get("PIT_PDF_PYTHON")
            if py and Path(py).is_file() and os.path.abspath(py) != sys.executable:
                if subprocess.run([py, '-c', 'import reportlab'], capture_output=True, timeout=15).returncode == 0:
                    os.execv(py, [py, '-B', __file__] + sys.argv[1:])
            raise ValueError("生成 PDF 需要 ReportLab。请安装 requirements.txt 或用 --no-pdf 仅验证个案。")
    if args.cmd=='audit':return audit(args.folder,True)
    if args.cmd=='build':
        publish(args.source.resolve(),args.out.resolve(),not args.no_pdf)
    else:
        import tax_pdf
        tax_pdf.make(args.cases,args.out,edition=args.edition)

if __name__=='__main__':
    try:
        main()
    except ll.Stop as e:
        print(json.dumps(e.data,ensure_ascii=False),file=sys.stderr)
        sys.exit(2)
    except (OSError,ValueError,KeyError,TypeError,sqlite3.Error,subprocess.TimeoutExpired) as e:
        print('未交付 | '+str(e),file=sys.stderr)
        sys.exit(2)
