"""Time-specific discovery, version checks, and an offline trail from a case to its sources."""
from datetime import date
from pathlib import Path
import json
import re
from urllib.parse import urldefrag

import lean_law as ll
import tax_evidence as ev

LATEST = 'CN-TAX 1.4'
INF = '9999-12-31'
YEARS = re.compile(r'(?<![0-9])(?:19|20)[0-9]{2}(?![0-9])')

def covered_years(period):
    """Interpret 2023—2025 as a range, preserving 2023、2025 as distinct years."""
    years=[]
    prev=None
    for curr in YEARS.finditer(period):
        if prev and re.fullmatch(r'\s*(?:年度?)?\s*(?:—+|–|至|到|~|～|-)\s*',period[prev.end():curr.start()]):
            start,end=int(prev.group()),int(curr.group())
            ev.require(start<=end,'所属期起止年份颠倒')
            years.extend(map(str,range(start+1,end)))
        years.append(curr.group())
        prev=curr
    return list(dict.fromkeys(years))

def window(token):
    """Preserve date precision. Do not substitute the date on which a file was read."""
    if not isinstance(token,str):
        raise ValueError('请提供所属年度或业务日期')
    if YEARS.fullmatch(token):
        return token+'-01-01',token+'-12-31'
    if not re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}',token) or date.fromisoformat(token).isoformat()!=token:
        raise ValueError('所属期用四位年度或 YYYY-MM-DD')
    return token,token

def versions(rows, key, when):
    start,end=window(when)
    hits=[]
    for m,_,digest,_ in rows:
        if m['id']!=key:
            continue
        a,b=m['effective_from'],m['effective_to'] or INF
        if a<=end and b>=start:
            hits.append(dict(version=m['version'],digest=digest,from_date=a,to_date=m['effective_to'],
                             covers=a<=start and b>=end))
    hits.sort(key=lambda e:(e['from_date'],e['version']))
    if not hits:
        state='OUTSIDE'
    elif not all(h['covers'] for h in hits):
        state='NEED_DATE'
    elif len(hits)>1:
        state='AMBIGUOUS'
    else:
        state='MATCH'
    return dict(period=when,status=state,candidates=hits)

def plan(triage, periods, modules):
    periods=list(dict.fromkeys(periods))
    for t in periods:
        window(t)
    rows=list(ll.stored_rules())
    pool={}
    for m,_,_,_ in rows:
        pool.setdefault(m['id'],{})[m['version']]=m
    keys=list(dict.fromkeys(modules or triage['focus']))
    result=[]
    for key in keys:
        choices=pool.get(key,{})
        windows=[versions(rows,key,when) for when in dict.fromkeys(periods)]
        candidates={hit['version'] for w in windows for hit in w['candidates']} if periods else set(choices)
        if not choices:status='NO_RULE'
        elif not periods:status='NEED_PERIOD'
        elif any(w['status']!='MATCH' for w in windows):
            status=next(w['status'] for w in windows if w['status']!='MATCH')
        elif len(candidates)>1:status='SPLIT_PERIOD'
        else:status='MATCH'
        result.append(dict(module=key,status=status,periods=windows,
            check=triage['checks'].get(key),read=[
                dict(version=v,title=m['title'],symbol=m['symbol'],fields=list(m['fields']),
                     effective_from=m['effective_from'],effective_to=m['effective_to'],
                     source_count=len(m['law']),boundary=m['boundary'])
                for v,m in sorted(choices.items()) if v in candidates]))
    return dict(status='CANDIDATES' if result else 'NO_MATCH',periods=periods,
        taxes=[z['tax'] for z in triage['candidate_taxes']],modules=result,
        notice='只按模块适用期间筛选。MATCH 仍须读条件和例外。NEED_DATE 要核实具体日期，AMBIGUOUS 需说明版本选择。')

def check_versions(d, replay=False):
    if d['mode']=='incomplete':return
    just=d.get('version_reasons',{})
    ev.require(isinstance(just,dict) and just.keys()<=d['rules'].keys() and
               all(isinstance(t,str) and len(t.strip())>=10 and '\n' not in t for t in just.values()),
               'version_reasons 逐项注明所选版本、条文及排除另一版本的理由')
    rows=list(ll.stored_rules())
    years=covered_years(d['period'])
    for key,v in d['rules'].items():
        explicit=d.get('rule_dates',{}).get(key)
        if explicit and years and not replay:
            ev.require(all(day[:4] in years for day in explicit),
                       key+' 的业务日期不属于 period 列明的年度')
        periods=explicit or years
        ev.require(periods,key+' 请填写所属年度或具体日期')
        for token in periods:
            w=versions(rows,key,token)
            chosen=next((e for e in w['candidates'] if e['version']==v),None)
            ev.require(chosen is not None,key+' 所属期或业务日期与所选版本冲突 '+token)
            ev.require(chosen['covers'],key+' 仅覆盖该年度的一部分，请按业务日期提供 rule_dates')
            if replay:
                # Subsequent additions to the catalog cannot change a historical packet.
                continue
            if w['status']=='NEED_DATE':
                raise ValueError(key+' 年内另有版本，请用 rule_dates 标明实际业务日期')
            if w['status']=='AMBIGUOUS' and key not in just:
                choices=', '.join(e['version'] for e in w['candidates'])
                raise ValueError(f'{key} 在 {token} 有多个版本适用（{choices}），查明依据后填 version_reasons')

def trace_packet(d,res,raw):
    """The article mapping is editorial. Only the dependency relation comes from Lean."""
    mods={}
    years=covered_years(d['period'])
    for key,r in res['rules'].items():
        meta=r['metadata']
        mods[key]=dict(version=r['version'],digest=r['digest'],title=meta['title'],
           period=d.get('rule_dates',{}).get(key,years),basis=d.get('version_reasons',{}).get(key),
           start=meta['effective_from'],end=meta['effective_to'],law=meta['law'])
    refs={}
    for n,c in enumerate(d['citations'],1):
        refs[str(n)]=dict(title=c['title'],kind=c['kind'],url=c['url'],sections=[
            sec for sec,items in d['refs'].items() if n in items],claims=c.get('claims',[]))
    claims={}
    for name,links in res.get('definition_links',{}).items():
        selected=[k for k,r in refs.items() if name in r['claims']]
        sources={urldefrag(url)[0] for key in links for _,url in mods[key]['law']}
        claims[name]=dict(definitions=links,linked=selected,
            same_document=[k for k in selected if urldefrag(refs[k]['url'])[0] in sources])
    amounts={}
    for k,v in d.get('money',{}).items():
        tag='{{'+k+'}}'
        sections={'decision':raw['decision'],'scope':raw['scope'],'action':raw['checklist'],
                  'ledger':raw['ledger'],'diagram':raw.get('diagram',{})}
        sections.update({'reason'+str(i):row for i,row in enumerate(raw['reasons'],1)})
        sections.update({'reference'+str(i):r for i,r in enumerate(raw['citations'],1)})
        seen=[s for s,t in sections.items() if tag in json.dumps(t,ensure_ascii=False)]
        related=set(str(i) for s in seen for i in d['refs'].get(s,[]))
        related.update(s[9:] for s in seen if s.startswith('reference'))
        amounts[k]=dict(yuan=v,claim='caseMoney_'+k,mentions=seen,context=sorted(related,key=int))
    return dict(format=LATEST,modules=mods,claims=claims,references=refs,amounts=amounts,
        note='definitions 是编译器查得的依赖。linked 为人工填写的依据，same_document 只表示与模块登记网址一致，context 为同一段落的出处。')

def render_trace(packet):
    lines=['','## 金额与引用记录','','[逐项追溯](trace.json)　'+packet['note']]
    for key,m in packet['modules'].items():
        lines.append('- '+key+' v'+m['version']+'　'+('、'.join(m['period']) or '期间待查')+
                     ('　'+m['basis'] if m['basis'] else ''))
    for k,b in packet['amounts'].items():
        lines+=['','### '+k+'　'+b['yuan']+' 元','',b['claim']]
        for module,symbols in packet['claims'][b['claim']]['definitions'].items():
            lines+=['- '+module+'　'+'、'.join(symbols)]
        if b['context']:
            lines+=['','相关段落引注　'+'、'.join(b['context'])]
    for n,c in packet['references'].items():
        lines+=['',f"〔{n}〕[{c['title']}]({c['url']})　"+('、'.join(c['claims']) or '据原文核对')]
    return lines

def trace(folder,amount=None):
    ev.require(ev.check_packet(folder),'需要带清单的新案卷')
    def get(file):
        return json.loads((Path(folder)/file).read_text(encoding='utf-8'),object_pairs_hook=ll.unique)
    manifest=get('manifest.json')
    ev.require('trace.json' in manifest['files'],'此旧卷没有逐项追溯表。请保留原卷，另建新版')
    data=get('trace.json')
    ev.require(data==trace_packet(get('brief.json'),get('result.json'),get('draft.json')),'追溯表与案卷不一致')
    if not amount:return data
    item=data['amounts'].get(amount)
    ev.require(item,'未找到所选金额，请查看 money 下的变量名')
    claim=data['claims'][item['claim']]
    return dict(amount=amount,**item,proof=claim,
        modules={m:data['modules'][m] for m in claim['definitions']},
        references={n:data['references'][n] for n in sorted(set(item['context']+claim['linked']),key=int)},
        note=data['note'])
