"""Evidence for one reviewed case. Only process trusted, inspected local Lean files."""
from pathlib import Path
import hashlib, json, re, tempfile
import lean_law as ll

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def validate_refs(d):
    if 'refs' not in d:  # Legacy briefs from v1.1
        return
    keys={'reason'+str(i+1) for i in range(len(d['reasons']))}
    keys.update(k for k in ('ledger','diagram') if d.get(k))
    refs=d['refs']
    require(isinstance(refs,dict) and keys<=set(refs)<=keys|{'scope','action'},'refs 需逐段标注法源，必填 '+', '.join(sorted(keys)))
    for name,ids in refs.items():
        require(isinstance(ids,list) and 1<=len(ids)<=9 and
                all(type(i) is int and 1<=i<=len(d['citations']) for i in ids) and
                len(set(ids))==len(ids),name+' 的引注应为不重复的出处序号，从 1 开始')
    used={i for ids in refs.values() for i in ids}
    require(len(used)==len(d['citations']),'请把每条出处标到对应段落，或去掉未引用材料')

def sources(d):
    if isinstance(d['citations'][0],dict):
        return {k:[dict(number=i,**d['citations'][i-1]) for i in ids] for k,ids in d['refs'].items()}
    return {k:[dict(number=i,title=d['citations'][i-1][0],url=d['citations'][i-1][1],
                    relevance=d['citations'][i-1][2]) for i in ids] for k,ids in d.get('refs',{}).items()}

def definitions(source):
    ns=[]
    # Published modules use explicit namespaces and named definitions.
    for line in source.splitlines():
        m=re.match(r'^\s*namespace\s+([\w.]+)',line)
        if m: ns.append(m[1])
        elif re.match(r'^\s*end(?:\s|$)',line) and ns: ns.pop()
        else:
            m=re.match(r"^\s*(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|abbrev)\s+([\w.']+)",line)
            if m: yield '.'.join(ns+[m[1]])

def trace(binary,dest,case,names,modules):
    # A second, isolated compilation reads elaborated types. The ordinary Case.lean
    # remains self-contained and has already been checked without these extensions.
    template=Path(__file__).with_name("Trace.lean").read_text(encoding='utf-8')
    task=template.replace('TARGETS',', '.join('`'+k for k in names)).replace('-- RULES_AND_CASE',case)
    with tempfile.TemporaryDirectory(dir=dest) as cache:
        p=Path(cache)
        (p/'Dependencies.lean').write_text(task,encoding='utf-8')
        log=ll.run(binary,p,'dependencies','Dependencies.lean')
    defs={k:set(definitions(src)) for k,src in modules.items()}
    result={}
    for line in log.splitlines():
        if not line.startswith('LAWTRACE '):continue
        _,name,*deps=line.split()
        require(name in names and name not in result,'个案依赖记录异常')
        links={key:sorted(symbols.intersection(deps)) for key,symbols in defs.items() if symbols.intersection(deps)}
        if name.startswith("caseMoney_"):
            require(links,'金额未引用规则定义，不能直接填写预期答案 '+name)
        result[name]=links
    require(set(names)==set(result),'没有取得全部命题的定义依赖')
    for k in modules:
        require(any(k in links for links in result.values()),'个案命题尚未引用规则 '+k+'，所选模块未实际引用任何规则定义')
    return result

def _packet_paths(folder):
    """Enumerate only the two levels written by publish. Never open a linked file."""
    require(not folder.is_symlink() and folder.is_dir(),'案卷必须是本地目录')
    paths={}
    for base in (folder,folder/'reviewed'):
        require(not base.is_symlink(),'案卷不能使用符号链接 '+base.name)
        if not base.exists():continue
        require(base.is_dir(),'案卷目录异常 '+base.name)
        for f in sorted(base.iterdir()):
            name=f.relative_to(folder).as_posix()
            require(not f.is_symlink(),'案卷不能使用符号链接 '+name)
            if f.is_file() and f.name!='.DS_Store' and f.suffix!='.png':
                paths[name]=f
    return paths

def files(folder):
    return {name:digest(f) for name,f in _packet_paths(folder).items() if name!='manifest.json'}

def _read_object(path):
    def invalid_constant(token):
        raise ValueError(token)
    try:
        data=json.loads(path.read_text(encoding='utf-8'),object_pairs_hook=ll.unique,
                        parse_constant=invalid_constant)
    except (ValueError,ll.Stop,RecursionError) as exc:
        raise ValueError('案卷 JSON 无效或有重复字段 '+path.name) from exc
    require(isinstance(data,dict) and data,'案卷需非空 JSON 对象 '+path.name)
    return data

def _check_proof(paths,expected,result):
    proof={'Claim.lean','Case.lean','lean.log'}
    if result['mode']=='incomplete':
        require(result.get('status')=='NEED_FACTS' and not proof.intersection(paths)
                and not any(result.get(k) for k in ('theorems','definition_links','case_sha256','claim_sha256','lean')),
                '材料不足的案卷不能包含验证结果')
        return
    require(result.get('status')=='VERIFIED','案件状态与证明模式不一致')
    require(proof<=expected.keys(),'个案清单缺项 '+', '.join(sorted(proof-expected.keys())))
    for name,key in [('Case.lean','case_sha256'),('Claim.lean','claim_sha256')]:
        require(result.get(key)==expected[name],'证明摘要与结果不一致 '+name)
    names=result.get('theorems')
    links=result.get('definition_links')
    require(isinstance(names,list) and names and all(isinstance(n,str) and re.fullmatch(r'case[A-Za-z0-9_]+',n) for n in names)
            and len(set(names))==len(names) and isinstance(links,dict) and set(names)==links.keys()
            and all(isinstance(v,dict) for v in links.values()),
            '定理清单与定义记录不一致')
    log=paths['lean.log'].read_text(encoding='utf-8').splitlines()
    require(log[:2]==[result.get('lean'),'lean Case.lean (exit 0)'] and log[0].startswith('Lean (version 4.'),
            'lean.log 与验证结果不一致')
    receipts=set(log[2:])
    for name in names:
        require(f"'{name}' does not depend on any axioms" in receipts,'lean.log 缺少定理核验记录 '+name)

def check_packet(folder):
    """Check the stored evidence for consistency. Only audit replays Lean."""
    paths=_packet_paths(folder)
    if 'manifest.json' not in paths:
        require('result.json' in paths,'缺少 result.json')
        old=_read_object(paths['result.json'])
        require('format' not in old and 'definition_links' not in old and
                not {'trace.json','evidence.json'}.intersection(paths),'缺少个案核对清单')
        return False
    manifest=_read_object(paths['manifest.json'])
    fmt=manifest.get('format')
    require(fmt in ('CN-TAX 1.2','CN-TAX 1.3','CN-TAX 1.4'),'未知的案卷版本')
    expected=manifest.get('files')
    require(isinstance(expected,dict),'个案清单 files 字段无效')
    required={'draft.json','result.json','brief.json','evidence.json','input.json','answer.md','mapping.md'}
    if fmt=='CN-TAX 1.4':
        required.add('trace.json')
    else:
        require('trace.json' not in paths,'trace.json 与案卷版本不一致')
    required.update(name for name in paths if name=='report.pdf' or name.startswith('reviewed/'))
    require(required<=expected.keys(),'个案清单缺项 '+', '.join(sorted(required-expected.keys())))
    for name,value in expected.items():
        require(name in paths and name!='manifest.json','交付文件已变化或缺失 '+name)
        data=paths[name].read_bytes()
        require(data.strip() and hashlib.sha256(data).hexdigest()==value,'交付文件已变化或缺失 '+name)

    result=_read_object(paths['result.json'])
    draft=_read_object(paths['draft.json'])
    brief=_read_object(paths['brief.json'])
    require(draft.keys()==brief.keys() and {'title','decision','reasons','citations','proof_scope'}<=brief.keys(),
            'draft.json 与 brief.json 字段不全或不一致')
    require(result.get('format')==fmt,'result.json 与案卷版本不一致')
    require(result.get('brief_sha256')==expected['brief.json'],'文稿摘要与结果不一致')
    require(result.get('mode') in ('verified','conditional','incomplete') and
            result['mode']==brief.get('mode')==draft.get('mode'),'案卷证明模式不一致')
    require(result.get('legal_review')=='PENDING' and result.get('scope')==brief['proof_scope']
            and result.get('as_of')==brief.get('as_of'),'result.json 的复核状态、范围或日期不一致')
    _check_proof(paths,expected,result)
    inputs=_read_object(paths['input.json'])
    keys=('question','period','as_of','facts','bindings','rules')
    require(all(k in brief and k in inputs and inputs[k]==brief[k] for k in keys),'input.json 与文稿不一致')
    rules=result.get('rules')
    require(isinstance(rules,dict) and (rules or result['mode']=='incomplete') and
            all(isinstance(r,dict) and r.get('version') for r in rules.values()) and
            {k:r['version'] for k,r in rules.items()}==brief['rules']==draft.get('rules'),
            'result.json 与适用规则版本不一致')
    money=brief.get('money',{})
    require(isinstance(money,dict) and money==draft.get('money',{}) and
            (not money or result['status']=='VERIFIED'),'案卷金额与证明状态不一致')
    evidence=_read_object(paths['evidence.json'])
    require(evidence.get('definitions')==result.get('definition_links',{}) and
            all(evidence['definitions'].get('caseMoney_'+k) for k in money) and
            evidence.get('amounts')=={k:dict(yuan=v,claim='caseMoney_'+k) for k,v in money.items()},
            'evidence.json 与验证结果不一致')
    try:
        require(evidence.get('references')==sources(brief) and
                evidence.get('rule_dates')==brief.get('rule_dates',{}),'evidence.json 与文稿不一致')
    except (IndexError,KeyError,TypeError,AttributeError) as exc:
        raise ValueError('brief.json 的引注结构异常') from exc
    if fmt=='CN-TAX 1.4':
        from tax_review import trace_packet
        try:
            require(_read_object(paths['trace.json'])==trace_packet(brief,result,draft),
                    'trace.json 与案卷不一致')
        except (IndexError,KeyError,TypeError,AttributeError) as exc:
            raise ValueError('trace.json 所需的案卷字段缺失或异常') from exc
    return True

# The public text is a paraphrase. Maintain the distinction between a primary rule,
# a factual account and an illustrative interpretation.
def validate_authorities(d):
    from urllib.parse import urlsplit
    entries=d.get('citations')
    require(isinstance(entries,list) and 1<=len(entries)<=9,'请列出 1 至 9 项可核对的具体出处')
    require('refs' in d,'新案需将 refs 标到相关判断，页末只列链接不足以交付')
    seen=set()
    for i,r in enumerate(entries,1):
        require(isinstance(r,dict),'第 %d 项出处需分列文件名、类别、原文链接、原文要义和本案适用'%i)
        required={'title','kind','url','rule','application'}
        require(required<=r.keys()<=required|{'claims'},'第 %d 项出处字段有误'%i)
        for k in required:
            s=r[k]
            require(isinstance(s,str) and s.strip() and not re.search(r'[\x00-\x1f]',s),'请填写出处 %d 的 %s'%(i,k))
        url=urlsplit(r['url'])
        require(url.scheme in ('https','http') and url.hostname and not url.username and not url.password
                and not re.search(r'[\s{}]',r['url']),'无效的原文链接')
        require(1<=len(r['kind'])<=10 and len(r['title'])<=110,'出处类别或标题过长，请保留可定位的文号和条次')
        require(not re.search(r'https?://|点击链接|详见原文|参见链接|见网页|扫码查看|见链接|请自行查阅|具体规定见|下方链接|详见附件',r['title']+r['rule']+r['application']),
                '请在出处 %d 直接说明规定和适用，链接只填入 url'%i)
        require(12<=len(r['rule'])<=220 and 10<=len(r['application'])<=220,
                '出处 %d 要简明写明原文要义和本案中的具体影响'%i)
        require(r['rule'].strip()!=r['application'].strip() and r['rule']!=r['title'],'请分开写来源内容与本案适用')
        sig=(r['title'].strip(),r['url'].strip())
        require(sig not in seen,'重复出处，请合并相同的条文')
        seen.add(sig)
        claims=r.get('claims',[])
        require(isinstance(claims,list) and all(isinstance(n,str) and re.fullmatch('case[A-Za-z0-9_]+',n) for n in claims)
            and len(set(claims))==len(claims),'claims 请只列本案的具名定理')
        require(not claims or d['mode']!='incomplete','缺件案件不能声称已有命题')
    if 'law_title' in d:
        require(isinstance(d['law_title'],str) and d['law_title'].strip() and len(d['law_title'])<=40
                and not re.search(r'[\x00-\x1f]',d['law_title']),'law_title 请用单行短标题')

def validate_claims(d,res):
    # This is a checked editorial mapping, not formal equivalence between a text and code.
    links=res.get('definition_links',{})
    for i,r in enumerate(d['citations'],1):
        for claim in r.get('claims',[]):
            require(links.get(claim),'第 %d 项出处所关联的命题未通过核验或没有引用规则定义 %s'%(i,claim))

def opinion_md(d,md,table):
    cites=d['citations']
    def note(key):
        return ''.join(' [〔'+str(i)+'〕]('+cites[i-1]['url']+')' for i in d['refs'].get(key,[]))
    def paragraph(i):
        title,text=d['reasons'][i]
        md.append('**'+title+'**　'+text+note('reason'+str(i+1)))
    cut=d.get('before',0)
    for i in range(cut):paragraph(i)
    if d.get('diagram'):
        md+=['### '+d['diagram']['title']+note('diagram')]+[' · '.join(row) for row in d['diagram']['nodes']]
    if d['ledger']:
        md+=['### '+d['analysis_title']+note('ledger'),table(d.get('heads',['项目','计算或核对方法','结果']),d['ledger'])]
    for i in range(cut,len(d['reasons'])):paragraph(i)
    md+=['## '+d.get('action_title','经办建议'),d['checklist']+note('action'),'## '+d.get('law_title','依据及其适用')]
    for i,r in enumerate(cites,1):
        md+=['### 〔%02d〕%s　%s'%(i,r['kind'],r['title']),r['rule'],
             '**本案**　'+r['application']+'　[查看原文]('+r['url']+')']
    return '\n\n'.join(md)+'\n'
