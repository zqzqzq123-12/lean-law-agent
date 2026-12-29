"""Chinese practice notes. Every page is composed from live text, never an image."""
from pathlib import Path
import os, json, hashlib, re, io, math
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
W,H=A4
L=54
R=W-L
B=R-L
ink='#27251F'
body='#342F29'
muted='#716A61'
red='#95462F'
line='#CDC6BA'
paper='#FEFDFA'
warm='#FAF7F1'
def fonts():
    if 'CNM' in metrics.getRegisteredFontNames():return
    root=Path('/System/Library/Fonts')
    for key,rel,idx in [('CN','STHeiti Light.ttc',1),('CNM','STHeiti Medium.ttc',1),
                        ('Song','Supplemental/Songti.ttc',1),('Text','Supplemental/Songti.ttc',6),
                        ('Number','Supplemental/Georgia.ttf',0)]:
        override=os.getenv('PIT_FONT_'+key.upper())
        if key=='Text' and not override:override=os.getenv('PIT_FONT_SONG')
        path=Path(override) if override else root/rel
        if not path.is_file():raise ValueError('请指定可嵌入的字体 PIT_FONT_'+key.upper())
        metrics.registerFont(TTFont(key,str(path),subfontIndex=0 if override else idx))
def measure(s,f,z):return metrics.stringWidth(s,f,z)
def split(s,w,f,z):
    # Bind monetary units and closing punctuation. Prefer a reasonably full final line.
    tokens=re.findall(r'(?:[0-9]+(?:[,，][0-9]{3})*(?:[.][0-9]+)?(?:[ ]?(?:万元|平方米|元|%|天|日|年|月|户|家|人|笔|次|个月))?|[a-zA-Z]+|.)',s)
    units=[]
    for t in tokens:
        if units and (t in '，。、！％；？：）》】”〕’」' or units[-1][-1] in '（《“「〔【‘'):
            units[-1]+=t
        else:units.append(t)
    lines=[];cur=''
    for t in units:
        if cur and measure(cur+t,f,z)>w:
            lines.append(cur.rstrip());cur=''
        cur+=t if cur else t.lstrip()
    if cur:lines.append(cur)
    if any(measure(t,f,z)>w+0.3 for t in lines):raise ValueError('请拆开长词组 '+s[:32])
    return lines

class Memo:
    def __init__(self,canvas,d):
        self.c=canvas
        self.d=d
    def rule(self,x,y,x2,y2,color=line,weight=.55):
        if self.c:
            self.c.setStrokeColor(HexColor(color));self.c.setLineWidth(weight)
            self.c.line(x,H-y,x2,H-y2)
    def word(self,x,y,s,f='Text',z=11,col=body,align='left',width=None):
        if width:
            z=min(z,z*width/max(1,measure(s,f,z)))
            if z<8:raise ValueError('请缩短行文 '+s)
        if not self.c:return
        self.c.setFillColor(HexColor(col));self.c.setFont(f,z)
        {'left':self.c.drawString,'right':self.c.drawRightString,'center':self.c.drawCentredString}[align](x,H-y-z*.86,s)
    def para(self,x,y,s,w,z,lead,f='Text',col=body):
        rows=split(s,w,f,z)
        for i,t in enumerate(rows):
            length=measure(t,f,z)
            # Slightly loosen Chinese glyphs to align the edge. Keep figures together.
            delta=(w-length)/max(1,len(t)-1)
            if self.c and i<len(rows)-1 and 0<delta<.64:
                obj=self.c.beginText(x,H-y-z*.86);obj.setFont(f,z)
                obj.setFillColor(HexColor(col));obj.setCharSpace(delta);obj.textOut(t)
                obj.setCharSpace(0);self.c.drawText(obj)
            else:self.word(x,y,t,f,z,col)
            y+=lead
        return y
    def frame(self,page,count,book):
        c=self.c;d=self.d
        c.setFillColor(HexColor(paper));c.rect(0,0,W,H,stroke=0,fill=1)
        self.word(L,32,d.get('chapter','涉税法律备忘录') if book else '涉税法律备忘录','Song',11,ink,width=202)
        self.word(R,33,d.get('topic','自然人税务')+'    /    '+d['period'],'CN',9,muted,'right',319)
        self.rule(L,52,R,52,ink,.65)
        self.rule(L,H-53,R,H-53)
        self.word(L,H-38,d['kind'],'CN',8.6,muted,width=220)
        self.word(R-(57 if book else 0),H-38,d['as_of'].replace('-','.'),'Number',9,muted,'right')
        if book:
            self.word(R,H-41,str(page).zfill(2),'Number',13,red,'right')
            self.word(W/2,H-38,'目录','CN',8.5,red,'center')
            c.linkRect('', 'index'+str((page-1)//7),(W/2-20,19,W/2+20,46),relative=0,thickness=0)
    def cites(self,y,key):
        nums=self.d.get('refs',{}).get(key,[])
        x=R
        for i in reversed(nums):
            text=str(i).zfill(2)
            self.word(x,y,text,'Number',9.1,red,'right')
            if self.c:
                self.c.linkURL(self.d['citations'][i-1][1],(x-14,H-y-13,x+2,H-y+4),relative=0,thickness=0)
            x-=19
        if nums:self.word(x-1,y,'参见','CN',8.4,muted,'right')
        return R-x+(29 if nums else 0)
    def step(self,y,s,z,key=None):
        num='一二三四五六七八九'[self.step_index]
        self.step_index+=1
        self.word(L,y+1,num,'Song',z+.8,red)
        self.rule(L+18,y+.8,L+18,y+z+1,line,.7)
        reserve=self.cites(y+2.5,key)
        self.word(L+26,y,s,'Song',z+1.5,ink,width=B-29-reserve)
    def head(self,y,s,z,key=None):
        self.step(y,s,z,key)
        return y+z+9
    def table(self,y,z,g):
        d=self.d
        heads=d.get('heads',['事项','计算依据','金额'])
        comparison=d.get('compare',False)
        widths=[B*.31,B*.345,B*.345] if comparison else [B*.248,B*.515,B*.237]
        self.step(y,d['analysis_title'],z,'ledger')
        y+=z+10
        for k,row in enumerate([heads]+d['ledger']):
            bottom=k==len(d['ledger'])
            self.rule(L,y,R,y,ink if k==0 or bottom else line,.7 if not k else .48)
            zz=z-1.65 if not k else z-.65
            ff='CN' if not k else 'Song' if bottom else 'Text'
            lh=zz*1.34;pad=4.5+g*.112
            height=0
            x=L
            for j,(s,w) in enumerate(zip(row,widths)):
                r=j==2 or (comparison and j==1)
                rows=split(s,w-11,ff,zz)
                height=max(height,len(rows)*lh)
                for l,rw in enumerate(rows):
                    self.word(x+w-2 if r else x+2,y+pad+l*lh+1,rw,ff,zz,muted if not k else red if bottom else ink,'right' if r else 'left')
                x+=w
            y+=height+pad*2-1
        self.rule(L,y,R,y,ink,.6)
        return y
    def path(self,y,z):
        d=self.d['diagram'];ns=d['nodes']
        self.step(y,d['title'],z,'diagram')
        y+=z+16
        dx=B/3
        for i,(a,b,e) in enumerate(ns):
            x=L+dx*i
            color=red if i==2 else muted
            if self.c:
                self.c.setFillColor(HexColor(color));self.c.circle(x+3,H-y,2.6,stroke=0,fill=1)
            self.rule(x+9,y,x+dx-6,y,color,.65)
            if i<2:
                self.rule(x+dx-6,y,x+dx-11,y-2.8,color,.7)
                self.rule(x+dx-6,y,x+dx-11,y+2.8,color,.7)
            self.word(x,y+11,a,'CN',z-2,muted,width=dx-7)
            self.word(x,y+28,e,'Song',z+.8,red if i==2 else ink,width=dx-9)
            if len(split(b,dx-8,'Text',z-1.3))>2:raise ValueError('请缩短时间轴说明')
            self.para(x,y+49,b,dx-8,z-1.3,(z-1)*1.44)
        return y+81
    def paired(self,y,z):
        # Three parallel rows. Heights are monetary proportions of a shared base.
        d=self.d['diagram']
        self.step(y,d['title'],z,'diagram')
        y+=z+15
        values=d['values']
        high=max(values)
        left=L+125
        right=R-107
        for i,((a,b,e),v) in enumerate(zip(d['nodes'],values)):
            self.word(L,y,a,'Song',z+.1,ink,width=115)
            self.word(R,y,e,'Song',z+.2,red if i==2 else ink,'right',102)
            self.rule(left,y+6,right,y+6,'#E9E4DB',5)
            if v:self.rule(left,y+6,left+(right-left)*v/high,y+6,red if i==2 else '#837F70',5)
            self.word(left,y+15,b,'Text',z-1.8,muted,width=R-left)
            y+=35
        return y-7
    def flow(self,y,z):
        g=self.d['diagram']
        if g['type']=='path':return self.path(y,z)
        if g['type']=='bars':return self.paired(y,z)
        self.step(y,g['title'],z,'diagram');y+=z+11
        nodes=g['nodes'];a=g['type']
        coords={'compare':[(0,0),(1,0),(0,1),(1,1)],'join':[(0,0),(0,1),(1,.5)],'fork':[(0,.5),(1,0),(1,1)]}[a]
        for i,((col,row),node) in enumerate(zip(coords,nodes)):
            x=L+col*(B/2+19);p=y+row*65;w=B/2-20
            self.rule(x,p,x+w,p,line)
            for j,t in enumerate(node):
                self.word(x,p+6+16*j,t,['CN','Text','Song'][j],[z-2,z-1.2,z+.2][j],red if col and j==2 else muted if not j else ink,width=w)
        for i in range(2):
            x=W/2-16;p=y+(32.5 if a=='fork' else 65*i)+27;q=y+(32.5 if a=='join' else 65*i)+27
            self.rule(x,p,x+32,q,red,.75)
            theta=math.atan2(q-p,32)
            for t in (theta-.45,theta+.45):self.rule(x+32,q,x+32-5*math.cos(t),q-5*math.sin(t),red,.75)
        return y+120
    def notes(self,y):
        c=self.c
        self.rule(L,y,L+31,y,red,.85);self.rule(L+31,y,R,y,line,.35);y+=10
        for i,(name,url,_) in enumerate(self.d['citations']):
            self.word(L,y,str(i+1).zfill(2),'Number',8.3,red)
            top=y
            y=self.para(L+21,y,name,B-21,9.25,12.8,'Text','#5F5A52')+2.1
            if c:c.linkURL(url,(L+18,H-y,R,H-top+2),relative=0,thickness=0)
        return y
    def body(self,z,g,draw=False):
        d=self.d;y=73;self.step_index=0
        self.word(L,y,d['title'],'Song',23.4,ink,width=B)
        y+=40
        self.word(L,y+2,'主要结论','CNM',z-1.4,red)
        self.rule(L+52,y+1,L+52,y+z+2,red,.8)
        y=self.para(L+61,y,d['decision'],B-61,z+1.05,(z+1.05)*1.56,'Song',ink)+g*.62
        if d.get('refs',{}).get('scope'):
            # Preserve the width of the fact paragraph. Link the margin marker directly.
            for j,k in enumerate(d['refs']['scope']):
                xx=L-10-15*j
                if xx<14:raise ValueError('案情只列最直接的两项出处')
                self.word(xx,y+3,str(k).zfill(2),'Number',8.4,red,'right')
                if self.c:self.c.linkURL(d['citations'][k-1][1],(xx-12,H-y-14,xx+1,H-y+2),relative=0,thickness=0)
        y=self.para(L,y,d['scope'],B,z,z*1.64)+g
        def reason(y,row,i):
            title,text=row
            y=self.head(y,title,z,'reason'+str(i+1))
            return self.para(L,y,text,B,z,z*1.64)+g
        cut=d.get('before',0)
        for i,row in enumerate(d['reasons'][:cut]):y=reason(y,row,i)
        if d.get('diagram'):y=self.flow(y,z)+g
        if d.get('ledger'):y=self.table(y,z,g)+g
        for i,row in enumerate(d['reasons'][cut:],cut):y=reason(y,row,i)
        y=self.head(y,d.get('action_title','处理意见'),z,'action')
        y=self.para(L,y,d['checklist'],B,z,z*1.6)+g
        return y-g*.38
    def draw(self,i,n,book):
        c=self.c;self.c=None
        bottom=H-65-self.notes(0)
        match=[]
        for z in (12.4,12.2,12,11.8,11.6,11.4,11.2,11,10.8,10.6,10.4):
            for gap in (25,23,21,19,17,15,13,11):
                try:y=self.body(z,gap)
                except ValueError:continue
                if y<=bottom-5:match.append((z-abs(gap-20)*.061-abs(bottom-20-y)*.009,z,gap))
        if not match:raise ValueError('本页内容偏长，请精简重复内容或将不同争点分篇。'+self.d['title'])
        self.c=c
        _,z,gap=max(match)
        self.frame(i,n,book);self.body(z,gap,True);self.notes(bottom)
        c.showPage()

def index(c,ds,start,edition=None):
    m=Memo(c,{})
    c.bookmarkPage('index'+str(start//7));c.addOutlineEntry('主要结论与目录' if not start else '主要结论与目录（续）','index'+str(start//7))
    c.setFillColor(HexColor(warm));c.rect(0,0,W,H,stroke=0,fill=1)
    m.word(L,38,'税 法 实 务','Song',11,red);m.word(R,39,'中国大陆     /     自然人','CN',9,muted,'right')
    m.rule(L,59,R,59,ink,.7)
    m.word(L,82,'自然人涉税案例分析','Song',30,ink)
    if edition:m.word(R,96,edition,'Song',13,red,'right',170)
    m.word(L,132,'主要结论与目录' if not start else '主要结论与目录（续）','Song',12,red)
    m.word(R,133,'选取篇名阅读全文','CN',9,muted,'right')
    y=159
    page=ds[start:start+7]
    changes=sum(i==0 or d.get('chapter')!=page[i-1].get('chapter') for i,d in enumerate(page))
    height=min(70,(602-changes*44)/len(page))
    last=None
    for k,d in enumerate(page):
        i=start+k
        ch=d.get('chapter','分篇意见')
        if ch!=last:
            m.rule(L,y,R,y,ink,.65)
            num=1+sum(ds[j].get('chapter')!=ds[j-1].get('chapter') for j in range(1,i+1))
            m.word(L,y+11,'第'+'一二三四五六七八九十'[num-1]+'章' if num<=10 else str(num),'Song',11.5,red)
            m.word(L+57,y+9,ch,'Song',15.7,ink,width=B-62)
            y+=44
        last=ch
        m.word(L+57,y,d['title'],'Song',13.2,ink,width=B-190)
        m.word(R-40,y+2,d['kind'],'CN',8.4,muted,'right',110)
        m.word(R,y-1,str(i+1).zfill(2),'Number',13,red,'right')
        if height>34:
            short=d.get('synopsis') or d['decision']
            z=11.1
            while z>=9 and len(split(short,B-59,'Text',z))>(2 if height>52 else 1):z-=.25
            if z<9:raise ValueError('请在 synopsis 中为本案提供一句简明结论')
            m.para(L+57,y+21,short,B-59,z,z*1.38,'Text',body)
        c.linkRect('', 'case'+str(i),(L+45,H-y-height+6,R,H-y+5),relative=0,thickness=0)
        y+=height
        if k+1<len(page) and page[k+1].get('chapter')==ch:m.rule(L+57,y-10,R,y-10,line,.4)
    m.rule(L,H-66,R,H-66,ink,.6)
    m.word(L,H-46,'点击篇名进入正文。文中引注与页末出处均可查阅原文。' if all(d.get('refs') for d in ds) else '各篇页末所列法条、通报和政策解读均可点阅原文。','Text',10.2,muted)
    c.showPage()

def make(paths,out,publishing=False,edition=None):
    fonts()
    if out.exists():raise ValueError('文件已存在，请换新路径 '+str(out))
    docs=[]
    for folder in paths:
        if not publishing:
            import tax_evidence as evidence
            evidence.check_packet(folder)
        res=json.loads((folder/'result.json').read_text(encoding='utf-8'));b=(folder/'brief.json').read_bytes()
        if hashlib.sha256(b).hexdigest()!=res['brief_sha256']:raise ValueError('文稿已变化，请重新生成整案')
        if res['status']=='VERIFIED':
            for f,k in [('Case.lean','case_sha256'),('Claim.lean','claim_sha256')]:
                if hashlib.sha256((folder/f).read_bytes()).hexdigest()!=res[k]:raise ValueError('证明文件已变化')
        elif res['status']!='NEED_FACTS':raise ValueError('案件状态不能交付')
        docs.append(json.loads(b))
    types=[isinstance(d['citations'][0],dict) for d in docs]
    if any(types):
        if not all(types):raise ValueError('请把旧案补齐法源摘要和本案适用后再合订')
        import tax_opinion
        return tax_opinion.make(docs,out,edition)
    buf=io.BytesIO();c=Canvas(buf,pagesize=A4,pageCompression=1,invariant=1,lang="zh-CN")
    c.setAuthor('税法实务');c.setTitle('自然人涉税案例分析' if len(docs)>1 else docs[0]['title'])
    if len(docs)>1:
        for start in range(0,len(docs),7):index(c,docs,start,edition)
    for i,d in enumerate(docs):
        c.bookmarkPage('case'+str(i))
        if len(docs)>1 and d.get('chapter'):
            if not i or d['chapter']!=docs[i-1].get('chapter'):
                c.bookmarkPage('chapter'+str(i));c.addOutlineEntry(d['chapter'],'chapter'+str(i))
            c.addOutlineEntry(d['title'],'case'+str(i),level=1)
        else:c.addOutlineEntry(d['title'],'case'+str(i))
        Memo(c,d).draw(i+1,len(docs),len(docs)>1)
    c.save()
    out.parent.mkdir(parents=True,exist_ok=True)
    with out.open('xb') as f:f.write(buf.getvalue())
