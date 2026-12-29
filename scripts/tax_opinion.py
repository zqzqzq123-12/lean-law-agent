"""Printable, navigable Chinese opinions. The law and its application face each other."""
from tax_pdf import Memo, fonts, W,H,L,R,B,split,measure,Canvas,HexColor,A4
import io,math
forest='#184D47'
deep='#1C322F'
slate='#505F5C'
gray='#69736E'
ivory='#FBF9F3'
tea='#934528'
stroke='#CDCFC6'
NUM='一二三四五六七八九十'
def label(n):return '%02d'%n

def split_title(title,width,face,size):
    """Prefer a complete document number or article range on the second line."""
    from functools import lru_cache
    rows=split(title,width,face,size)
    if len(rows)<2:return rows
    @lru_cache(None)
    def best(i,n):
        remaining=title[i:].lstrip()
        if not remaining:return (float('inf'),[])
        if n==1:
            wid=measure(remaining,face,size)
            if wid>width:return (float('inf'),[])
            return (max(0,0.32-wid/width)*12,[remaining])
        best_cost=float('inf')
        answer=[]
        for j in range(i+1,len(title)):
            first=title[i:j].strip()
            if not first:continue
            w=measure(first,face,size)
            if w>width:break
            if w<width*.30 or title[j] in '》）〕、。，】' or title[j-1] in '《（〔【':continue
            if title[j-1].isdigit() and title[j].isdigit():continue
            rest,tail=best(j,n-1)
            quality=0 if title[j] in '（《' or title[j-1] in '》）' else (.18 if title[j]=='第' else 1.2)
            cost=rest+quality+(1-w/width)**2
            if cost<best_cost:
                best_cost=cost
                answer=[first]+tail
        return best_cost,answer
    return best(0,len(rows))[1] or rows

def groups(d,z):
    sizes=[]
    for r in d['citations']:
        titleRows=split_title(r['title'],B-80-measure(r['kind'],'CN',8.5),'Song',z+.65)
        lines=max(len(split(r[k],(B-28)/2,'Text',z)) for k in ('rule','application'))
        sizes.append((len(titleRows)*(z+4)+8+lines*z*1.50, titleRows))
    return sizes

def allocation(d):
    # Prefer one article sheet. If that would require tiny text, break between sources.
    for count in range(1,len(d['citations'])+1):
        for size in (12.6,12.4,12.2,12,11.8,11.6,11.4,11.2,11,10.8,10.6):
            rows=groups(d,size)
            slots=[]; page=[];y=0
            for i,(h,_) in enumerate(rows):
                if page and y+h+12>623:
                    slots.append(page);page=[];y=0
                if h+12>623:raise ValueError('单条释义过长，请收窄到本案相关的条文')
                y+=h+12;page.append(i)
            if page:slots.append(page)
            if len(slots)>count:continue
            if len(slots)>1:
                # Minimize orphans, then balance adjacent sheets.
                for j in range(len(slots)-1,0,-1):
                    a,b=slots[j-1],slots[j]
                    ht=lambda g:sum(rows[i][0]+12 for i in g)
                    while len(a)>1 and ht(b+[a[-1]])<=623 and ht(a)-ht(b)>rows[a[-1]][0]+12:
                        b.insert(0,a.pop())
            return (size,rows,slots)
    raise ValueError('请缩短出处释义')

class Opinion(Memo):
    def __init__(self,c,d,i,page,count):
        super().__init__(c,d)
        self.i=i
        self.page=page
        self.book=count>1
        self.case='case'+str(i)
        self.contents='index'+str(i//7)
    def link(self,key,x,y,w,h):
        if self.c:self.c.linkRect('',key,(x,H-y-h,x+w,H-y),relative=0,thickness=0)
    def arrow(self,x,y,color=forest):
        self.rule(x,y+6,x+6,y,color,.8)
        self.rule(x+1,y,x+6,y,color,.8)
        self.rule(x+6,y,x+6,y+5,color,.8)
    def header(self,folio,annex=False):
        d=self.d
        c=self.c
        c.setFillColor(HexColor('#FFFefa'));c.rect(0,0,W,H,stroke=0,fill=1)
        self.rule(L,33,L+17,33,forest,2)
        self.word(L+24,27,'税 法 实 务','Song',10.6,forest)
        self.word(L+100,28,('案  '+label(self.i+1)+'     /     ' if self.book else '')+('法源释义' if annex else '法律分析'),'CN',9,slate,width=120)
        self.word(R,28,d.get('topic','中国内地')+'    ·    '+d['period'],'CN',9.2,slate,'right',B-224)
        self.rule(L,48,R,48,deep,.6)
        self.rule(L,H-51,R,H-51,stroke,.55)
        self.word(L,H-36,d['kind']+'     /     '+d['as_of'].replace('-','.'),'CN',8.7,slate,width=181)
        if self.book:
            self.word(W/2,H-36,'返回目录','CN',9.3,forest,'center')
            self.link(self.contents,W/2-30,H-45,60,25)
        text='回看分析' if annex else '查看依据与适用'
        self.word(R-43,H-36,text,'CN',9.3,forest,'right')
        self.link(self.case if annex else self.case+'p0',R-120,H-45,84,25)
        self.word(R,H-40,label(folio),'Number',14,tea,'right')
    def cites(self,y,key):
        ids=self.d['refs'].get(key,[])
        if not ids:return 0
        x=R
        for k in reversed(ids):
            self.word(x,y,label(k),'Number',9.4,forest,'right')
            self.link(self.case+'s'+str(k),x-15,y-3,17,16)
            x-=19
        self.word(x-1,y,'依据','CN',8.6,gray,'right')
        return R-x+27
    def step(self,y,s,z,key=None):
        self.step_index+=1
        self.word(L,y+1,label(self.step_index),'Number',z-.1,tea)
        reserve=self.cites(y+3,key)
        self.word(L+26,y,s,'Song',z+1.7,deep,width=B-30-reserve)
    def body(self,z,g,draw=False):
        d=self.d;y=70;self.step_index=0
        self.word(L,y,d['title'],'Song',24.3,deep,width=B)
        y+=40
        self.word(L,y+2,'主要结论','CNM',10.7,tea)
        last=self.para(L+65,y,d['decision'],B-65,z+1.15,(z+1.15)*1.52,'Song',deep)
        self.rule(L+53,y+1,L+53,last-5,tea,.95)
        y=last+g*.63
        if d['refs'].get('scope'):
            for j,k in enumerate(d['refs']['scope']):
                xx=L-9-15*j
                self.word(xx,y+2.6,label(k),'Number',8.5,forest,'right')
                self.link(self.case+'s'+str(k),xx-14,y,16,16)
        y=self.para(L,y,d['scope'],B,z-.2,z*1.57,'Text',slate)
        y+=g*.43
        self.rule(L,y,R,y,stroke,.5);y+=g*.66
        def reason(y,i):
            a,b=d['reasons'][i]
            y=self.head(y,a,z,'reason'+str(i+1))
            return self.para(L,y,b,B,z,z*1.58)+g
        cut=d.get('before',0)
        for i in range(cut):y=reason(y,i)
        if d.get('diagram'):y=self.flow(y,z)+g
        if d.get('ledger'):y=self.table(y,z,g)+g
        for i in range(cut,len(d['reasons'])):y=reason(y,i)
        y=self.head(y,d.get('action_title','办理意见'),z,'action')
        return self.para(L,y,d['checklist'],B,z,z*1.58)
    def draw_opinion(self):
        c=self.c;self.c=None;options=[]
        for z in (12.8,12.6,12.4,12.2,12,11.8,11.6,11.4,11.2,11,10.8,10.6):
            for gap in (25,23,21,19,17,15,13,11):
                try:y=self.body(z,gap)
                except ValueError:continue
                if y<=H-64:options.append((z-abs(20-gap)*.052-abs(H-89-y)*.010,z,gap))
        if not options:raise ValueError('分析页容纳不下，请精简重复意见或另分一个争点。'+self.d['title'])
        _,z,gap=max(options);self.c=c;self.header(self.page)
        self.body(z,gap,True)
        c.showPage()
    def authority(self,offset,z,rows,part,n):
        c=self.c
        self.header(self.page+1+offset,True)
        key=self.case+'p'+str(offset)
        c.bookmarkPage(key)
        c.addOutlineEntry('依据与适用'+('  '+str(offset+1) if n>1 else ''),key,level=2 if self.book else 1)
        name=self.d.get('law_title') or self.d['title']
        self.word(L,67,name,'Song',20.8,deep,width=B-(57 if n>1 else 0))
        if n>1:self.word(R,71,f'{offset+1} / {n}','Number',12,tea,'right')
        self.word(L,104,'原文要点','CNM',10.1,forest)
        self.word(W/2+14,104,'在本案中如何适用','CNM',10.1,forest)
        self.rule(L,124,R,124,forest,.8)
        y=124;w=(B-28)/2
        free=623-sum(rows[k][0] for k in part)
        pad=min(32,free/(2*len(part)))
        for j,k in enumerate(part):
            entry=self.d['citations'][k]
            h,titles=rows[k]
            c.bookmarkHorizontalAbsolute(self.case+'s'+str(k+1),H-y+10)
            y+=pad
            start=y
            self.word(L,y+.3,label(k+1),'Number',z+.65,tea)
            for line in titles:
                self.word(L+23,y,line,'Song',z+.65,deep)
                y+=z+4
            self.word(R-48,start+1,entry['kind'],'CN',8.5,gray,'right')
            self.word(R-11,start+1,'查原文','CN',9,forest,'right')
            self.arrow(R-6,start+2)
            c.linkURL(entry['url'],(L+18,H-y-3,R+3,H-start+3),relative=0,thickness=0)
            y+=8
            self.rule(W/2,y+1,W/2,start+h-4,stroke,.45)
            self.para(L,y,entry['rule'],w,z,z*1.50,'Text','#3D4541')
            self.para(W/2+14,y,entry['application'],w,z,z*1.50,'Text',deep)
            y=start+h+pad
            if j+1<len(part):self.rule(L,y,R,y,stroke,.45)
        self.word(L,H-78,'点击文件名可查阅原文。左栏摘述与本案有关的内容。','CN',8.7,gray,width=B-90)
        if offset+1<n:
            self.word(R,H-78,'接下页','CN',9.2,forest,'right')
            self.link(self.case+'p'+str(offset+1),R-50,H-84,50,20)
        c.showPage()

def directory(c,docs,start,pages,edition):
    m=Opinion(c,docs[start],start,0,len(docs))
    key=m.contents
    c.bookmarkPage(key)
    c.addOutlineEntry('主要结论与目录'+('（续）' if start else ''),key)
    c.setFillColor(HexColor(ivory));c.rect(0,0,W,H,stroke=0,fill=1)
    m.rule(L,33,L+17,33,forest,2)
    m.word(L+24,27,'税 法 实 务','Song',10.6,forest)
    m.word(R,27,edition or '中国内地     /     自然人','CN',9.6,slate,'right',245)
    m.rule(L,48,R,48,deep,.65)
    m.word(L,71,'自然人涉税案例分析','Song',29,deep)
    m.word(L,122,'主要结论与目录','Song',13,tea)
    for x,labelText in [(R-48,'分析'),(R,'依据')]:
        m.word(x,125,labelText,'CN',9.2,slate,'right')
    page=docs[start:start+7]
    changes=sum(i==0 or d.get('chapter')!=page[i-1].get('chapter') for i,d in enumerate(page))
    row=min(77,(620-39*changes)/len(page))
    last=None;y=148
    for t,d in enumerate(page):
        i=t+start
        ch=d.get('chapter','分案意见')
        if ch!=last:
            m.rule(L,y,R,y,deep,.7)
            num=1+sum(docs[j].get('chapter')!=docs[j-1].get('chapter') for j in range(1,i+1))
            m.word(L,y+11,'第'+NUM[num-1]+'章' if num<=10 else str(num),'Song',10.6,tea)
            m.word(L+54,y+8,ch,'Song',15.4,deep,width=B-57)
            y+=39
        last=ch
        m.word(L+53,y,d['title'],'Song',13.6,deep,width=B-211)
        m.word(R-95,y+2,d['kind'],'CN',8.6,gray,'right',72)
        for x,p,a in [(R-48,pages[i],''),(R,pages[i]+1,'p0')]:
            m.word(x,y-.8,label(p),'Number',13,forest if a else tea,'right')
            m.link('case'+str(i)+a,x-28,y-6,33,24)
        short=d.get('synopsis',d['decision']);z=11.4
        while z>=9 and len(split(short,B-55,'Text',z))>(2 if row>=55 else 1):z-=.2
        if z<9:raise ValueError('请为目录写一句简明结论。'+d['title'])
        m.para(L+54,y+21,short,B-55,z,z*1.36,'Text','#363D38')
        m.link('case'+str(i),L+45,y-4,B-128,row-5)
        y+=row
        if t+1<len(page) and page[t+1].get('chapter')==ch:m.rule(L+54,y-9,R,y-9,stroke,.4)
    m.rule(L,H-51,R,H-51,deep,.6)
    m.word(L,H-36,'选取篇名阅读分析，或点击右侧页码查阅对应条文及其适用。','CN',9,slate)
    m.word(R,H-40,label(1+start//7),'Number',14,tea,'right')
    c.showPage()

def make(docs,out,edition):
    fonts()
    buf=io.BytesIO()
    c=Canvas(buf,pagesize=A4,pageCompression=1,invariant=1,lang='zh-CN')
    book=len(docs)>1
    c.setAuthor('税法实务')
    c.setTitle('自然人涉税案例分析 · 依据与适用' if book else docs[0]['title'])
    positions=[];layouts=[]
    page=math.ceil(len(docs)/7)+1 if book else 1
    for d in docs:
        layout=allocation(d)
        positions.append(page);layouts.append(layout)
        page+=1+len(layout[2])
    if book:
        for start in range(0,len(docs),7):directory(c,docs,start,positions,edition)
    for i,d in enumerate(docs):
        m=Opinion(c,d,i,positions[i],len(docs))
        c.bookmarkPage(m.case)
        if book and (not i or d.get('chapter')!=docs[i-1].get('chapter')):
            c.bookmarkPage('chapter'+str(i))
            c.addOutlineEntry(d.get('chapter','分案意见'),'chapter'+str(i))
        c.addOutlineEntry(d['title'],m.case,level=1 if book else 0)
        m.draw_opinion()
        z,rows,slots=layouts[i]
        for j,subset in enumerate(slots):m.authority(j,z,rows,subset,len(slots))
    c.save()
    out.parent.mkdir(parents=True,exist_ok=True)
    with out.open('xb') as f:f.write(buf.getvalue())
