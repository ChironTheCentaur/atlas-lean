#!/usr/bin/env python3
"""Rewrite a cut box chart (gen_chart_fexk.py, whole or split) in the small form: no stored nets at the cuts.
usage: shrink.py SRCDIR OUTDIR BASE MODPRE   (reads BASE.lean and BASE_*.lean; writes the small modules; prints statistics)
Env: LEAF (nodes of an uncut part, 160), STUB (nodes of a cut part, 50), FILE (cost per module, 200), WHOLE (keep one module up to, 700)"""
import os,re,sys,glob
src,out,b,pre=sys.argv[1:5]; E=lambda k,d:int(os.environ.get(k,d)); LEAF,STUB,FILE,WHOLE=E('LEAF',160),E('STUB',50),E('FILE',200),E('WHOLE',700)
sys.setrecursionlimit(100000)
main=open('%s/%s.lean'%(src,b)).read(); parts=[f for f in sorted(glob.glob('%s/%s_*.lean'%(src,b))) if not re.search(r'_part\d+\.lean$',f)]
T=[open(f).read() for f in parts]+[main]
KW=r'(?:private noncomputable def |private def |noncomputable def |def |private theorem |theorem )'
def cut(t):
    i=re.search(r'\n(?=(?:set_option [^\n]* in\n+)*'+KW+')',t).start()+1; j=re.search(r'\nend \S+\s*$',t).start()
    L=[]; pend=''
    for x in re.split(r'\n(?=(?:set_option [^\n]* in\n+)*'+KW+')',t[i:j]):
        x=x.strip('\n')
        if not x: continue
        if not re.search(KW,x): assert re.fullmatch(r'(set_option [^\n]* in\s*)+',x),x[:200]; pend+=x+'\n'; continue
        L.append(pend+x); pend=''
    return t[:i],L,t[j:].strip('\n')
C=[cut(t) for t in T]; nm=lambda x: re.search(KW+r'(\S+)',x).group(1)
dec=[re.sub(r'^((?:set_option [^\n]* in\n+)*)private ',r'\1',x) for c in C for x in c[1]]; dec=list(dict.fromkeys(dec)); N={nm(x):x for x in dec}; assert len(N)==len(dec),'duplicate names'
if 'stub_tr_ch' not in N:
    print(b,'uncut: copied'); 
    for f in parts+['%s/%s.lean'%(src,b)]: open(out+'/'+os.path.basename(f),'w').write(open(f).read())
    sys.exit(0)
def body(n):
    x=N[n]; return x[x.index(':=')+2:].strip()
def parse(s):
    tk=re.findall(r'\(|\)|[^\s()]+',s); i=0
    def go():
        nonlocal i
        if tk[i]=='(':
            i+=1; r=go(); assert tk[i]==')'; i+=1; return r
        t=tk[i]; i+=1
        if t in('.P','.G'): return t
        if t=='.M': r=('M',int(tk[i]),int(tk[i+1])); i+=2; return r
        assert t=='.node',t; a=tk[i]; i+=1; l=go(); r=go(); return (a,l,r)
    r=go(); assert i==len(tk); return r
isn=lambda t: isinstance(t,tuple) and t[0]!='M'
def fill(t,sub):
    if isn(t): return (t[0],fill(t[1],sub),fill(t[2],sub))
    if isinstance(t,tuple) and t[2]==0: return sub(t[1])
    return t
def full(sfx):
    if 'stub'+sfx in N: return fill(parse(body('stub'+sfx)),lambda k: full('%s_%d'%(sfx,k)))
    return parse(body('sub'+sfx))
tree=full('_tr_ch')
sz={}
def nn(t):
    if not isn(t): return 0
    k=id(t)
    if k not in sz: sz[k]=1+nn(t[1])+nn(t[2])
    return sz[k]
def lt(t):
    if isn(t): return '(.node %s %s %s)'%(t[0],lt(t[1]),lt(t[2]))
    return t if isinstance(t,str) else '(.M %d %d)'%t[1:]
def wrap(s,ind='    '):
    o=[];l=ind
    for w in s.split(' '):
        if len(l)+1+len(w)>98 and l.strip(): o.append(l); l=ind+w
        else: l+=(' ' if l.strip() else '')+w
    return '\n'.join(o+[l])
chunks=[]   # dict(tree text, x, y, stub, holes, proof, cost, depth)
def chunk(t,xe,ye,dep):
    k=len(chunks); c={}; chunks.append(c); c.update(x=xe,y=ye,dep=dep)
    if nn(t)<=LEAF: c.update(tree=lt(t),holes=None,cost=nn(t)+dep); return k
    exp={id(t)}; fr=[t[1],t[2]]
    while len(exp)<STUB:
        fr.sort(key=nn); u=fr[-1]
        if nn(u)<=LEAF: break
        fr.pop(); exp.add(id(u)); fr+=[u[1],u[2]]
    hs=[]; extra=0
    def walk(u,X,Y,d):
        nonlocal extra
        if not isn(u): return lt(u),'trivial'
        if id(u) not in exp:
            if nn(u)<=8: extra+=nn(u); return lt(u),triv(u)
            j=chunk(u,X,Y,d); hs.append(j); return '(.M %d 0)'%(len(hs)-1),'h_%d'%j
        L=walk(u[1],'(halve cfg %s 0 false %s)'%(u[0],X),'(halve cfg %s 0 true %s)'%(u[0],Y),d+1)
        R=walk(u[2],'(halve cfg %s 1 false %s)'%(u[0],X),'(halve cfg %s 1 true %s)'%(u[0],Y),d+1)
        return '(.node %s %s %s)'%(u[0],L[0],R[0]),'(And.intro %s %s)'%(L[1],R[1])
    def triv(u): return '(And.intro %s %s)'%(triv(u[1]),triv(u[2])) if isn(u) else 'trivial'
    s,p=walk(t,'x_%d'%k if k else 'x_tot','y_%d'%k if k else 'y_tot',dep)
    c.update(tree=s,holes=hs,proof=p,cost=len(exp)+extra+dep); return k
n0=nn(tree); chunk(tree,None,None,0)
x=lambda k:'x_%d'%k if k else 'x_tot'; y=lambda k:'y_%d'%k if k else 'y_tot'
names=set(N); tn='tn_'; xn='xp_'
ren=lambda s: re.sub(r'\bh_(\d+)\b',r'hn_\1',re.sub(r'\b([xy])_(\d+)\b',r'\1p_\2',s))
D=[];K=[];A=[]
for k in range(len(chunks)-1,-1,-1):
    c=chunks[k]; ty='def'
    if c['holes'] is None: D.append('def tn_%d : Tree :=\n%s'%(k,wrap(c['tree'])))
    else:
        D.append('def sn_%d : Tree :=\n%s'%(k,wrap(c['tree']))); D.append('def tn_%d : Tree :=\n%s'%(k,wrap('fillS ['+', '.join('tn_%d'%j for j in c['holes'])+'] sn_%d'%k)))
X=[]
for k,c in enumerate(chunks):
    if k: X+=['noncomputable def xp_%d : ℕ :=\n%s'%(k,wrap(ren(c['x'])[1:-1])),'noncomputable def yp_%d : ℕ :=\n%s'%(k,wrap(ren(c['y'])[1:-1]))]
D+=X
xy=lambda k:ren(x(k)+' '+y(k))
for k in range(len(chunks)-1,-1,-1):
    c=chunks[k]
    if c['holes'] is None: K.append((c['cost'],'theorem hn_%d : check cfg tn_%d %s = true := by\n  decide +kernel'%(k,k,xy(k))))
    else:
        K.append((c['cost'],'theorem hs_%d : checkSkip cfg sn_%d %s = true := by\n  decide +kernel'%(k,k,xy(k))))
        A.append('theorem hn_%d : check cfg tn_%d %s = true :=\n  check_fillS sn_%d %s hs_%d\n%s'%(k,k,xy(k),k,xy(k),k,wrap(ren(c['proof']))))
drop=re.compile(r'(hx|hy|sub|stub|HS|hS|hcut|hsub)_|hchk$'); drop2={'hx','hy'}
keep=[d for d in dec if not re.match(r'(hx|hy|sub|stub|HS|hS|hcut|hsub)_|hchk$|checkCut_node$',nm(d))]
order={}
defs=[d for d in keep if ' def ' in ' '+d.split(':')[0]+' ']; P=[d for d in keep if re.match(r'(hp|hqB)_\d+$',nm(d))]
rest=[d for d in keep if d not in defs and d not in P]
Q=[d for d in rest if 'decide +kernel' in d and nm(d) not in('hJ','hc')]; R=[d for d in rest if d not in Q]
fin=R[-1]; assert fin.count('(fillT HS_tr_ch stub_tr_ch) hchk')==1; R[-1]=fin.replace('(fillT HS_tr_ch stub_tr_ch) hchk','tn_0 hn_0')
head,tail=C[0][0] if T[0] is not main and '_D' in parts[0] else C[-1][0],C[-1][2]
head=re.sub(r'public import \S*\.%s_\S+\n'%b,'',head); head=head.replace('.T2a.FastCut\n','.T2a.FastCutPath\n').replace('T2a.FastCut ','T2a.FastCutPath ')
assert 'FastCutPath\n' in head and head.count('T2a.FastCut ')==0
l=[q.end() for q in re.finditer(r'public import [^\n]+\n',head)][-1]
def wr(n,imps,ds): open('%s/%s.lean'%(out,n),'w').write(head[:l]+''.join('public import %s.%s\n'%(pre,i) for i in imps)+head[l:]+'\n\n'.join(ds)+'\n\n'+tail+'\n')
for f in glob.glob('%s/%s_*.lean'%(out,b))+glob.glob('%s/%s.lean'%(out,b)): os.remove(f)
if n0<=WHOLE: wr(b,[],defs+D+P+Q+[k for _,k in K]+A[:0]+A+R); m=1
else:
    wr(b+'_D',[],defs+D); wr(b+'_P',[b+'_D'],P); wr(b+'_Q',[b+'_D'],Q); G=[[]]; s=0
    for c,k in sorted(K,key=lambda q:-q[0]):
        if G[-1] and s+c>FILE: G.append([]); s=0
        G[-1].append(k); s+=c
    for i,g in enumerate(G): wr('%s_K%d'%(b,i),[b+'_D'],g)
    wr(b,[b+'_P',b+'_Q']+['%s_K%d'%(b,i) for i in range(len(G))],A+R); m=4+len(G)
print(b,'nodes',n0,'chunks',len(chunks),'stubs',len(A),'max depth',max(c['dep'] for c in chunks),'modules',m,'bytes',sum(os.path.getsize(f) for f in glob.glob('%s/%s_*.lean'%(out,b))+glob.glob('%s/%s.lean'%(out,b))),'was',sum(map(len,T)))
