"""max of (row - bound) over every chart (F,J) of every triple type of a marked pair certificate; box charts and, for sum>1, cut cells.
Float search + local ascent, worst points re-evaluated in exact rationals. A search for violations, not a proof."""
import sys, json, itertools, numpy as np
from fractions import Fraction as Q
DEP=sys.argv.pop(1); REL=sys.argv.pop(1); CK=DEP+'/checker/marked'  # usage: scan.py DEPOSIT_DIR pairs/..json SEED TYPE[cut] [K N]
sys.path[:0]=[CK,CK+'/two_class',CK+'/fixed_steps']
import marked as M
raw=json.load(open(DEP+'/certificates/'+REL))
_,rb=M.step_c_rows(M.Certificate({k:v for k,v in raw.items() if k in M.FIELDS}))
E=10**6; h=[Q(x,E) for x in raw['h']]; b=[[Q(x,E) for x in r] for r in raw['b']]; w=[[Q(x,E) for x in r] for r in raw['w']]
ends=((0,1),(0,2),(1,2)); rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
VAL='01n'; ONE=Q(1)
def aff(c=0,a=0,d=0): return (Q(c),Q(a),Q(d))
def box_cell(F,H): return [ (aff(0),aff(0)) if f=='0' else (aff(H[i]),aff(H[i])) if f=='1' else (aff(0),aff(H[i])) for i,f in enumerate(F)]
def run(tag,t,J,cell,T,big,d,C):
    H=[h[r] for r in t]; W=[(w[t[i]][t[j]],w[t[j]][t[i]]) for i,j in ends]; B=[b[t[i]][t[j]] for i,j in ends]
    sw=[i for i in range(3) if cell[i][0]!=cell[i][1]]; fr=[e for e in range(3) if e not in J]; nv=len(sw)+len(fr)
    def pt(z,num):
        u=[];k=0
        for i in range(3):
            ev=lambda f:(num(f[0])+num(f[1])*(u[0] if i>0 else 0)+num(f[2])*(u[1] if i>1 else 0))
            lo,hi=ev(cell[i][0]),ev(cell[i][1])
            if i in sw: u.append(lo+z[k]*(hi-lo)); k+=1
            else: u.append(lo+0*z[0] if nv else lo)
        x=[]
        for e,(i,j) in enumerate(ends):
            cap=num(B[e])+num(W[e][0])*u[i]+num(W[e][1])*u[j]
            if e in fr: x.append(-1+z[k]*(cap+1)); k+=1
            else: x.append(cap)
        return u,x
    def f(z):
        u,x=pt(z.T if nv else [np.zeros(len(z))]*1,float)
        u=[np.broadcast_to(a,(len(z),)) for a in u]; x=[np.broadcast_to(a,(len(z),)) for a in x]
        V=[np.vander(a,d,increasing=True) for a in x]
        Y=np.einsum('iabc,nc->iabn',C,V[2],optimize=True); Y=np.einsum('iabn,nb->ian',Y,V[1]); Y=np.einsum('ian,na->in',Y,V[0])
        g=1+2*x[0]*x[1]*x[2]-x[0]**2-x[1]**2-x[2]**2
        return np.where(g>=-1e-15,Y[0]+Y[1]*u[0]+Y[2]*u[1]+Y[3]*u[2],-np.inf)
    n=6000; e_=lambda q: q**4
    z=np.concatenate([rng.random((n,nv)),e_(rng.random((n,nv))),1-e_(rng.random((n,nv))),np.where(rng.random((n,nv))<.5,e_(rng.random((n,nv))),1-e_(rng.random((n,nv))))]) if nv else np.zeros((1,0))
    if nv: z=np.concatenate([z,np.array(list(itertools.product((0,.5,1.),repeat=nv)))])
    y=f(z)
    if nv:
        o=np.argsort(-y)[:120]; z,y=z[o],y[o]; s=.1
        for it in range(50):
            for _ in range(3):
                q=np.clip(z+rng.normal(size=z.shape)*s*(rng.random(z.shape)<.7),0,1); r=f(q); g=r>y; z[g],y[g]=q[g],r[g]
            s*=.75
    k=int(y.argmax())
    if not np.isfinite(y[k]): print(f'{tag:34s} EMPTY (gram<0 everywhere sampled)',flush=True); return y[k]
    zz=[Q(float(v)) for v in z[k]]; u,x=pt(zz,lambda v:v)if nv else pt([Q(0)],lambda v:v)
    ex=sum((T3*np.prod([Q(1)])*1) for T3 in [Q(0)])
    pw=[[Q(1)] for _ in range(3)]
    for i in range(3):
        for _ in range(d): pw[i].append(pw[i][-1]*x[i])
    ex=sum(v*pw[0][m[0]]*pw[1][m[1]]*pw[2][m[2]]*(ONE if not any(m[3:]) else u[list(m[3:]).index(1)]) for m,v in T.items())/big
    print(f'{tag:34s} max {float(ex):+.3e}  x {[round(float(v),4) for v in x]} u {[round(float(v),4) for v in u]}',flush=True); return float(ex)
def load(t):
    T={tuple(int(a) for a in m):Q(int(v.p),int(v.q)) for m,v in rb[t].to_dict().items()}
    assert all(sum(m[3:])<=1 for m in T); big=max(abs(v) for v in T.values()); d=max(max(m[:3]) for m in T)+1
    C=np.zeros((4,d,d,d))
    for m,v in T.items(): C[(0 if not any(m[3:]) else 1+list(m[3:]).index(1),)+m[:3]]=float(v/big)
    return T,big,d,C
if __name__=='__main__':
    H=h[0]; s1=1-2*H; K,Nn=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>3 else (0,1); cnt=[0]
    run0=run
    def run(*a):
        cnt[0]+=1
        if (cnt[0]-1)%Nn==K: run0(*a)
    print('h',[float(x) for x in h],'sum000',float(3*H),'types',[t for t in rb if len(t)==3])
    want=sys.argv[2]
    for t in [t for t in rb if len(t)==3]:
        ts=''.join(map(str,t))
        if ts!=want[:3]: continue
        L=load(t); HH=[h[r] for r in t]
        if want.endswith('cut'):
            a0,ah=aff(0),aff(H)
            CELLS={'11n':[[(ah,ah),(ah,ah),(a0,aff(s1))]],
             '1nn':[[(ah,ah),(a0,aff(s1)),(a0,ah)],[(ah,ah),(aff(s1),ah),(a0,aff(1-H,0,-1))]],
             'nnn':[[(a0,aff(s1)),(a0,ah),(a0,ah)],[(aff(s1),ah),(a0,aff(1-H,-1)),(a0,ah)],[(aff(s1),ah),(aff(1-H,-1),ah),(a0,aff(1,-1,-1))]]}
            CELL3={'11n':[[(ah,ah),(ah,ah),(aff(s1),aff(s1))]],'1nn':[[(ah,ah),(aff(s1),ah),(aff(1-H,0,-1),)*2]],
             'nnn':[[(aff(s1),ah),(aff(1-H,-1),ah),(aff(1,-1,-1),)*2]]}
            for F,k in (('11n',1),('1nn',2),('nnn',3)):
                for J in itertools.combinations(range(4),k):
                    for i,c in enumerate((CELL3 if 3 in J else CELLS)[F]): run(f't{ts} cut {F} J{J} cell{i}',t,J,c,*L)
        else:
            for F in itertools.product(VAL,repeat=3):
                for J in itertools.combinations(range(3),F.count('n')): run(f't{ts} box {"".join(F)} J{J}',t,J,box_cell(F,HH),*L)
