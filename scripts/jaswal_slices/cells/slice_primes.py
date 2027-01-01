"""Encoding primes of each c2624 slice for CellTab.P (T2f G4b): every prime of a numerator or denominator of the
slice data b, w, h, and of a denominator of any cell coordinate in the census tables (/home/user/work/census).
A superset of what qeOKF needs: cutU/cutOM/chartXC are polynomial in the cell coordinates and divide by w, b, h only."""
import json, os, glob, re
from fractions import Fraction
def fac(n):
    f=set(); d=2
    while d*d<=n:
        while n%d==0: f.add(d); n//=d
        d+=1 if d==2 else 2
    if n>1: f.add(n)
    return f
dep='/tmp/dep/sphere-packing-dimension-4-data/certificates/pairs/26-24/'
out={}
for sl in ['2.275-2.30','2.30-2.31','2.31-2.318','2.318-2.33','2.33-2.355','2.355-2.385','2.385-2.400','2.400-2.420','2.420-2.430','2.430-2.440','2.440-2.445']:
    d=json.load(open(dep+'slice_%s.json'%sl))
    vals=[]
    def walk(x):
        if isinstance(x,list):
            if len(x)==2 and all(isinstance(v,int) for v in x): vals.append(Fraction(x[0],x[1]) if x[1] else 0)
            else:
                for y in x: walk(y)
    for k in ('b','w','h'):
        walk(d[k])
    pr=set()
    for v in vals:
        if v: pr|=fac(abs(v.numerator))|fac(v.denominator)
    cd=set()
    for f in glob.glob('/home/user/work/census/%s_t0[01]*.json'%sl):
        c=json.load(open(f))
        def w2(x):
            if isinstance(x,list):
                if len(x)==2 and all(isinstance(v,int) for v in x) and x[1]>0: cd.add(x[1])
                else:
                    for y in x: w2(y)
        for e in c['entries']: w2(e['cells'])
    for q in cd: pr|=fac(q)
    out[sl]=sorted(pr)
    print(sl, sorted(pr)[:30], len(pr))
json.dump(out,open(os.environ.get('OUT','/mnt/project-files/board-1215-sidework/BB7-T2f/g4/g4b_runs/slice_primes.json'),'w'))
