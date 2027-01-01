"""Writes T2a/W19: the c241 kit's triple engine widened from 16 to 19 Legendre forms per class (k <= 18),
under new names beside the originals (landing owner 12-31: do not edit FastFEx/FExBridge).
usage (from the atlas root): python3 -I scripts/jaswal-t2d-poleA/kit19/mk19.py
legData 16-18 come from the Legendre recurrence; the same computation reproduces entries 0-15."""
import re,os,sys,hashlib
P='MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/'
src={'T2a/FastFEx':'T2a/W19/FastFEx','T2a/FastFExPieces':'T2a/W19/FastFExPieces','T2a/FExBridge':'T2a/W19/FExBridge',
     'T2a/FExCut':'T2a/W19/FExCut','T2a/FExPole':'T2a/W19/FExPole','RootB/Cells/FExDecEq':'T2a/W19/FExDecEq',
     'T2a/FExUpSalted':'T2a/W19/FExUpSalted'}
def ren(t):
    t=re.sub(r'\bT2a\.(FastFExPieces|FastFEx|FExBridge|FExCut|FExPole|FExUpSalted)\b',r'T2a.W19.\1',t)
    t=t.replace('Pairs.RootB.Cells.FExDecEq','Pairs.T2a.W19.FExDecEq')
    return t
leg=[(16,15,[300540195,-1163381400,1825305300,-1487285800,669278610,-162954792,19399380,-875160,6435]),
     (17,15,[583401555,-2404321560,4071834900,-3650610600,1859107250,-535422888,81477396,-5542680,109395]),
     (18,16,[2268783825,-9917826435,18032411700,-17644617900,10039179150,-3346393050,624660036,-58198140,2078505,-12155])]
def hk_text(k,p,cs):
    m=k//2; A='(z - x * y)'; B='((1 - x ^ 2) * (1 - y ^ 2))'
    terms=[]
    for j,c in enumerate(cs):
        e=2*(m-j); s=str(abs(c))
        if e>0: s+=' * %s ^ %d'%(A,e)
        if j==1: s+=' * %s'%B
        elif j>1: s+=' * %s ^ %d'%(B,j)
        terms.append(('-' if c<0 else '+',s))
    body=terms[0][1]+''.join(' %s\n        %s'%(sg,s) for sg,s in terms[1:])
    pre='%s * ('%A if k%2 else '('
    return '  have h%d : D4Packing.Engine.Hk %d x y z =\n      %s%s) / %d := by\n    rw [Hk_step %d, h%d, h%d]; norm_num; ring\n'%(k,k,pre,body,2**p,k-2,k-1,k-2)
out={}
for a,b in src.items():
    t=ren(open(P+a+'.lean').read())
    if a=='T2a/FastFEx':
        old="  | 15 => (11, [9694845, -35102025, 50702925, -37182145, 14549535, -2909907, 255255, -6435])\n"
        assert t.count(old)==1
        t=t.replace(old, old+''.join('  | %d => (%d, [%s])\n'%(k,p,', '.join(map(str,cs))) for k,p,cs in leg))
        t=t.replace("for `k = 0..15`:","for `k = 0..18` (the 19-form copy, `T2a/W19`):")
    if a=='T2a/FExBridge':
        old="    rw [Hk_step 13, h14, h13]; norm_num; ring\n  interval_cases k\n"
        assert t.count(old)==1
        t=t.replace(old,"    rw [Hk_step 13, h14, h13]; norm_num; ring\n"+''.join(hk_text(*x) for x in leg)+"  interval_cases k\n")
        old="  · rw [h15]; simp [legData, sum_range_succ]; ring\n"
        assert t.count(old)==1
        t=t.replace(old,old+''.join('  · rw [h%d]; simp [legData, sum_range_succ]; ring\n'%k for k,_,_ in leg))
        for o,n in [("private theorem Hk_closed (k : ℕ) (hk : k ≤ 15)","private theorem Hk_closed (k : ℕ) (hk : k ≤ 18)"),
                    ("private theorem legData_len (k : ℕ) (hk : k ≤ 15)","private theorem legData_len (k : ℕ) (hk : k ≤ 18)"),
                    ("have hk14 : k ≤ 15 := by omega","have hk14 : k ≤ 18 := by omega"),
                    ("`D4Packing.Engine.Hk` for `k ≤ 15`","`D4Packing.Engine.Hk` for `k ≤ 18`"),
                    ("## Closed-form Legendre `H_k` (`k ≤ 15`)","## Closed-form Legendre `H_k` (`k ≤ 18`)"),
                    ("has at most 16\nblocks","has at most 19\nblocks"),
                    ("plus symmetry and `nr ≤ 16`","plus symmetry and `nr ≤ 19`")]:
            assert t.count(o)==1,o; t=t.replace(o,n)
    n16=len(re.findall(r'(≤ 16\b|Nat\.ble \(T\.fd\.nr α r\) 16\b)',t))
    t=re.sub(r'≤ 16\b','≤ 19',t); t=re.sub(r'Nat\.ble \(T\.fd\.nr α r\) 16\b','Nat.ble (T.fd.nr α r) 19',t)
    out[b]=(t,n16)
os.makedirs(P+'T2a/W19',exist_ok=True)
for b,(t,n) in out.items():
    open(P+b+'.lean','w').write(t); print(b,'16->19 replacements',n,hashlib.sha256(t.encode()).hexdigest()[:16])
