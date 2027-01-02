"""pA: scalar side conditions of the 15 tabA pole files (certificates/pairs/26-24/pole_*.json, CertAF).
usage: gen_scalars_A.py DEP OUT.lean [PLANT]   (run with the atlas-lean tree at /home/user/atlas-lean)
Per file k (sA_k of Table2Rest.lean): caps b, slopes w; `A<k>_caps` (mark bound h and poleCap a b R are the
file's), `A<k>_below` (R/4 + b h < 1), and per count row l of `lat` (read as the deposit's pole.py reads kind
pole-26-24-counts: [m,q,v,c] or [m,q,v,c,L-,L+]; v = 0 -> Lemma C.4(b), v > 0 -> Lemma C.5(b), a 4-entry
row with v > 0 has L- = 128, L+ = 0): `A<k>_cnt<l>` = the hypotheses IsTermF.countB / countD ask, by norm_num.
q in 10^-6, v in 10^-3 (pole.py read_counts). Every number is read from the files.
PLANT 'cap': file 1's w[0][0] + 10^-6 (its caps theorem must fail); 'count': file 4's first (d) count gets
q = 1/2 (its theorem must fail)."""
import sys, json, glob, hashlib, re
from fractions import Fraction as Q
DEP, OUT = sys.argv[1], sys.argv[2]
PLANT = sys.argv[3] if len(sys.argv) > 3 else ''
C = DEP + '/certificates/'
T2 = open('/home/user/atlas-lean/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Table2Rest.lean').read()
def lit(q):
    q = Q(q)
    return '(%d : ℝ)' % q.numerator if q.denominator == 1 else '(%d / %d : ℝ)' % (q.numerator, q.denominator)
def m2(M):
    return '![![%s, %s], ![%s, %s]]' % tuple(lit(x) for row in M for x in row)
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
poles = sorted(glob.glob(C + 'pairs/26-24/pole_*.json'), key=lambda p: Q(p.split('pole_')[1].split('-')[0]))
sl = dict(re.findall(r'noncomputable def sA_(\d+) : Slice241 := ⟨([^⟩]*)⟩', T2))
assert len(poles) == 15 and len(sl) == 15
U = Q(10 ** 6)
RT = 'D4Packing.Radial.CountTest, D4Packing.Radial.Acoef, D4Packing.Radial.Bcoef, D4Packing.Radial.thetaC, D4Packing.Radial.rtC'
out = []; ncounts = []
for k, p in enumerate(poles, 1):
    d = json.load(open(p)); sname = 'sA_%d' % k; nm = 'A%d' % k
    assert d['n'] == [24, 1] and d['units'] == 2 ** 192
    # the slice's (R_lo, R_hi) must match the file name
    lo, hi = p.split('pole_')[1][:-5].split('-')
    vals = [Q(x.split(':')[0].strip(' ()')) for x in sl[str(k)].split(',')[:2]]
    assert vals == [Q(lo), Q(hi)], (k, vals, lo, hi)
    h = Q(d['h'][0]) / U
    B = [[Q(x) / U for x in r] for r in d['b']]
    W = [[Q(x) / U for x in r] for r in d['w']]
    if PLANT == 'cap' and k == 1:
        W[0][0] += 1 / U
    rel = p.split('certificates/')[1]; base = rel.split('/')[-1]
    out.append('/-! ### tabA slice %d, `%s`\n\nsha256 `%s` -/\n' % (k, rel, sha(p)))
    out.append('/-- The caps `b` of `%s` (units `10⁻⁶`). -/\nnoncomputable def b%s : Fin 2 → Fin 2 → ℝ :=\n  %s\n' % (base, nm, m2(B)))
    out.append('/-- The slopes `w` of `%s` (units `10⁻⁶`). -/\nnoncomputable def w%s : Fin 2 → Fin 2 → ℝ :=\n  %s\n' % (base, nm, m2(W)))
    out.append('''/-- **The file's mark bound and caps are the statement's** (`h = %s`, caps `poleCap a b R`). -/
theorem %s_caps : %s.h = %s ∧
    ∀ r s : Fin 2, ¬(r = 1 ∧ s = 1) → ∀ u u' : ℝ,
      poleCap %s.a %s.b %s.R r s u u' =
        b%s r s + w%s r s * u + w%s s r * u' := by
  refine ⟨by norm_num [Slice241.h, %s], fun r s hrs u u' => ?_⟩
  fin_cases r <;> fin_cases s <;> simp at hrs <;>
    norm_num [poleCap, mul_add, add_assoc, b%s, w%s, Slice241.a, Slice241.b, Slice241.R, %s]

/-- `x_{i*} < 1`: `R/4 + b h < 1`. -/
theorem %s_below : %s.R / 4 + %s.b * %s.h < 1 := by
  norm_num [Slice241.R, Slice241.b, Slice241.h, %s]
''' % (lit(h), nm, sname, lit(h), sname, sname, sname, nm, nm, nm, sname, nm, nm, sname,
       nm, sname, sname, sname, sname))
    nc = 0; first_d = True
    for l, row in enumerate(d['lat'], 1):
        assert len(row) in (4, 6)
        m, q, v, c = row[:4]
        Lm, Lp = (row[4], row[5]) if len(row) == 6 else ((128, 0) if v else (0, 0))
        q = Q(q) / U; v = Q(v) / 1000
        assert c >= 0
        a = '%s.a' % sname
        if v == 0:
            out.append('''/-- Count %d of `%s`: Lemma C.4 (b), `(q', m') = (%s, %d)`, coefficient `%d · 2⁻¹⁹²`. -/
theorem %s_cnt%d : D4Packing.Radial.CountTest %s %d %s := by
  norm_num [%s, Slice241.a, %s]
''' % (l, base, q, m, c, nm, l, lit(q), m, a, RT, sname))
        else:
            assert m == 6
            if PLANT == 'count' and k == 4 and first_d:
                q = Q(1, 2)
            first_d = False
            qq, vv, LM, LP = lit(q), lit(v), lit(Lm), lit(Lp)
            hs = '(%s - %s / %s)' % (qq, vv, LM)
            out.append('''/-- Count %d of `%s`: Lemma C.5 (b), `q' = %s`, `v' = %s`, `L₋ = %d`, `L₊ = %d`,
coefficient `%d · 2⁻¹⁹²`: the hypotheses of `IsTermF.countD`. -/
theorem %s_cnt%d :
    0 < %s ∧ %s ≤ %s ∧ 0 ≤ %s ∧ 0 < %s ∧ 1 / 2 + %s < %s ∧ %s < %s ∧
    (1 / 2 + %s) * (1 + 2 * %s ^ 2) < 3 * %s ^ 2 ∧
    %s ≤ 2 * %s * %s * (1 - %s ^ 2) ∧
    %s * %s * (1 - %s ^ 2) ^ 2 ≤ %s * (1 - (1 / 2 + %s)) * (1 - %s ^ 2) ∧
    D4Packing.Radial.CountTest %s 7 %s ∧ D4Packing.Radial.CountTest %s 6 (%s * %s) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [%s, Slice241.a, %s]
''' % (l, base, q, v, Lm, Lp, c, nm, l,
       LM, LP, LM, LP, vv, a, hs, hs, qq,
       a, hs, hs,
       qq, LM, a, qq,
       LP, a, hs, hs, a, qq,
       hs, a, qq, a, vv, RT, sname))
        nc += 1
    ncounts.append(nc)
hdr = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Counts

/-!
# Jaswal (2026): scalar data of the 15 pole certificates `CertAF` (`pairs/26-24/pole_*.json`)

Generated by `gen_scalars_A.py` from the deposit files: each file's mark bound and affine caps equal
those of `PoleCertF 24 e.h e.a e.b e.R` for its slice `e ∈ tabA`, and each count of the file meets the
hypotheses of Lemma C.4 (b) or Lemma C.5 (b) as `IsTermF.countB` / `IsTermF.countD` state them.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairsData.T2dScalarsA

open D4Packing.CasePairs D4Packing.Cases

'''
open(OUT, 'w').write(hdr + '\n'.join(out) + '\nend D4Packing.CasePairsData.T2dScalarsA\n')
print('wrote', OUT, 'counts per file', ncounts, 'total', sum(ncounts))
