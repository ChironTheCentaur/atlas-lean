"""G4c: the pair side of a c2624 slice (BB7-T2f), next to the frozen triple-side `tab` of gen_slice_data.py.

usage: python3 -I gen_slice_pairs.py DEPOSIT_DIR SLICE.json OUT.lean NS DATA_MODULE [--plant NAME]

Reads the slice with the deposit's own products.Certificate / build_rows (release v1) and writes
  shareP (the shares nu_{r,p} of the pair rows), tabP = { tab with share := shareP } (the triple rows are
  unchanged: MoveData.movT / sideTerm do not read `share`), moms (the file's mark moments as ClassPoly2:
  squares, clips, the nine prices, the combined moment), fdm : FormDataM = (tab.fd, mean, moms), upP (the
  pair bounds L_p in the order of tab.ps).
Self-check (exact, Fractions/flint): for every pair type p the Lean row
  rowPM sys fdm (mdK tabP kap) p  = (N/m)(G2M r s y a b + G2M s r y b a) + movP p
(G2M = G2 of tab.fd + mean-mode corrections + moments' (A_rs - d_r) a b; movP = shares, edge, flows + kappa a b)
equals the deposit's rows[p] + upper[p], with 0 residual terms. The shares are read off the residual's terms of
degree 1 in the marks and then checked with everything else. Aborts on any residual.
The counts (lat, slices 2.430-2.445) are not part of build_rows and are not emitted (G3e adds them).
--plant NAME (self-test only): drop-mean | double-price | drop-kappa | drop-clip; each must FAIL.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
from math import factorial
args = [a for a in sys.argv[1:] if not a.startswith('--plant')]
PLANT = ''
if '--plant' in sys.argv:
    PLANT = sys.argv[sys.argv.index('--plant') + 1]; args.remove(PLANT)
dep, path, out, ns, datamod = args[:5]
sys.path.insert(0, os.path.join(dep, 'checker', 'marked', 'two_class'))
sys.path.insert(0, os.path.join(dep, 'checker', 'marked'))
import products as Pm
raw_b = open(path, 'rb').read(); raw = json.loads(raw_b)
sha = hashlib.sha256(raw_b).hexdigest(); rel = path.split('certificates/')[-1]
cert = Pm.Certificate(raw)
Pm.step_a(cert, hashlib.md5(raw_b).hexdigest())
E, rows = Pm.build_rows(cert)
c, n = 2, cert.n
D = 10 ** 6
ubar = [F(v, D) for v in raw['h']]
triples, pairs = cert.triples, Pm.PAIRS
root, deg = raw['root'], raw['deg']
Qn = cert.P; K = len(Qn)
assert cert.mode == 'mean', 'G4c: slices are in the mean mode (squares present)'
assert cert.discount is None and cert.ceiling is None
q = Pm.q
x, u, v = Pm.P2.gens()

# ---------------- moments (Lean: MarkedBound/Bridge/Moments.lean, T2f/Prices.lean)
def z2(): return [F(0)] * c
def cp(c0=F(0), e=None, b=None, d=None, A=None):
    return dict(c0=F(c0), e=e or z2(), b=b or z2(), d=d or z2(), A=A or [[F(0)] * c for _ in range(c)])
def at(r, val): return [F(val) if s == r else F(0) for s in range(c)]
def classForm(c0, beta, Mx, gam):
    return cp(c0, None, beta, [Mx[s][s] + gam[s] for s in range(c)], Mx)
def M11(val): return [[F(0), F(0)], [F(0), F(val)]]
MOMS = []   # (lean text, poly)
for r in range(c):
    for a_, cc in cert.squares[r]:
        w, a = F(cc) * 10 ** 6, F(a_, 1000)
        MOMS.append((('square', r, w, a), cp(0, at(r, w * a * a), at(r, -2 * w * a), at(r, w))))
for r in range(c):
    cc = cert.clips[r]
    if cc:
        w = F(cc) * D
        if PLANT == 'drop-clip': continue
        MOMS.append((('clip', r, w, cert.h[r]), cp(0, None, at(r, w * cert.h[r]), at(r, -w))))
H1, lF, l0F = cert.h[1], cert.l, cert.l0
for j, cc in enumerate(cert.prices):
    if not cc: continue
    if PLANT == 'double-price' and j == 0: cc = 2 * cc
    if j == 0:
        w = F(cc) * D * D
        MOMS.append((('price1', w, H1, lF), classForm(-(w * H1 * lF), at(1, w * H1), M11(-w / 2), at(1, w / 2))))
    elif j == 1:
        w = F(cc) * D * D
        MOMS.append((('price2', w, H1, lF), classForm(-(2 * w * H1 * lF), at(1, w * (2 * H1 + lF)), M11(-w), z2())))
    elif j == 2:
        w = F(cc) * D
        MOMS.append((('clip', 1, w, H1), cp(0, None, at(1, w * H1), at(1, -w))))
    else:
        w, a = (F(cc), F(0)) if j == 3 else (F(cc) * 10 ** 6, F((220, 300, 400, 500, 600)[j - 4], 1000))
        MOMS.append((('classSq', 1, w, a), classForm(w * a * a, at(1, -2 * w * a), M11(w), z2())))
if any(cert.combined):
    E0, E1, E2, E3, E4 = [F(e) * D for e in cert.combined]
    h0, h1 = cert.h
    MOMS.append((('comb', E0, E1, E2, E3, E4, h0, h1, l0F),
                 classForm(E0, [E3 * h0, E1 + E2 + E4 * h1], M11(-E2), [-E3, -E4])))

# ---------------- moved terms (as gen_slice_data.py)
edge = {p: [int(z) for z in cert.edge[p]] for p in pairs}
flowT = {}
for t in triples:
    for i, j in Pm.SIDES:
        p = (t[i], t[j])
        if p[0] == p[1]:
            f0, f1 = cert.flow[t, p, 0], cert.flow[t, p, 1]
            flowT[t, p] = ([F(z) for z in f0], [F(z, 2) for z in f1], [F(z, 2) for z in f1])
        else:
            flowT[t, p] = tuple([F(z) for z in cert.flow[t, p, j_]] for j_ in range(3))
lamW = [cert.Wint[0][1], cert.Wint[1][0]]
kap = {}
for t in triples:
    sides = [(t[i], t[j]) for i, j in Pm.SIDES]
    for e, (i, j) in enumerate(Pm.SIDES):
        ang = (cert.angles[t, t[i]] + cert.angles[t, t[j]]) * lamW[t[i]] * lamW[t[j]]
        kap[t, sides[e]] = F(sides.count(sides[e]) * ang)

# ---------------- the Lean pair row, mirrored
def blen(Dd, k): return max(0, Dd - k + 1)
def layout(Dd, r, k):
    at_ = 1 if k == 0 else 0; offs = {}
    for s in range(c):
        offs[s] = at_; at_ += blen(Dd[r][s], k)
    return offs, at_
def entry(a, r, k, i, j):
    m = root[a][r][k] if k < len(root[a][r]) else []
    return m[i][j] if i < len(m) and j < len(m[i]) else 0
def om(a, r, w): return 1 - w * q(1 / ubar[r]) if a == 0 else w
def V(Mx, r, s): return Mx[c + r][c + s] - Mx[c + r][s] - Mx[r][c + s] + Mx[r][s]
def G2(r, s, xx, a, b):
    Z = Pm.zonal(K, xx); t = 0 * xx
    for k in range(K):
        Mx = Qn[k]
        t += Z[k + 1] * (a * Mx[c + r][s] + b * Mx[r][c + s] + (1 - a - b) * Mx[r][s])
    for al in range(2):
        for k in range(len(root[al][r])):
            L = blen(deg[al][r][s], k); o = layout(deg[al], r, k)[0][s]
            part = 0 * xx
            if k == 0:
                part += 2 * sum((entry(al, r, 0, 0, o + tt) * xx ** tt for tt in range(L)), 0 * xx)
            blk = sum((xx ** (t1 + t2) * entry(al, r, k, o + t1, o + t2) for t1 in range(L) for t2 in range(L)), 0 * xx)
            part += blk * (1 - xx * xx) ** k
            t += om(al, r, a) * part
    return t
def G2M(r, s, xx, a, b):
    t = G2(r, s, xx, a, b)
    if PLANT != 'drop-mean':
        Z = Pm.zonal(K, xx)
        for k in range(K):
            t += (V(Qn[k], r, s) * Z[k + 1] - V(Qn[k], r, r)) * a * b
    for _, P_ in MOMS:
        t += q(P_['A'][r][s] - P_['d'][r]) * a * b
    return t
def card(t):
    Nn = 1; used = {}
    for r in t:
        Nn *= n[r] - used.get(r, 0); used[r] = used.get(r, 0) + 1
    return Nn
def stab(t):
    m = 1
    for r in set(t): m *= factorial(t.count(r))
    return m
def pz(var, l): return sum((q(F(a)) * var ** i for i, a in enumerate(l)), 0 * var)
def coef(poly, ex):
    for k, cc in poly.to_dict().items():
        if tuple(int(e) for e in k) == ex: return F(int(cc.p), int(cc.q))
    return F(0)
share, ok = {}, True
for p in pairs:
    r, s = p
    mine = q(F(card(p), stab(p))) * (G2M(r, s, x, u, v) + G2M(s, r, x, v, u))
    mo = pz(x, edge[p]) * (1 - u - v)
    for t in triples:
        if (t, p) in flowT:
            f0, f1, f2 = flowT[t, p]
            k_ = 0 if PLANT == 'drop-kappa' else kap[t, p]
            mo += pz(x, f0) + pz(x, f1) * u + pz(x, f2) * v + q(k_) * u * v
    target = rows[p] + cert.L[p]
    res = target - mine - mo
    su, sv = coef(res, (0, 1, 0)), coef(res, (0, 0, 1))
    if r == s:
        share[r, p] = 2 * su
        res -= q(share[r, p] / 2) * (u + v)
    else:
        share[r, p], share[s, p] = su, sv
        res -= q(su) * u + q(sv) * v
    print('pair', p, 'residual terms', len(res.to_dict())); ok &= res == 0
if not ok: sys.exit('SELF-CHECK FAILED: Lean pair rows != rows + upper')
print('SELF-CHECK OK: Lean pair rows (G2M mean mode, %d moments, kappa) == rows + upper for %d pair types'
      % (len(MOMS), len(pairs)))
# ---------------- identity side conditions of markedData_ofM, lam = mean[2] (the deposit's E carries -mean[2]):
#   hS1: (shC q - mgC q) / n_q = G1M q 1 - G1M q 0 + lam,  hc: c + lam = c0 + sum_q n_q G1M q 0, c = E - sum L
lamM = F(cert.mean[2])
def F00(a, r): return F(root[a][r][0][0][0]) if root[a][r] else F(0)
margT = {k: F(z) for k, z in cert.marg.items()}
c0m = sum(P_['c0'] for _, P_ in MOMS)
G1M0 = [sum(F(Mx[r][r]) for Mx in Qn) + F00(0, r) + sum(P_['e'][r] for _, P_ in MOMS) for r in range(c)]
for r in range(c):
    dG = sum(F(Mx[c + r][c + r] - Mx[r][r]) for Mx in Qn) - F00(0, r) / ubar[r] + F00(1, r) \
        + sum(P_['b'][r] + P_['d'][r] for _, P_ in MOMS)
    shC = sum(share[r, p] for p in pairs if r in p)
    mgC = sum(margT[t, r] for t in triples if r in t)
    print('hS1 class', r, 'residual', (shC - mgC) / n[r] - dG - lamM); ok &= (shC - mgC) / n[r] == dG + lamM
cC = c0m + sum(n[r] * G1M0[r] for r in range(c))
print('hc: c - (E - sum L) =', cC - lamM - (E - sum(cert.L.values()))); ok &= cC - lamM == E - sum(cert.L.values())
if not ok: sys.exit('SELF-CHECK FAILED: identity side conditions (hS1 / hc)')
print('SELF-CHECK OK: hS1 for both classes and hc (c = E - sum L) with lam = mean[2]')
if PLANT: sys.exit('PLANT %s: self-check passed, it should not have' % PLANT)

# ---------------- emit
def zl(z): z = int(z); return '(%d)' % z if z < 0 else '%d' % z
def ql(r):
    r = F(r)
    return '(%s : ℚ)' % zl(r.numerator) if r.denominator == 1 else '((%s : ℤ) / (%s : ℤ) : ℚ)' % (zl(r.numerator), zl(r.denominator))
def fin(r): return '(%d : Fin %d)' % (r, c)
def pairL(p): return '(%s, %s)' % (fin(p[0]), fin(p[1]))
def momL(m):
    k = m[0]
    if k == 'square': return 'ClassPoly2.square %s %s %s' % (fin(m[1]), ql(m[2]), ql(m[3]))
    if k == 'clip': return 'ClassPoly2.clip %s %s %s' % (fin(m[1]), ql(m[2]), ql(m[3]))
    if k == 'classSq': return 'ClassPoly2.classSq %s %s %s' % (fin(m[1]), ql(m[2]), ql(m[3]))
    if k == 'price1': return 'price1 %s %s %s' % tuple(ql(z) for z in m[1:])
    if k == 'price2': return 'price2 %s %s %s' % tuple(ql(z) for z in m[1:])
    if k == 'comb':
        return 'Comb.mom combC'
    raise ValueError(k)
L = []
L.append('/-\nCopyright (c) 2026 ATLAS contributors. All rights reserved.\n'
         'Released under Apache 2.0 license as described in the file LICENSE.\n-/\n')
L.append('/-\nGenerated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),\n'
         'certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package\n'
         'doi:10.5281/zenodo.25255650 (Apache-2.0).\n-/\n')
L.append('module\n')
L.append('public import %s' % datamod)
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Prices\n')
L.append('/-!\n# The pair side of the c2624 slice `%s`\n\nGenerated by `BB7-T2f/g4/gen_slice_pairs.py`; '
         'sha256 of the file: `%s`.\n\n'
         'The shares `shareP` and `λ` (in `tabP`, the triple-side `tab` with its shares and `λ` filled; the triple\n'
         'rows read neither, so `tab` stays as the triple charts pinned it), the mark moments `moms` (squares,\n'
         'clips, prices%s), the mean-mode certificate data `fdm` and the pair bounds `upP`.\n'
         'The generator checks exactly that the pair row\n'
         '`(N/m)(G2M r s y a b + G2M s r y b a) + movP p` of `fdm` and `mdK tabP kap`\n'
         'equals the deposit checker\'s pair row plus its bound for every pair type, and that the identity\n'
         'conditions `hS1`, `hc` of `markedData_ofM` hold with `c = E − Σ L` (exact rationals).\n-/\n'
         % (rel, sha, ', combined moment' if any(cert.combined) else ''))
L.append('@[expose] public section\n\nset_option autoImplicit false\nset_option linter.style.longLine false\n')
L.append('namespace %s\n\nopen D4Packing.CasePairs.Ordinary D4Packing.CasePairs D4Packing.MarkedBridge\n'
         'open D4Packing.Marked D4Packing.CasePairsData D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.Prices\n' % ns)
L.append('/-- The shares `ν_{r,p}` of the pair rows. -/\ndef shareP : List ((Fin 2 × (Fin 2 × Fin 2)) × ℚ) :=\n  [%s]\n'
         % (',\n   '.join('((%s, %s), %s)' % (fin(r), pairL(p), ql(vv)) for (r, p), vv in sorted(share.items()))))
L.append('/-- The tables of the file with the pair side. -/\ndef tabP : FileTab 2 := { tab with share := shareP, lam := %s }\n' % ql(lamM))
L.append('/-- The mark moments of the file. -/\nnoncomputable def moms : List (ClassPoly2 (Fin 2)) :=\n  [%s]\n'
         % (',\n   '.join(momL(m) for m, _ in MOMS)))
L.append('/-- The certificate data of the file (mean mode). -/\nnoncomputable def fdm : FormDataM (Fin 2) :=\n'
         '  ⟨tab.fd, .mean, moms⟩\n')
L.append('/-- The pair bounds, in the order of `tab.ps`. -/\ndef upP : List ℤ :=\n  [%s]\n'
         % ', '.join(zl(cert.L[p]) for p in pairs))
L.append('/-- The triple-side moved terms are those of `tab`. -/\ntheorem mdK_tabP_movT (S : System (Fin 2) (Fin 26)) :\n'
         '    (mdK tabP kap).movT S = (mdK tab kap).movT S := rfl\n')
L.append('theorem tabP_fd : tabP.fd = tab.fd := rfl\n')
# hM of markedData_ofM / parts2_ofM: every moment nonnegative on sys.U (= Ufl), one line per moment
SYSA = '(h := H) (ℓ0 := l0) (ℓ := l) (b := B) (w := W) (γ := G)'
def momProof(m):
    k = m[0]
    if k == 'square': return 'exact ClassPoly2.square_nonneg sys _ (by norm_num) _ u'
    if k == 'classSq': return 'exact ClassPoly2.classSq_nonneg sys _ (by norm_num) _ u'
    if k == 'clip':
        return ('exact ClassPoly2.clip_nonneg sys (bentSys_marksOK H l0 l B W G) _ (by norm_num) '
                '(by fin_cases r <;> norm_num [sys, bentSys, H] <;> rfl) u hu').replace('fin_cases r <;> ', '')
    if k in ('price1', 'price2'):
        return 'exact %s_nonneg %s (by norm_num) (by norm_num [H]) (by norm_num [l]) u hu' % (k, SYSA)
    if k == 'comb':
        return ('exact combined_nonneg H l0 l B W G combC combC_signs.1 combC_signs.2.1 combC_signs.2.2 '
                '(by norm_num [H, combC]) (by norm_num [H, combC]) (by norm_num [l0, combC]) _ combL '
                '(by simp [combL]) combC_chain (by norm_num [l0, l]) (by rw [combL_last]; norm_num [H]) u hu')
    raise ValueError('no sign proof emitted for moment kind %s' % k)
COMB = [m for m, _ in MOMS if m[0] == 'comb']
if COMB:
    # lem:outermoments (b): breakpoints and pieces as BB7-T2f/glue/g3d/gen_comb.py, on the scaled E
    from math import floor
    _, E0, E1, E2, E3, E4, h0, h1, l0c = COMB[0]
    def Gc(k, sig, U):
        t = 1 - U
        psi = h1 * U - (U - h1) ** 2 - h1 ** 2 if sig else h1 * U - l0c ** 2 - (U - l0c) ** 2
        return E0 + E1 * U + E2 * U * (1 - U) + E3 * ((t - k * h0) * ((k + 1) * h0 - t)) + E4 * psi
    assert E3 >= 0 and E4 >= 0 and E2 + E3 + E4 >= 0, 'combined moment signs'
    lo, hi = lF + l0c, 2 * h1
    pts = sorted(q for q in {lo, h1 + l0c, hi} | {1 - j * h0 for j in range(0, floor(1 / h0) + 1)}
                 if lo <= q <= hi)
    steps = []
    for a, b2 in zip(pts, pts[1:]):
        mid = (a + b2) / 2
        k, sig = floor((1 - mid) / h0), mid - h1 > l0c
        for U in (a, b2):
            assert Gc(k, sig, U) >= 0, ('combined moment chain fails', U)
        steps.append((k, sig, b2))
    assert steps and steps[-1][2] == hi
    CB = []
    CB.append('/-- The combined moment of the file (`E₀..E₄` scaled by `10^6`, `ū₀`, `ū₁`, `ℓ₀`). -/')
    CB.append('def combC : Comb := ⟨%s⟩\n' % ', '.join(ql(z) for z in COMB[0][1:]))
    CB.append('/-- Its breakpoints, from `ℓ₀ + ℓ` to `2 ū₁`. -/')
    CB.append('def combL : List (ℤ × Bool × ℚ) := [%s]\n'
             % ', '.join('(%d, %s, %s)' % (k, 'true' if sg else 'false', ql(b2)) for k, sg, b2 in steps))
    CB.append('theorem combC_signs : 0 ≤ combC.E3 ∧ 0 ≤ combC.E4 ∧ 0 ≤ combC.E2 + combC.E3 + combC.E4 := by\n'
             '  norm_num [combC]\n')
    CB.append('theorem combC_chain : combC.Chain %s combL := by\n'
             '  norm_num [combC, combL, Comb.Chain, Comb.G, Comb.psi]\n' % ql(lo))
    CB.append('theorem combL_last : Comb.last %s combL = %s := by\n  norm_num [combL, Comb.last]\n'
             % (ql(lo), ql(hi)))
    k0 = next(n for n, x in enumerate(L) if x.startswith('/-- The mark moments of the file.'))
    L[k0:k0] = CB
if True:
    L.append('/-- **Every mark moment is nonnegative on `𝒰_{ℓ₀,ℓ}`** (the hypothesis `hM` of `parts2_ofM`). -/')
    L.append('theorem moms_nonneg : ∀ m ∈ fdm.moms, ∀ u ∈ sys.U, 0 ≤ m.eval sys u := by')
    L.append('  intro m hm u hu')
    L.append('  simp only [fdm, moms, List.mem_cons, List.not_mem_nil, or_false] at hm')
    L.append('  rcases hm with %s' % ' | '.join(['rfl'] * len(MOMS)))
    for m, _ in MOMS:
        L.append('  · ' + momProof(m))
    L.append('')

L.append('end %s\n' % ns)
open(out, 'w').write('\n'.join(L))
print('wrote', out, os.path.getsize(out), 'bytes;', len(MOMS), 'moments')
