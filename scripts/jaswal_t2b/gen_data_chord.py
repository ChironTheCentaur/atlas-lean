"""Per-file FileTab data module for the Jaswal chord certificates (Cert2824F / Cert2724F, and any
marked file whose statement mark bound ubar equals the file's h'). Adapted from BB7-T2d gen_data_m2.py
(itself T2e gen_data.py). ubar = h' exactly, so no reweighting (c_r = 0, lamS = 1).
usage: gen_data_chord.py CHECKER_MARKED FILE.json RELPATH OUT.lean NAMESPACE
Self-checks (exact): Lean mirror == rows + upper of the deposit checker's step (c) for every pair and
triple type; scalars hc, hS1, c + sum upper = C + sum L."""
import sys, json, hashlib, os
from fractions import Fraction
from math import lcm, factorial
from itertools import permutations, combinations
ck, path, relpath, out, modname = sys.argv[1:6]
sys.path.insert(0, ck)
import marked as M
raw = json.load(open(path, 'rb'))
sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
cert = M.Certificate(raw)
C0, rows = M.step_c_rows(cert)
c, n = cert.c, cert.n
ubar = [Fraction(v, 10 ** 6) for v in raw['h']]
hp = [Fraction(v, 10 ** 6) for v in raw['h']]
cr = [1 / ubar[r] - 1 / hp[r] for r in range(c)]
assert all(x == 0 for x in cr), 'ubar must equal h'
lam = 1

def blen(D, k): return max(0, D - k + 1)
deg = raw['deg']
deg2 = [deg[0], [[max(deg[0][r][s], deg[1][r][s]) for s in range(c)] for r in range(c)]]
root = raw['root']
def layout(D, r, k):
    """index of anchor (k = 0) and start of each block, as FileTab.off"""
    at = 1 if k == 0 else 0; offs = {}
    for s in range(c):
        offs[s] = at; at += blen(D[r][s], k)
    return offs, at
def embed(Mx, Dold, Dnew, r, k, scale):
    o_old, _ = layout(Dold, r, k); o_new, size = layout(Dnew, r, k)
    mp = {}
    if k == 0: mp[0] = 0
    for s in range(c):
        for t in range(blen(Dold[r][s], k)): mp[o_old[s] + t] = o_new[s] + t
    R = [[Fraction(0)] * size for _ in range(size)]
    for i, row in enumerate(Mx):
        for j, v in enumerate(row):
            if v: R[mp[i]][mp[j]] += scale * int(v)
    return R
newroot = [[], []]
for r in range(c):
    newroot[0].append([[[lam * int(v) for v in row] for row in Mx] for Mx in root[0][r]])
    nr1 = max(len(root[0][r]), len(root[1][r]))
    mats = []
    for k in range(nr1):
        _, size = layout(deg2[1], r, k)
        R = [[Fraction(0)] * size for _ in range(size)]
        if k < len(root[1][r]):
            E1 = embed(root[1][r][k], deg[1], deg2[1], r, k, lam)
            R = [[a + b for a, b in zip(x, y)] for x, y in zip(R, E1)]
        if k < len(root[0][r]) and cr[r]:
            E0 = embed(root[0][r][k], deg[0], deg2[1], r, k, lam * cr[r])
            R = [[a + b for a, b in zip(x, y)] for x, y in zip(R, E0)]
        assert all(v.denominator == 1 for row in R for v in row)
        mats.append([[int(v) for v in row] for row in R])
    newroot[1].append(mats)
Qn = [[[lam * int(v) for v in row] for row in Mx] for Mx in cert.pair]
K = len(Qn)
pairs, triples = cert.pairs, cert.triples
F = Fraction
# moved data (file units), times lam
def F00(a, r): return cert.root[a][r][0][0][0] if cert.root[a][r] else 0
d10 = [sum(Mx[r + c][r + c] - Mx[r][r] for Mx in cert.pair) - F(F00(0, r)) / cert.h[r] + F00(1, r) for r in range(c)]
total = [n[r] * (cert.lam + d10[r]) + sum(z for (t, s), z in cert.marg.items() if s == r) for r in range(c)]
share = {k: F(v) for k, v in cert.nu.items()}
for r in range(c):
    share[r, cert.home[r]] = total[r] - sum(F(z) for (s, p), z in cert.nu.items() if s == r)
share = {k: lam * v for k, v in share.items()}
edge = {p: [lam * int(v) for v in cert.edge[p]] for p in pairs}
flow = {}
for (t, p, j), f in cert.flow.items():
    flow.setdefault((t, p), {})[j] = [lam * int(v) for v in f]
flowT = {}
for (t, p), d in flow.items():
    if p[0] == p[1]:
        half = [F(v, 2) for v in d[1]]
        flowT[t, p] = (d[0], half, half)
    else:
        flowT[t, p] = (d[0], d[1], d[2])
margT = {k: lam * F(v) for k, v in cert.marg.items()}
lamT = lam * F(cert.lam)
upP = {p: lam * int(cert.upper[p]) for p in pairs}
upT = {t: lam * int(cert.upper[t]) for t in triples}

# ---------------- self-check: Lean mirror == lam * (rows + upper)
P = M.fmpq_mpoly_ctx.get(('x', 'u', 'v'), M.Ordering.lex)
x, u, v = P.gens()
T3 = M.fmpq_mpoly_ctx.get(('x', 'y', 'z', 'u0', 'u1', 'u2'), M.Ordering.lex)
X = T3.gens()[:3]; Um = T3.gens()[3:]
q = M.q
DEG = deg2
def matF(a, r, k): return newroot[a][r][k] if k < len(newroot[a][r]) else []
def entry(a, r, k, i, j):
    m = matF(a, r, k)
    return m[i][j] if i < len(m) and j < len(m[i]) else 0
def offL(a, r, k, s): return layout(DEG[a], r, k)[0][s]
def om(a, r, w): return 1 - w * q(1 / ubar[r]) if a == 0 else w
def G2(r, s, xx, a, b):
    Z = M.zonal(K, xx); t = 0 * xx
    for k in range(K):
        Mx = Qn[k]
        t += Z[k + 1] * (a * Mx[c + r][s] + b * Mx[r][c + s] + (1 - a - b) * Mx[r][s])
    for al in range(2):
        for k in range(len(newroot[al][r])):
            L = blen(DEG[al][r][s], k); o = offL(al, r, k, s)
            part = 0 * xx
            if k == 0:
                part += 2 * sum((entry(al, r, 0, 0, o + tt) * xx ** tt for tt in range(blen(DEG[al][r][s], 0))), 0 * xx)
            blk = sum((xx ** (t1 + t2) * entry(al, r, k, o + t1, o + t2) for t1 in range(L) for t2 in range(L)), 0 * xx)
            part += blk * (1 - xx * xx) ** k
            t += om(al, r, a) * part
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
ok = True
for p in pairs:
    r, s = p
    mine = q(F(card(p), stab(p))) * (G2(r, s, x, u, v) + G2(s, r, x, v, u))
    mo = q(share[r, p] / 2) * (u + v) if r == s else q(share[r, p]) * u + q(share[s, p]) * v
    mo += pz(x, edge[p]) * (1 - u - v)
    for t in triples:
        if (t, p) in flowT:
            f0, f1, f2 = flowT[t, p]
            mo += pz(x, f0) + pz(x, f1) * u + pz(x, f2) * v
    res = lam * (rows[p] + cert.upper[p]) - mine - mo
    print('pair', p, 'residual terms', len(res.to_dict())); ok &= res == 0
side = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
def sd(i, j): return side[(min(i, j), max(i, j))]
kmax = max([len(newroot[a][r]) - 1 for a in range(2) for r in range(c)] + [1])
for t in triples:
    tot = 0 * X[0]
    for sg in permutations(range(3)):
        i, j, l = sg
        cl = [t[i], t[j], t[l]]
        xx, yy, zz = X[sd(i, j)], X[sd(i, l)], X[sd(j, l)]
        H = M.projected(kmax, xx, yy, zz)
        for al in range(2):
            w = om(al, cl[0], Um[i])
            for k in range(len(newroot[al][cl[0]])):
                L1 = blen(DEG[al][cl[0]][cl[1]], k); L2 = blen(DEG[al][cl[0]][cl[2]], k)
                o1 = offL(al, cl[0], k, cl[1]); o2 = offL(al, cl[0], k, cl[2])
                if L1 and L2:
                    tot += w * sum((xx ** a1 * yy ** a2 * entry(al, cl[0], k, o1 + a1, o2 + a2)
                                    for a1 in range(L1) for a2 in range(L2)), 0 * X[0]) * H[k]
    mine = q(F(card(t), stab(t))) * tot
    mo = 0 * X[0]
    for r in sorted(set(t)):
        mo -= q(margT[t, r] / t.count(r)) * sum(Um[a] for a in range(3) if t[a] == r)
    sides = [(t[i], t[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
    for e, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
        p, l = sides[e], 3 - i - j
        f0, f1, f2 = flowT[t, p]
        mv = pz(X[e], f0) + pz(X[e], f1) * Um[i] + pz(X[e], f2) * Um[j]
        mo -= q(F(1, sides.count(p))) * (mv + (n[t[l]] - p.count(t[l])) * pz(X[e], edge[p]) * Um[l])
    res = lam * (rows[t] + cert.upper[t]) - mine - mo
    print('triple', t, 'residual terms', len(res.to_dict())); ok &= res == 0
if not ok: sys.exit('SELF-CHECK FAILED: Lean mirror != lam*(rows + upper)')
print('SELF-CHECK OK: Lean mirror == lamS*(rows + upper) for %d pairs, %d triples' % (len(pairs), len(triples)))
# scalars of markedData_of with Lean's definitions: hc (c + lam = sum_q n_q G1(q,0)), hS1 per class,
# c + sum upper = lamS * (C + sum L) of marked.py (step e)
def Qe(k, l1, l2):
    Mx = Qn[k]
    return Mx[l1][l2] if l1 < len(Mx) and l2 < len(Mx[l1]) else 0
def G1(r, a):
    a = F(a)
    tot = F(sum(a * Qe(k, c + r, c + r) + (1 - a) * Qe(k, r, r) for k in range(K)))
    for al in range(2):
        if len(newroot[al][r]):
            w = (1 - a / ubar[r]) if al == 0 else a
            tot += w * entry(al, r, 0, 0, 0)
    return tot
cConst = lam * F(C0)
ok2 = cConst + lamT == sum(n[q] * G1(q, 0) for q in range(c))
for qq in range(c):
    shC = sum(share.get((qq, p), 0) for p in pairs if qq in p)
    mgC = sum(margT.get((t, qq), 0) for t in triples if qq in t)
    ok2 &= (shC - mgC) / n[qq] == G1(qq, 1) - G1(qq, 0) + lamT
ok2 &= cConst + sum(upP.values()) + sum(upT.values()) == lam * (F(C0) + sum(F(v) for v in cert.upper.values()))
if not ok2: sys.exit('SCALAR CHECK FAILED')
print('SCALARS OK: hc, hS1 (all classes), c + sum upper = lamS (C + sum L) =', cConst + sum(upP.values()) + sum(upT.values()))


# ---------------- emit
def chunks(nn):
    h = '%x' % nn; h = '0' * ((-len(h)) % 64) + h
    return [int(h[i:i + 64], 16) for i in range(0, len(h), 64)]
IND = [0]
def zl(z, ind=None):
    ind = IND[0] if ind is None else ind
    z = int(z)
    if True: return '(%d)' % z if z < 0 else '%d' % z
    cs = list(map(str, chunks(abs(z))))
    one = 'zc %s [%s]' % ('true' if z < 0 else 'false', ', '.join(cs))
    if len(one) + ind <= 80: return one
    pad = ' ' * (ind + 4)
    return 'zc %s [\n%s%s]' % ('true' if z < 0 else 'false', pad, (',\n' + pad).join(cs))
def ql(r, ind=None):
    ind = IND[0] if ind is None else ind
    r = F(r)
    if r.denominator == 1: return '(%s : ℚ)' % zl(r.numerator)
    one = '((%s : ℤ) / (%s : ℤ) : ℚ)' % (zl(r.numerator, ind), zl(r.denominator, ind))
    if len(one) + ind <= 80 and '\n' not in one: return one
    pad = ' ' * (ind + 2)
    return '((%s : ℤ) /\n%s(%s : ℤ) : ℚ)' % (zl(r.numerator, ind), pad, zl(r.denominator, ind + 2))
def em(obj, ind, leaf):
    """pretty-print nested lists, one item per line when the flat form is longer than the line"""
    if not isinstance(obj, (list, tuple)):
        IND[0] = ind
        return leaf(obj)
    flat = '[' + ', '.join(em(o, ind, leaf) for o in obj) + ']'
    if len(flat) + ind <= 96 and '\n' not in flat:
        return flat
    pad = ' ' * (ind + 2)
    return '[\n' + ',\n'.join(pad + em(o, ind + 2, leaf) for o in obj) + ']'
def fin(r): return '(%d : Fin %d)' % (r, c)
def pairL(p): return '(%s, %s)' % (fin(p[0]), fin(p[1]))
def tripL(t): return '(%s, %s, %s)' % (fin(t[0]), fin(t[1]), fin(t[2]))
L = []
L.append('/-\nCopyright (c) 2026 ATLAS contributors. All rights reserved.\n'
         'Released under Apache 2.0 license as described in the file LICENSE.\n-/\n')
L.append('/-\nGenerated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),\n'
         'certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package\n'
         'doi:10.5281/zenodo.25255650 (Apache-2.0).\n-/\n')
L.append('module\n')
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData\n')
L.append('/-!\n# The data of the deposit file `%s`\n\nGenerated by `gen_data_chord.py`.\n\n'
         'sha256 of the file: `%s`.\n\n'
         'The tables of the file as `FileTab`, with `ū` equal to the file\'s `h\'` (so `lamS = 1`);\n'
         'the generator checks exactly that the Lean rows equal `rows + upper` of the deposit\n'
         'checker for every type, and the scalars `hc`, `hS1`, `c + Σ upper`.\n-/\n' % (relpath, sha))
L.append('@[expose] public section\n\nset_option autoImplicit false\n')
L.append('namespace %s\n\nopen D4Packing.CasePairs.Ordinary\n' % modname)
L.append('/-- The common factor of the numbers. -/\ndef lamS : ℕ :=\n  %s\n' % em(lam, 2, zl).replace('zc', 'Int.toNat <| zc'))
L.append('/-- The statement\'s `ū` (exact, equals the file\'s `h`). -/\ndef ubar : Fin %d → ℚ := fun r =>\n  [%s].getD r 0\n'
         % (c, ',\n   '.join(ql(ubar[r], 3) for r in range(c))))
L.append('/-- The file\'s `h\'` (units `10⁻⁶`). -/\ndef hF : List ℤ := %s\n' % em(raw['h'], 2, zl))
L.append('/-- The file\'s `b` (units `10⁻⁶`). -/\ndef bF : List (List ℤ) := %s\n' % em(raw['b'], 2, zl))
L.append('/-- The file\'s `w` (units `10⁻⁶`). -/\ndef wF : List (List ℤ) := %s\n' % em(raw['w'], 2, zl))
L.append('/-- The pair bounds, times `lamS`, in the order of `tab.ps`. -/\ndef upP : List ℤ :=\n  %s\n'
         % em([upP[p] for p in pairs], 2, zl))
L.append('/-- The constant `C` of the identity (`c` of `markedData_of`). -/\ndef cC : ℚ :=\n  %s\n' % ql(cConst, 2))
L.append('/-- The triple bounds, times `lamS`, in the order of `tab.ts`. -/\ndef upT : List ℤ :=\n  %s\n'
         % em([upT[t] for t in triples], 2, zl))
for k in range(K):
    L.append('/-- `Q_%d`. -/\ndef q%d : List (List ℤ) :=\n  %s\n' % (k + 1, k + 1, em(Qn[k], 2, zl)))
for a in range(2):
    for r in range(c):
        for k, Mx in enumerate(newroot[a][r]):
            L.append('/-- `F_{%d,%d,%d}`. -/\ndef f%d_%d_%d : List (List ℤ) :=\n  %s\n'
                     % (a, r, k, a, r, k, em(Mx, 2, zl)))
rootL = '[' + ', '.join('[' + ', '.join('[' + ', '.join('f%d_%d_%d' % (a, r, k) for k in range(len(newroot[a][r]))) + ']'
                                       for r in range(c)) + ']' for a in range(2)) + ']'
L.append('/-- The tables of the file. -/\ndef tab : FileTab %d where' % c)
L.append('  n := %s' % em(n, 4, zl))
L.append('  K := %d' % K)
L.append('  Q := %s' % em(['q%d' % (k + 1) for k in range(K)], 4, str))
L.append('  deg := %s' % em(deg2, 4, zl))
L.append('  root := %s' % em([[['f%d_%d_%d' % (a, r, k) for k in range(len(newroot[a][r]))] for r in range(c)] for a in range(2)], 4, str))
L.append('  ps := %s' % em([pairL(p) for p in pairs], 4, str))
L.append('  ts := %s' % em([tripL(t) for t in triples], 4, str))
L.append('  lam := %s' % ql(lamT, 4))
L.append('  share := %s' % em(['((%s, %s),\n        %s)' % (fin(r), pairL(p), ql(vv, 8)) for (r, p), vv in sorted(share.items())], 4, str))
L.append('  edge := %s' % em(['(%s, %s)' % (pairL(p), em([ql(a, 8) for a in edge[p]], 6, str)) for p in pairs], 4, str))
fl = []
for (t, p), (f0, f1, f2) in sorted(flowT.items()):
    fl.append('((%s, %s), (%s, %s, %s))' % (tripL(t), pairL(p), em([ql(a, 8) for a in f0], 6, str),
              em([ql(a, 8) for a in f1], 6, str), em([ql(a, 8) for a in f2], 6, str)))
L.append('  flow := %s' % em(fl, 4, str))
L.append('  marg := %s\n' % em(['((%s, %s),\n        %s)' % (tripL(t), fin(r), ql(vv, 8)) for (t, r), vv in sorted(margT.items())], 4, str))
L.append('end %s\n' % modname)
txt = '\n'.join(L)
long = [l for l in txt.split('\n') if len(l) > 100]
open(out, 'w').write(txt)
print('wrote', out, len(txt), 'bytes; lamS bits', lam.bit_length(), '; lines > 100:', len(long))
