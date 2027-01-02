"""BB7-T2d: the shared per-file data module (FileTab, T2e's FileData.lean) for a pole file
certificates/pairs/25-24/{pole_*,ball_2.06}.json (Cert241F / Cert25iF, PoleCertF 24 h a b R).
usage: gen_data_pole.py CHECKER_MARKED FILE.json KIND OUT.lean MODNAME   (KIND: pole-25-24 | pole-25-24-counts)
The file is read by the deposit's pole.py (its own Certificate). Map to FileTab (2 classes, n = [24, 1]):
  Q_k: the file's 3 x 3 pair matrices on labels (inner, pole, inner'), = FileTab.lab 0, 1, 2 (label 3 = pole'
  does not exist; FileTab reads 0 there); deg, root as in the file (blocks = FileTab.off);
  ubar = (h, 0) with h the file's (= the statement's, T2dScalars); Lean's om at the pole is 1 - a/0 = 1;
  shares: nu_{0,p} = -mean_p * N (N = 24 inner points), nu_{1,(0,1)} = sigma (free, on the pole's mark only);
  margins mu_{t,0} = mean_t * N; edges, flows as the file (pair (0,0): f1 split in halves).
Self-check (exact): the Lean mirror (FormData.G2/G3 with ubar, MoveData.movP/movT) equals the file's rows
+ upper (pole.py step_c) on the marks the system allows (the pole's mark 0); and the scalar conditions
of markedData_of: lam from hS1 (q = 0), c from hc, c + sum upper = pole.py energy (C + sum L, without the
count part), sigma from hS1 (q = 1)."""
import sys, json, hashlib, os
from fractions import Fraction
from math import lcm, factorial, comb
from itertools import permutations
ck, path, kind, out, modname = sys.argv[1:6]
sys.path.insert(0, ck); sys.path.insert(0, os.path.join(ck, 'two_class'))
import marked as M
import pole as PL
F = Fraction
data = json.load(open(path, 'rb'))
raw = data
sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
cert = PL.Certificate(data, kind)
prow, E = PL.step_c(cert, check_identity=False)
c, n = 2, cert.n
hF0 = cert.h
ubar = [hF0, F(0)]
lam = 1
pairs, triples = PL.PAIRS, PL.TRIPLES
K = len(cert.P)
Qn = [[[int(v) for v in row] for row in Mx] for Mx in cert.P]
deg2 = cert.deg
newroot = [[[[[int(v) for v in row] for row in Mx] for Mx in cert.F[a][r]] for r in range(2)] for a in range(2)]
def blen(D, k): return max(0, D - k + 1)
def layout(D, r, k):
    at = 1 if k == 0 else 0; offs = {}
    for s in range(c):
        offs[s] = at; at += blen(D[r][s], k)
    return offs, at
Np = {p: PL.number(p, n) for p in pairs}
Nt = {t: PL.number(t, n) for t in triples}
share = {(0, p): -F(cert.mean[p]) * cert.N for p in pairs}
margT = {(t, 0): F(cert.mean[t]) * cert.N for t in triples}
edge = {p: [int(v) for v in cert.edge[p]] for p in pairs}
flowT = {}
for t in triples:
    for p in set(PL.Certificate.side_pairs(t)):
        f0, f1 = cert.flow[t, p, 0], cert.flow[t, p, 1]
        if p[0] == p[1]:
            flowT[t, p] = (f0, [x / 2 for x in f1], [x / 2 for x in f1])
        else:
            flowT[t, p] = (f0, f1, [])
upP = {p: int(cert.L[p]) for p in pairs}
upT = {t: int(cert.L[t]) for t in triples}

# ---------------- self-check: Lean mirror == rows + upper (pole.py)
q = M.q
P3 = M.fmpq_mpoly_ctx.get(('x', 'u', 'v'), M.Ordering.lex)
x, u, v = P3.gens()
T3 = M.fmpq_mpoly_ctx.get(('x', 'y', 'z', 'u0', 'u1', 'u2'), M.Ordering.lex)
X = T3.gens()[:3]; Um = T3.gens()[3:]
DEG = deg2
def matF(a, r, k): return newroot[a][r][k] if k < len(newroot[a][r]) else []
def entry(a, r, k, i, j):
    m = matF(a, r, k)
    return m[i][j] if i < len(m) and j < len(m[i]) else 0
def offL(a, r, k, s): return layout(DEG[a], r, k)[0][s]
def lab(r, b): return (c if b else 0) + r
def Qe(k, l1, l2):
    Mx = Qn[k]
    return Mx[l1][l2] if l1 < len(Mx) and l2 < len(Mx[l1]) else 0
def om(a, r, w):
    if a == 1: return w
    return 1 - w * q(1 / ubar[r]) if ubar[r] != 0 else 1 + 0 * w
def G2(r, s, xx, a, b):
    Z = M.zonal(K, xx); t = 0 * xx
    for k in range(K):
        t += Z[k + 1] * (a * Qe(k, lab(r, 1), lab(s, 0)) + b * Qe(k, lab(r, 0), lab(s, 1)) + (1 - a - b) * Qe(k, lab(r, 0), lab(s, 0)))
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
def up(var, l): return sum((q(F(a)) * var ** i for i, a in enumerate(l)), 0 * var)
def t3(d):
    return sum((q(F(cf)) * X[0] ** e[0] * X[1] ** e[1] * X[2] ** e[2] for e, cf in d.items()), 0 * X[0])
ok = True
SIG = 0  # the pole's share enters only with the pole's mark v, which is 0: check at v = 0
for p in pairs:
    r, s = p
    mine = q(F(card(p), stab(p))) * (G2(r, s, x, u, v) + G2(s, r, x, v, u))
    mo = q(share[0, p] / 2) * (u + v) if r == s else q(share.get((r, p), 0)) * u + q(share.get((s, p), 0)) * v
    mo += pz(x, edge[p]) * (1 - u - v)
    for t in triples:
        if (t, p) in flowT:
            f0, f1, f2 = flowT[t, p]
            mo += pz(x, f0) + pz(x, f1) * u + pz(x, f2) * v
    g = prow[p]
    fileR = (1 - u - v) * up(x, g[0, 0]) + u * up(x, g[1, 0]) + (v * up(x, g[0, 1]) if (0, 1) in g else 0 * x)
    fileR += q(F(cert.L[p]))
    res = fileR - mine - mo
    if s == 1:
        res = res.compose(x, u, 0 * x)
    print('pair', p, 'residual terms', len(res.to_dict()), str(res)[:300]); ok &= res == 0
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
        mo -= q(margT.get((t, r), 0) / t.count(r)) * sum(Um[a] for a in range(3) if t[a] == r)
    sides = [(t[i], t[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
    for e, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
        p, l = sides[e], 3 - i - j
        f0, f1, f2 = flowT[t, p]
        mv = pz(X[e], f0) + pz(X[e], f1) * Um[i] + pz(X[e], f2) * Um[j]
        mo -= q(F(1, sides.count(p))) * (mv + (n[t[l]] - p.count(t[l])) * pz(X[e], edge[p]) * Um[l])
    g = prow[t]
    fileR = (1 - Um[0] - Um[1] - Um[2]) * t3(g[()])
    for a in range(3):
        e = tuple(int(b == a) for b in range(3))
        if e in g:
            fileR += Um[a] * t3(g[e])
    fileR += q(F(cert.L[t]))
    res = fileR - mine - mo
    sub = [X[0], X[1], X[2]] + [Um[a] if t[a] == 0 else 0 * X[0] for a in range(3)]
    res = res.compose(*sub)
    print('triple', t, 'residual terms', len(res.to_dict()), str(res)[:300]); ok &= res == 0
# scalars of markedData_of: hS1 at q = 0 gives lam, hc gives c, then c + sum upper = energy
def G1(r, a):
    tot = sum(a * Qe(k, lab(r, 1), lab(r, 1)) + (1 - a) * Qe(k, lab(r, 0), lab(r, 0)) for k in range(K))
    for al in range(2):
        if len(newroot[al][r]):
            w = (1 - F(a) / ubar[r] if ubar[r] else F(1)) if al == 0 else F(a)
            tot += w * entry(al, r, 0, 0, 0)
    return F(tot)
shC0 = share[0, (0, 0)] + share[0, (0, 1)]
mgC0 = sum(margT[t, 0] for t in triples)
lamT = (shC0 - mgC0) / n[0] - (G1(0, 1) - G1(0, 0))
cC = n[0] * G1(0, 0) + n[1] * G1(1, 0) - lamT
sig = G1(1, 1) - G1(1, 0) + lamT      # hS1 at q = 1: shC 1 = share[1,(0,1)], mgC 1 = 0
share[1, (0, 1)] = sig
Eno = E - sum(m * cc for (_, m, _, _, cc, _, _) in cert.counts)
print('c + sum upper =', cC + sum(upP.values()) + sum(upT.values()), ' pole.py energy (no counts) =', Eno)
ok &= cC + sum(upP.values()) + sum(upT.values()) == Eno
counts = cert.counts
print('counts', counts)
if not ok: sys.exit('SELF-CHECK FAILED')
print('SELF-CHECK OK: Lean mirror == rows + upper for %d pairs, %d triples; scalars consistent; lam=%s' % (len(pairs), len(triples), lamT))
cConst = cC
# ---------------- emit
def chunks(nn):
    h = '%x' % nn; h = '0' * ((-len(h)) % 64) + h
    return [int(h[i:i + 64], 16) for i in range(0, len(h), 64)]
IND = [0]
def zl(z, ind=None):
    ind = IND[0] if ind is None else ind
    z = int(z)
    if abs(z) < 10 ** 60: return '(%d)' % z if z < 0 else '%d' % z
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
L.append('/-\nCopyright (c) Meta Platforms, Inc. and affiliates.\nAll rights reserved.\n\n'
         'This source code is licensed under the license found in the\n'
         'LICENSE file in the root directory of this source tree.\n-/\n')
L.append('module\n')
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData\n')
L.append('/-!\n# The data of the deposit file `pairs/25-24/%s`\n\nGenerated by `gen_data_pole.py`.\n\n'
         'sha256 of the file: `%s`.\n\n'
         'The tables of the file as `FileTab`, with the root forms moved from the file\'s `h\'` to the\n'
         'statement\'s `ū` and every number multiplied by `lamS` (see `FileData`); the generator checks\n'
         'exactly that the Lean rows equal `lamS · (rows + upper)` of the deposit checker for every\n'
         'type.\n-/\n' % (os.path.basename(path), sha))
L.append('@[expose] public section\n\nset_option autoImplicit false\n')
L.append('namespace D4Packing.CasePairs.Ordinary.%s\n' % modname)
L.append('/-- The common factor of the numbers. -/\ndef lamS : ℕ :=\n  %s\n' % em(lam, 2, zl).replace('zc', 'Int.toNat <| zc'))
L.append('/-- The statement\'s `ū` (exact). -/\ndef ubar : Fin %d → ℚ := fun r => %s.getD r 0\n'
         % (c, em([ubar[r] for r in range(c)], 2, ql)))
L.append('/-- The file\'s `h\'` (units `10⁻⁶`). -/\ndef hF : List ℤ := %s\n' % em(raw['h'], 2, zl))
L.append('/-- The file\'s `b` (units `10⁻⁶`). -/\ndef bF : List (List ℤ) := %s\n' % em(raw['b'], 2, zl))
L.append('/-- The file\'s `w` (units `10⁻⁶`). -/\ndef wF : List (List ℤ) := %s\n' % em(raw['w'], 2, zl))
L.append('/-- The pair bounds, times `lamS`, in the order of `tab.ps`. -/\ndef upP : List ℤ :=\n  %s\n'
         % em([upP[p] for p in pairs], 2, zl))
L.append('/-- The constant `C` of the identity (`c` of `markedData_of`, without counts). -/\ndef cC : ℚ :=\n  %s\n' % ql(cConst, 2))
L.append('/-- The count terms of the file as `(m, q, v, c)` (pole.py `read_counts`; `q`, `v` exact). -/\ndef counts : List (ℕ × ℚ × ℚ × ℤ) := %s\n' % em(['(%d, %s, %s,\n      %s)' % (m_, ql(q_, 6), ql(v_, 6), zl(c_, 6)) for (_, m_, q_, v_, c_, _, _) in counts], 2, str))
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
L.append('end D4Packing.CasePairs.Ordinary.%s\n' % modname)
txt = '\n'.join(L)
long = [l for l in txt.split('\n') if len(l) > 100]
open(out, 'w').write(txt)
print('wrote', out, len(txt), 'bytes; lamS bits', lam.bit_length(), '; lines > 100:', len(long))
