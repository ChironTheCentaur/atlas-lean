"""Shared per-file data module for the Jaswal marked certificates (pairs and triples).
usage: gen_data.py CHECKER_MARKED FILE.json SIDECONDS.json n N OUT.lean MODNAME
Writes `tab : FileTab c` (FileData.lean) plus ubar (exact statement ubar), the file's integer
h', b, w (units 1e-6), lamS and the bounds `upP`/`upT`, all multiplied by lamS.
Transform: the file weights F0 by 1 - a/h'; Lean's om uses 1 - a/ubar. With
c_r = 1/ubar_r - 1/h'_r >= 0, F1' = pad(F1) + c_r pad(F0) on degrees max(D0, D1), and every
number is multiplied by lamS = lcm den(c_r). Self-check (exact): a mirror of the Lean definitions
(FormData.G2/G3 with ubar, FileTab indexing, MoveData.movP/movT) equals lamS*(rows + upper)
of the deposit checker's step (c) for every pair and triple type."""
import sys, os, json, hashlib
from fractions import Fraction
from math import lcm, factorial
from itertools import permutations, combinations
ck, path, scp, n_, N_, out, modname = sys.argv[1:8]
sys.path.insert(0, ck)
import marked as M
raw = json.load(open(path, 'rb'))
TRIPLES_ONLY = len(sys.argv) > 8 and sys.argv[8] == '--triples-only'
FORMDATAM = len(sys.argv) > 8 and sys.argv[8] == '--formdatam'
RAWFULL = raw
if FORMDATAM:
    raw = {k: v for k, v in raw.items() if k in M.FIELDS}
if TRIPLES_ONLY:
    # N22 m6-9 / N23 m5-8: the extra fields (squares, upper_cos, discount, mass, spread) change only the
    # pair rows (the triple rows are those of the base form: checked against the deposit's own checkers by
    # check_triple_rows.py). Read the base fields; the pair data below is then the random-mode part only.
    raw = {k: v for k, v in raw.items() if k in M.FIELDS}
sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
cert = M.Certificate(raw)
C0, rows = M.step_c_rows(cert)
c, n = cert.c, cert.n
ent = [e for e in json.load(open(scp)) if e['pair'] == [int(n_), int(N_)]]
assert len(ent) == 1 and ent[0]['sha256'] == sha, 'sideconds entry / file hash mismatch'
ubar = [Fraction(v) for v in ent[0]['hLean']]
hp = [Fraction(v, 10 ** 6) for v in raw['h']]
cr = [1 / ubar[r] - 1 / hp[r] for r in range(c)]
assert all(x >= 0 for x in cr), 'ubar > h\''
lam = 1
for x in cr: lam = lcm(lam, x.denominator)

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

# ---------------- FormDataM (--formdatam): mode, discounts, moments (all times lam), from the file's extras
MODE, DELTA, MOMS = 'random', None, []
def V(Mx, r, s): return Mx[c + r][c + s] - Mx[c + r][s] - Mx[r][c + s] + Mx[r][s]
def cp(c0=0, e=None, b=None, d=None, A=None):
    z = lambda: [F(0)] * c
    return dict(c0=F(c0), e=e or z(), b=b or z(), d=d or z(), A=A or [[F(0)] * c for _ in range(c)])
def ind(q, r, x): return [F(x) if s == r else F(0) for s in range(c)]
def mom_poly(mm):
    """the ClassPoly2 of a moment, exactly as MomTab.toPoly / ClassPoly2.* in Lean"""
    k = mm[0]
    if k == 'square':
        _, r, w, a = mm
        return cp(0, ind(0, r, w * a * a), ind(0, r, -2 * w * a), ind(0, r, w))
    if k == 'clip':
        _, r, w, hh = mm
        return cp(0, None, ind(0, r, w * hh), ind(0, r, -w))
    if k == 'mass':
        Mx = mm[1]
        return cp(0, None, None, [F(Mx[q][q]) for q in range(c)], [[F(Mx[q][s]) for s in range(c)] for q in range(c)])
    if k == 'spreadVar':
        _, r, w, nn = mm
        A = [[(-w if (q == r and s == r) else F(0)) for s in range(c)] for q in range(c)]
        return cp(0, None, None, [A[q][q] + (w * nn if q == r else 0) for q in range(c)], A)
    if k == 'spreadVert':
        _, r, w, hh, kk = mm
        A = [[(w if (q == r and s == r) else F(0)) for s in range(c)] for q in range(c)]
        return cp(w * (kk * kk * hh * hh + kk * hh * hh), None, ind(0, r, -2 * w * kk * hh),
                  [A[q][q] + (-w if q == r else 0) for q in range(c)], A)
    raise ValueError(k)
if FORMDATAM:
    ex = set(RAWFULL) - M.FIELDS
    assert ex <= {'squares', 'upper_cos', 'discount', 'mass', 'spread'}, 'extras %s: not FormDataM' % sorted(ex)
    assert c == 2
    if n_ == '22' and 'squares' in RAWFULL:   # products.Certificate: mean mode iff `squares`
        MODE = 'mean'
    if n_ == '23':                             # lower23: always the mean mode
        assert ex == {'squares', 'upper_cos', 'mass', 'spread'}
        MODE = 'mean'
    if 'discount' in RAWFULL:
        assert MODE == 'random'
        MODE = 'disc'
        DELTA = [[F(RAWFULL['discount'][r][k], 10 ** 6) for r in range(c)] for k in range(K)]   # DELTA[k-1][r]
    hfile = [F(v, 10 ** 6) for v in raw['h']]
    for r, f in enumerate(RAWFULL.get('squares', [[]] * c)):
        for a_, cc in f:                       # c (1000 u - a)^2 = c 10^6 (u - a/1000)^2
            MOMS.append(('square', r, lam * F(cc) * 10 ** 6, F(a_, 1000)))
    if 'mass' in RAWFULL:
        MOMS.append(('mass', [[lam * F(v) for v in row] for row in RAWFULL['mass']]))
    for r, kk, cc in RAWFULL.get('spread', []):
        w = lam * F(cc) * n[r] * 10 ** 12
        if kk == -1: MOMS.append(('spreadVar', r, lam * F(cc) * 10 ** 12, F(n[r])))
        elif kk == 0: MOMS.append(('clip', r, w, hfile[r]))
        else: MOMS.append(('spreadVert', r, w, hfile[r], kk))
    PLANT = os.environ.get('GEN_DATAM_PLANT', '')   # planted defects for selftest_formdatam.sh only
    if PLANT == 'mom':                         # double the weight of the last moment
        mm = MOMS[-1]; MOMS[-1] = mm[:2] + (2 * mm[2],) + mm[3:]
    if PLANT == 'nodelta' and DELTA: DELTA = [[F(0)] * c for _ in range(K)]
    if PLANT == 'nomean' and MODE == 'mean': MODE = 'random'
    POLYS = [mom_poly(mm) for mm in MOMS]
    # the one-point slope added to G1 (G1M - G1): - delta_{k,r} V_k(r, r) + sum_m (b_r + d_r); it goes to the
    # home pair row's share, n_r times (MoveData.share; hS1 of markedData_ofM)
    ext = [F(0)] * c
    for r in range(c):
        if MODE == 'disc':
            ext[r] -= sum(DELTA[k][r] * V(Qn[k], r, r) for k in range(K))
        ext[r] += sum(P_['b'][r] + P_['d'][r] for P_ in POLYS)
    for r in range(c):
        if PLANT != 'noshare': share[r, cert.home[r]] += n[r] * ext[r]
    # the deposit's own rows for the file's kind (R - L)
    sys.path[:0] = [ck + '/two_class', ck + '/fixed_steps']
    if n_ == '22':
        import products, ladders
        cd = products.Certificate(RAWFULL, n=None); ladders.step_a(cd); ladders.step_b(cd)
        _, DROWS = products.build_rows(cd)
    else:
        import lower23
        _, _, _, _, DROWS = lower23.prepare(RAWFULL, hashlib.md5(open(path, 'rb').read()).hexdigest())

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
def G2M(r, s, xx, a, b):
    t = G2(r, s, xx, a, b)
    if not FORMDATAM: return t
    if MODE == 'mean':
        Z = M.zonal(K, xx)
        for k in range(K):
            t += (V(Qn[k], r, s) * Z[k + 1] - V(Qn[k], r, r)) * a * b
    for P_ in POLYS:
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
ok = True
for p in pairs:
    r, s = p
    mine = q(F(card(p), stab(p))) * (G2M(r, s, x, u, v) + G2M(s, r, x, v, u))
    mo = q(share[r, p] / 2) * (u + v) if r == s else q(share[r, p]) * u + q(share[s, p]) * v
    mo += pz(x, edge[p]) * (1 - u - v)
    for t in triples:
        if (t, p) in flowT:
            f0, f1, f2 = flowT[t, p]
            mo += pz(x, f0) + pz(x, f1) * u + pz(x, f2) * v
    target = lam * ((DROWS[p] if FORMDATAM else rows[p]) + cert.upper[p])
    res = target - mine - mo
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
    if FORMDATAM:
        res2 = lam * (DROWS[t] + cert.upper[t]) - mine - mo
        print('triple', t, 'vs deposit checker residual terms', len(res2.to_dict())); ok &= res2 == 0
    print('triple', t, 'residual terms', len(res.to_dict())); ok &= res == 0
if not ok: sys.exit('SELF-CHECK FAILED: Lean mirror != lam*(rows + upper)')
print('SELF-CHECK OK: Lean mirror == lamS*(rows + upper) for %d pairs, %d triples' % (len(pairs), len(triples)))
if FORMDATAM:
    print('SELF-CHECK OK (FormDataM, mode %s, %d moments): pair rows (G2M) and triple rows equal lamS*(rows + upper)'
          ' of the deposit\'s own checker (%s)' % (MODE, len(MOMS), 'products.build_rows' if n_ == '22' else 'lower23.prepare'))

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
    if len(one) + ind <= 92: return one
    pad = ' ' * (ind + 4)
    return 'zc %s [\n%s%s]' % ('true' if z < 0 else 'false', pad, (',\n' + pad).join(cs))
def ql(r, ind=None):
    ind = IND[0] if ind is None else ind
    r = F(r)
    if r.denominator == 1: return '(%s : ℚ)' % zl(r.numerator)
    one = '((%s : ℤ) / (%s : ℤ) : ℚ)' % (zl(r.numerator, ind), zl(r.denominator, ind))
    if len(one) + ind <= 92 and '\n' not in one: return one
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
TRIPLE_NOTE = ''
if TRIPLES_ONLY:
    TRIPLE_NOTE = ('\n**Triples only.** The file has fields beyond the base form; they change only the pair rows.\n'
                   'These tables are those of its base fields: the triple data is the file\'s, the pair data is\n'
                   'the random-mode part only and is not the file\'s pair rows (those need `FormDataM`).\n')
if FORMDATAM:
    TRIPLE_NOTE = ('\n**FormDataM.** The pair rows are `G2M` of `tabM.fdm` (mode and moments of the file\'s extra\n'
                   'fields); the generator checks them, and the triple rows, against the deposit\'s own checker.\n')
L.append('/-\nCopyright (c) Meta Platforms, Inc. and affiliates.\nAll rights reserved.\n\n'
         'This source code is licensed under the license found in the\n'
         'LICENSE file in the root directory of this source tree.\n-/\n')
L.append('module\n')
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.%s\n'
         % ('Ladder.FileDataM' if FORMDATAM else 'Ordinary.FileData'))
L.append('/-!\n# The data of the deposit file `pairs/%s-%s` (generated by `gen_data.py`)\n\n'
         'sha256 of the file: `%s`.\n\n'
         'The tables of the file as `FileTab`, with the root forms moved from the file\'s `h\'` to the\n'
         'statement\'s `ū` and every number multiplied by `lamS` (see `FileData`); the generator checks\n'
         'exactly that the Lean rows equal `lamS · (rows + upper)` of the deposit checker for every\n'
         'type.\n%s-/\n' % (n_, N_, sha, TRIPLE_NOTE))
L.append('@[expose] public section\n\nset_option autoImplicit false\n')
NS = ('D4Packing.CasePairs.Ladder.%s' if FORMDATAM else 'D4Packing.CasePairs.Ordinary.%s') % modname
L.append('namespace %s\n' % NS)
if FORMDATAM: L.append('open D4Packing.CasePairs.Ordinary\n')
L.append('/-- The common factor of the numbers. -/\ndef lamS : ℕ :=\n  %s\n' % em(lam, 2, zl).replace('zc', 'Int.toNat <| zc'))
L.append('/-- The statement\'s `ū` (exact). -/\ndef ubar : Fin %d → ℚ := fun r => %s.getD r 0\n'
         % (c, em([ubar[r] for r in range(c)], 2, ql)))
L.append('/-- The file\'s `h\'` (units `10⁻⁶`). -/\ndef hF : List ℤ := %s\n' % em(raw['h'], 2, zl))
L.append('/-- The file\'s `b` (units `10⁻⁶`). -/\ndef bF : List (List ℤ) := %s\n' % em(raw['b'], 2, zl))
L.append('/-- The file\'s `w` (units `10⁻⁶`). -/\ndef wF : List (List ℤ) := %s\n' % em(raw['w'], 2, zl))
L.append('/-- The pair bounds, times `lamS`, in the order of `tab.ps`. -/\ndef upP : List ℤ :=\n  %s\n'
         % em([upP[p] for p in pairs], 2, zl))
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
L.append('  share := %s' % em(['((%s, %s), %s)' % (fin(r), pairL(p), ql(vv, 6)) for (r, p), vv in sorted(share.items())], 4, str))
L.append('  edge := %s' % em(['(%s, %s)' % (pairL(p), em([ql(a, 8) for a in edge[p]], 6, str)) for p in pairs], 4, str))
fl = []
for (t, p), (f0, f1, f2) in sorted(flowT.items()):
    fl.append('((%s, %s), (%s, %s, %s))' % (tripL(t), pairL(p), em([ql(a, 8) for a in f0], 6, str),
              em([ql(a, 8) for a in f1], 6, str), em([ql(a, 8) for a in f2], 6, str)))
L.append('  flow := %s' % em(fl, 4, str))
L.append('  marg := %s\n' % em(['((%s, %s), %s)' % (tripL(t), fin(r), ql(vv, 6)) for (t, r), vv in sorted(margT.items())], 4, str))
if FORMDATAM:
    def momL(mm):
        s = momL1(mm)
        if len(s) + 6 <= 100 or s.startswith('.mass'): return s
        head, *args = momA(mm)
        return head + ''.join('\n        ' + a for a in args)
    def momA(mm):
        k = mm[0]
        if k == 'spreadVert': return ['.' + k, fin(mm[1]), ql(mm[2], 8), ql(mm[3], 8), zl(mm[4])]
        return ['.' + k, fin(mm[1]), ql(mm[2], 8), ql(mm[3], 8)]
    def momL1(mm):
        k = mm[0]
        if k == 'square': return '.square %s %s %s' % (fin(mm[1]), ql(mm[2], 6), ql(mm[3], 6))
        if k == 'clip': return '.clip %s %s %s' % (fin(mm[1]), ql(mm[2], 6), ql(mm[3], 6))
        if k == 'spreadVar': return '.spreadVar %s %s %s' % (fin(mm[1]), ql(mm[2], 6), ql(mm[3], 6))
        if k == 'spreadVert': return '.spreadVert %s %s %s %s' % (fin(mm[1]), ql(mm[2], 6), ql(mm[3], 6), zl(mm[4]))
        if k == 'mass': return '.mass %s' % em([[ql(v, 8) for v in row] for row in mm[1]], 6, str)
    if MODE == 'disc':
        modeL = '.disc %s' % em([[ql(DELTA[k][r], 6) for r in range(c)] for k in range(K)], 4, str)
    else:
        modeL = '.' + MODE
    L.append('/-- The file as `FileTabM`: the tables above (the home shares carry the extra one-point\n'
             'slope of the mode and the moments), the mode `%s` and the %d mark moments of the file\'s\n'
             'extra fields (%s), every number times `lamS`. -/' % (MODE, len(MOMS), ', '.join(sorted(set(RAWFULL) - M.FIELDS))))
    L.append('def tabM : FileTabM %d where' % c)
    L.append('  tab := tab')
    L.append('  mode := %s' % modeL)
    L.append('  moms := %s\n' % em([momL(mm) for mm in MOMS], 4, str))
    L.append('/-- The sign checks of the moments, at the statement\'s caps `ū`. -/\n'
             'theorem momsOK : tabM.momsOK ubar = true := by decide +kernel\n')
L.append('end %s\n' % NS)
txt = '\n'.join(L)
long = [l for l in txt.split('\n') if len(l) > 100]
open(out, 'w').write(txt)
print('wrote', out, len(txt), 'bytes; lamS bits', lam.bit_length(), '; lines > 100:', len(long))
