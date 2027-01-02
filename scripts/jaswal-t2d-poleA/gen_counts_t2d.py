#!/usr/bin/env python3
"""Cells of the pole pair row (0, 1) of a tabA slice with several counts (R > 2.420), for
T2d/CountCut.lean (`bound_of_strips`).
usage: gen_counts_t2d.py ATLAS LOHI DEPOSIT.json ROW01.json [--max-cells-per-chunk K] [--only-strips a:b]
                         [--plant-cell I]
  LOHI      : e.g. 2_420_2_430 (data module T2dA<LOHI>, pair module PA<LOHI> from gen_pairs_t2d.py in
              counts mode, whose ROW01.json sidecar holds the integer row (A, B1, B2, q, Lz, N));
  DEPOSIT   : certificates/pairs/26-24/pole_<lo>-<hi>.json (its `lat` rows are the counts).
Writes Cases/Pairs/T2d/CountA/KA<LOHI>.lean (counts), CA<LOHI>_<j>.lean (cell chunks, each strip's
cells checked by one `decide +kernel`) and QA<LOHI>.lean (strips, their structure and the bound).
The lines and nodes are those of the deposit's checker (pole.py `pieces_01`): u = 0, u = h,
u = (x - b0)/bs, and per count of Lemma C.5 (b) u = L(x - q), u = v + L(x - q) for L in {L-, L+};
nodes -1, b0, xmax, every q and every crossing. Each strip between consecutive nodes is cut by the
lines into cells; a cell's branch per count is read at its centre.
--plant-cell I: the cell numbered I claims J = 1 for a count where that is false, with K and covers
made consistent with the lie, so only the branch test (brOK) can reject it in the kernel."""
import sys, os, json, re
from fractions import Fraction as F
from math import comb, lcm

args = sys.argv[1:]
atlas, lohi, depf, rowf = args[:4]
opt = dict(zip(args[4::2], args[5::2]))
KMAX = int(opt.get('--max-cells-per-chunk', '60'))
PLANT = int(opt['--plant-cell']) if '--plant-cell' in opt else None
ONLY = tuple(map(int, opt['--only-strips'].split(':'))) if '--only-strips' in opt else None

row = json.load(open(rowf))
dep = json.load(open(depf))
E = row['E']
A, B1, B2, q, Lz, N = row['A'], row['B1'], row['B2'], row['q'], row['Lz'], row['N']
h = F(row['h'][0], E); b0 = F(row['b'][0][1], E); bs = F(row['w'][0][1], E)
assert row['h'][1] == 0 and row['w'][1][0] == 0 and bs > 0
xmax = b0 + bs * h
n = F(dep['n'][0] * dep['n'][1])
counts = []
for r_ in dep['lat']:
    m_, q_, v_, c_ = r_[:4]
    Lm, Lp = (r_[4], r_[5]) if len(r_) == 6 else ((128, 0) if v_ > 0 else (0, 0))
    counts.append(dict(d=v_ > 0, q=F(q_, 10 ** 6), v=F(v_, 1000), Lm=F(Lm), Lp=F(Lp), c=F(c_), m=m_))
print('counts', [(k['d'], str(k['q']), str(k['v']), str(k['Lm']), str(k['Lp'])) for k in counts])

lines = {(F(0), F(0)), (F(0), h), (1 / bs, -b0 / bs)}
nodes = {F(-1), b0, xmax}
for k in counts:
    nodes.add(k['q'])
    if k['d']:
        for L in (k['Lm'], k['Lp']):
            lines.add((L, -L * k['q'])); lines.add((L, k['v'] - L * k['q']))
lines = sorted(lines)
for (s1, t1) in lines:
    for (s2, t2) in lines:
        if s1 != s2:
            nodes.add((t2 - t1) / (s1 - s2))
nodes = sorted(x for x in nodes if -1 <= x <= xmax)

def branch(k, x, u):
    if not k['d']:
        return 1 if x > k['q'] else 0
    L = k['Lm'] if x < k['q'] else k['Lp']
    eps = u - L * (x - k['q'])
    if eps <= 0: return 1
    if eps < k['v']: return 2 if x < k['q'] else 3
    return 0
def aff(k, br):
    if br == 1: return (F(0), F(0), F(1))
    if k['d'] and br in (2, 3):
        L = k['Lm'] if br == 2 else k['Lp']
        return (L / k['v'], -1 / k['v'], 1 - L * k['q'] / k['v'])
    return (F(0), F(0), F(0))

# --- integer charts (as gen_pairs_t2d.py: chartQ = [Lz E d^N] - (E hom(u,d,N,A) + ua hom(u,d,N,B1) + ub ..))
def pmul(p, r):
    if not p or not r: return []
    o = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(r): o[i + j] += a * b
    return o
def padd(*ps):
    m = max(len(p) for p in ps); return [sum(p[i] for p in ps if i < len(p)) for i in range(m)]
def hom(u, D, Nn, p):
    p = p + [0] * (Nn + 1 - len(p)); res = [0]; pw = [1]
    for j in range(Nn + 1):
        if p[j]: res = padd(res, [p[j] * c * D ** (Nn - j) for c in pw])
        pw = pmul(pw, u)
    return res
def bern_ok(c, M):
    c = c + [0] * (M + 1 - len(c))
    # Bernstein coefficients of c on [0, 1] (exact): b_k = sum_j C(k,j)/C(M,j) c_j
    return all(sum(F(comb(k, j), comb(M, j)) * c[j] for j in range(k + 1)) >= 0 for k in range(M + 1))
def homs(Q, lo, w, D, M):
    """Q(x) with x = (lo + w t)/D, times D^M, as a polynomial in t (integers)."""
    return hom([lo, w], D, M, Q)
def cover(Q, M, lo, w, depth, D, maxdepth=20):
    if bern_ok(homs(Q, lo, w, D, M), M): return [(lo, w, depth)]
    if depth == maxdepth: return None
    l = cover(Q, M, 2 * lo, w, depth + 1, 2 * D)
    if l is None: return None
    r = cover(Q, M, 2 * lo + w, w, depth + 1, 2 * D)
    return None if r is None else l + r
def den_lcm(*xs): return lcm(*[x.denominator for x in xs])
def shift(Ka, Kb, Kc, Kd):
    As = padd([Kd * a for a in A], [-q * Kc, -q * Ka])
    Bs = padd([Kd * b for b in B1], [-q * Kb])
    Cs = [Kd * b for b in B2]
    return As, Bs, Cs, Kd * q, Kd * Lz
def chartQ(As, Bs, Cs, Lzs, u, d, Nn, Em, ua):
    inner = padd([Em * c for c in hom(u, d, Nn, As)], pmul(ua, hom(u, d, Nn, Bs)))
    return padd([Lzs * Em * d ** Nn], [-c for c in inner])
def edge(K, x1, x2, s, t):
    d = den_lcm(x1, x2); Y0 = int(x1 * d); Y1 = int((x2 - x1) * d)
    a1, a2 = s * x1 + t, s * x2 + t
    Em = den_lcm(a1, a2); A0 = int(a1 * Em); A1 = int((a2 - a1) * Em)
    As, Bs, Cs, qs, Lzs = shift(*K)
    assert len(As) <= N + 1 and len(Bs) <= N + 1 and len(Cs) <= N + 1
    Q = chartQ(As, Bs, Cs, Lzs, [Y0, Y1], d, N, Em, [A0, A1])
    M = len(Q) - 1
    lv = cover(Q, M, 0, 1, 0, 1)
    if lv is None:
        mn = min(sum(F(c) * F(i, 200) ** j for j, c in enumerate(Q)) for i in range(201))
        sys.exit('NO COVER: edge u = %s x + %s on [%s, %s], grid min %s' % (s, t, x1, x2, float(mn)))
    dep = max(dp for _, _, dp in lv); D = 2 ** dep
    return (Y0, Y1, d, Em, A0, A1, (D, M, [w * 2 ** (dep - dp) for _, w, dp in lv])), len(lv)

def ql(x): return '((%d : ℤ) / (%d : ℤ) : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator
def el(e):
    Y0, Y1, d, Em, A0, A1, (D, M, ws) = e
    return '([%d, %d], %d, %d, [%d, %d], (%d, %d, [%s]))' % (Y0, Y1, d, Em, A0, A1, D, M, ', '.join(map(str, ws)))

strips = []; ncell = 0; npieces = 0; cid = 0
for si, (x1, x2) in enumerate(zip(nodes, nodes[1:])):
    if ONLY and not (ONLY[0] <= si < ONLY[1]): continue
    xm = (x1 + x2) / 2
    bot = (F(0), F(0)) if xm <= b0 else (1 / bs, -b0 / bs)
    vb = bot[0] * xm + bot[1]
    mids = sorted({(s * xm + t, (s, t)) for (s, t) in lines if vb < s * xm + t < h})
    chain = [bot] + [st for _, st in mids] + [(F(0), h)]
    cells = []
    for (s1, t1), (s2, t2) in zip(chain, chain[1:]):
        um = ((s1 * xm + t1) + (s2 * xm + t2)) / 2
        brs = [branch(k, xm, um) for k in counts]
        if cid == PLANT:
            # planted lie: claim J = 1 for the first count whose true branch is not 1 (overstating J makes the
            # bound easier, so only brOK can catch it); K and both edge covers are made consistent with the lie.
            ip = next(i for i, b in enumerate(brs) if b != 1)
            brs[ip] = 1
            print('PLANTED cell %d: count %d branch forced to 1' % (cid, ip), flush=True)
        al = [aff(k, b) for k, b in zip(counts, brs)]
        Sa = n * sum(k['c'] * a[0] for k, a in zip(counts, al))
        Sb = n * sum(k['c'] * a[1] for k, a in zip(counts, al))
        Sc = n * sum(k['c'] * a[2] for k, a in zip(counts, al))
        Kd = den_lcm(Sa, Sb, Sc); K = (int(Sa * Kd), int(Sb * Kd), int(Sc * Kd), Kd)
        e1, p1 = edge(K, x1, x2, s1, t1)
        e2, p2 = edge(K, x1, x2, s2, t2)
        npieces += p1 + p2
        cells.append('⟨%s, %s, %s, %s, %s, %s, [%s], %d, %d, %d, %d,\n      %s,\n      %s⟩' % (
            ql(x1), ql(x2), ql(s1), ql(t1), ql(s2), ql(t2), ', '.join(map(str, brs)), K[0], K[1], K[2], K[3],
            el(e1), el(e2)))
        cid += 1
    ncell += len(cells)
    strips.append((si, x1, x2, cells))
    print('strip %d [%s, %s]: %d cells' % (si, float(x1), float(x2), len(cells)), flush=True)
print('lines', len(lines), 'nodes', len(nodes), 'strips', len(strips), 'cells', ncell, 'cover pieces', npieces)

B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d'
D_ = os.path.join(atlas, 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/CountA')
os.makedirs(D_, exist_ok=True)
HDR = '/-\nCopyright (c) 2026 ATLAS contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n\n'
NS = 'D4Packing.CasePairs.T2d.CountA.A%s' % lohi
OPEN = 'open D4Packing.CasePairs.T2d.CountCut D4Packing.CasePairs.Ordinary\n'
ks = ',\n  '.join('⟨%s, %s, %s, %s, %s, %s⟩' % ('true' if k['d'] else 'false', ql(k['q']), ql(k['v']), ql(k['Lm']),
                  ql(k['Lp']), ql(k['c'])) for k in counts)
open(os.path.join(D_, 'KA%s.lean' % lohi), 'w').write(HDR +
    'public import %s.Pairs.PA%s\npublic import %s.CountCut\n\n' % (B, lohi, B) +
    '/-!\n# The counts of the pole pair row of `T2dA%s` (generated by `gen_counts_t2d.py`)\n-/\n\n' % lohi +
    '@[expose] public section\n\nset_option autoImplicit false\n\nnamespace %s\n\n%s\n' % (NS, OPEN) +
    '/-- The counts (`lat` of the deposit file, `L₋ = 128`, `L₊ = 0` for a four-entry row). -/\n'
    'def ks : List CntQ := [\n  %s]\n\n' % ks +
    '/-- The number of ordered pairs of type `(0, pole)`. -/\ndef n : ℚ := %s\n\n' % ql(n) +
    'end %s\n' % NS)
chunks = []; cur = []; cn = 0
for st in strips:
    if cur and cn + len(st[3]) > KMAX:
        chunks.append(cur); cur = []; cn = 0
    cur.append(st); cn += len(st[3])
if cur: chunks.append(cur)
P01 = 'D4Packing.CasePairs.Ordinary.PA%s.rz_0_1' % lohi
for j, ch in enumerate(chunks):
    L = [HDR, 'public import %s.CountA.KA%s\n\n' % (B, lohi),
         '/-!\n# Cells of the pole pair row of `T2dA%s`, part %d (generated by `gen_counts_t2d.py`)\n-/\n\n' % (lohi, j),
         '@[expose] public section\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n',
         'namespace %s\n\n%s\n' % (NS, OPEN)]
    for (si, x1, x2, cells) in ch:
        L.append('/-- The cells of strip %d. -/\ndef k%d : List CellQ := [\n    %s]\n\n' % (si, si, ',\n    '.join(cells)))
        L.append('set_option maxHeartbeats 0 in\ntheorem g%d : ∀ c ∈ k%d, cellOK %s %d ks n c = true :=\n'
                 '  List.all_eq_true.mp (by decide +kernel)\n\n' % (si, si, P01, N))
    L.append('end %s\n' % NS)
    open(os.path.join(D_, 'CA%s_%d.lean' % (lohi, j)), 'w').write(''.join(L))
L = [HDR] + ['public import %s.CountA.CA%s_%d\n' % (B, lohi, j) for j in range(len(chunks))]
L += ['\n/-!\n# The pole pair row of `T2dA%s` with its counts (generated by `gen_counts_t2d.py`)\n\n' % lohi,
      '%d strips, %d cells, %d one-variable pieces. -/\n\n' % (len(strips), ncell, npieces),
      '@[expose] public section\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n',
      'namespace %s\n\n%s\n' % (NS, OPEN)]
L.append('/-- The strips. -/\ndef sts : List StripQ := [\n  %s]\n\n' % ',\n  '.join(
    '⟨%s, %s, k%d⟩' % (ql(x1), ql(x2), si) for (si, x1, x2, _) in strips))
if ONLY is None:
    L.append('theorem sts_ok : stripsOK %s %d ks n %s %s %s (%s + %s * %s) (-1) true sts = true := by\n  decide +kernel\n\n'
             % (P01, N, ql(h), ql(b0), ql(bs), ql(b0), ql(bs), ql(h)))
    L.append('theorem sts_cells : List.Forall (fun st => ∀ c ∈ st.cells, cellOK %s %d ks n c = true) sts :=\n  ⟨%s⟩\n\n'
             % (P01, N, ', '.join('g%d' % si for (si, *_r) in strips)))
    L.append('/-- **The pole pair row with its counts** on `0 ≤ u ≤ h`, `-1 ≤ x ≤ b₀ + b_s u`. -/\n'
             'theorem bound_0_1 {A B1 B2 : ℝ → ℝ} {L : ℝ} (hR : RowEnc %s %d A B1 B2 L) {x u : ℝ}\n'
             '    (hu0 : 0 ≤ u) (hu1 : u ≤ ((%s : ℚ) : ℝ)) (hx0 : -1 ≤ x)\n    (hx1 : x ≤ ((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ) * u) :\n'
             '    A x + B1 x * u - (n : ℝ) * jSum ks x u ≤ L :=\n'
             '  bound_of_strips hR ks (by norm_num [n]) (by norm_num) sts sts_ok sts_cells hu0 hu1 hx0 hx1\n\n'
             % (P01, N, ql(h), ql(b0), ql(bs)))
L.append('end %s\n' % NS)
open(os.path.join(D_, 'QA%s.lean' % lohi), 'w').write(''.join(L))
print('chunks', len(chunks))
