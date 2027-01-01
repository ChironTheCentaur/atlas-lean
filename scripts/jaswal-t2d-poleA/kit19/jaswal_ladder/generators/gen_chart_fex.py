#!/usr/bin/env python3
"""FastFEx triple-chart certificate generator (PR 902 `M`-module format, monolithic charts).

usage: gen_chart_fex.py --atlas DIR --tab-import MOD --tab-pkg NS --data-ns NS --sys NAME
         --deposit REL --sha SHA --t t000 --F n,n,n --J 0,1,2 --cid c26 --out FILE.lean --ns NS
         [--B 32] [--plant leaf|field|gram] [--stats FILE.json] [--depth 40]

Every number comes from Lean: a probe `#eval`s `chartFEx`, `evalFEx1`, `lift1`, `evalFExS`, `liftS`,
`digsFast`, `fac3Fast` and `p3OfQE (gramQE ...)` exactly as `bindFEx` / `gramTermsOK` do, and this
script only rounds (floor for the chart, ceil for the Gram), packs, and searches the subdivision tree
with a bit-exact model of `PackedBernstein.check`. Every emitted fact is re-checked by `decide +kernel`
in the module, so a model error makes the build fail; it can not make a false theorem.

`--F`: per vertex `n` (free), `0` (some false), `1` (some true). `--J`: edge indices (card = #free).
"""
import argparse, json, os, re, subprocess, sys, time
from fractions import Fraction
from math import lcm

ap = argparse.ArgumentParser()
for k in ('atlas', 'tab-import', 'tab-pkg', 'data-ns', 'sys', 'deposit', 'sha', 't', 'F', 'J', 'cid',
          'out', 'ns'):
    ap.add_argument('--' + k, required=True)
ap.add_argument('--B', type=int, default=32)
ap.add_argument('--c', type=int, default=2)
ap.add_argument('--mode', default='auto')   # mono | pieces | auto (mono iff full grid N <= --mono-max)
ap.add_argument('--open', default='')
ap.add_argument('--wextra', type=int, default=8)
ap.add_argument('--max-boxes', type=int, default=200000)
ap.add_argument('--mono-max', type=int, default=4000)
ap.add_argument('--Bq', type=int, default=48)
ap.add_argument('--extra', type=int, default=16)
ap.add_argument('--depth', type=int, default=40)
ap.add_argument('--cut', type=int, default=300)
ap.add_argument('--part-bytes', type=int, default=2500000)  # split cut subtrees into chained modules of ~this size
ap.add_argument('--split-base', type=int, default=0)  # 1: a pieces-mode chart keeps only its last check; the rest goes to a module <chart>_b0
ap.add_argument('--split-nodes', type=int, default=40)  # ... and that check in subtrees of at most this many nodes
ap.add_argument('--cut2', type=int, default=100)      # second-level pieces of the stub: <= this many nodes
ap.add_argument('--cut2-min', type=int, default=200)  # ... made only when the stub has more nodes than this
ap.add_argument('--plant', default='')
ap.add_argument('--ceil', type=int, default=0)   # 1: under the file's cosine ceilings upper_cos (T2a.CeilChart)
ap.add_argument('--engine', default='auto')   # tree search: c (treesearch.c), py, auto (c, else py), both (compare)
ap.add_argument('--stats', default='')
ap.add_argument('--probe-cache', default='')
a = ap.parse_args()
T0 = time.time()
t = a.t                                    # e.g. t011
L = 'L' + t[1:]
Fs = a.F.split(',')
Flean = '![%s]' % ', '.join({'n': 'none', '0': 'some false', '1': 'some true'}[f] for f in Fs)
Jl = [int(j) for j in a.J.split(',') if j != '']
Jlean = '{%s}' % ', '.join(map(str, Jl)) if Jl else '∅'
assert len(Jl) == Fs.count('n')
TAB = a.tab_pkg + '.Tab'

# ---------------------------------------------------------------- Lean probe
PROBE = '''import %(imp)s
open PackedBernstein PackedBernstein.Hom D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.W19.FastFEx
open D4Packing.CasePairs.T2a.W19.FExBridge

def nzQ (q : ℚ) : Bool := q != 0
def topIdx {α : Type} (l : List α) (p : α → Bool) : ℕ :=
  ((List.range l.length).zip l).foldl (fun m (i, x) => if p x then max m i else m) 0
def gdeg (g : Poly3) : ℕ × ℕ × ℕ :=
  (topIdx g (fun p2 => p2.any (fun p1 => p1.any nzQ)),
   g.foldl (fun m p2 => max m (topIdx p2 (fun p1 => p1.any nzQ))) 0,
   g.foldl (fun m p2 => p2.foldl (fun m' p1 => max m' (topIdx p1 nzQ)) m) 0)

#eval show IO Unit from do
  let P := %(T)s.P
  let FT := %(T)s.fastTab
  let t := %(T)s.%(t)s
  let F : Fin 3 → Option Bool := %(F)s
  let J : Finset (Fin 3) := %(J)s
  let e := chartFEx P FT t %(T)s.%(L)s F J
  IO.println s!"OK {chartFExOK P FT t %(T)s.%(L)s F J}"
  let vt : Fin 3 → Fin %(c)d := ![t.1, t.2.1, t.2.2]
  let g := p3OfQE (gramQE (fun k => FT.ubar (vt k)) (fun k => FT.bQ (vt (ends k).1) (vt (ends k).2))
    (wrow (FT.wQ t.1 t.2.1) (FT.wQ t.2.1 t.1) (FT.wQ t.1 t.2.2) (FT.wQ t.2.2 t.1)
      (FT.wQ t.2.1 t.2.2) (FT.wQ t.2.2 t.2.1)) F J)
  IO.println s!"G {g}"
  let A := evalFEx1 P 0 e
  let (g0, g1, g2) := gdeg g
  let d0 := max A.d0 g0
  let d1 := max A.d1 g1
  let d2 := max A.d2 g2
  let ks := A.ks
  let lf := lift1 P A ks d0 d1 d2
  let Fb := lf.toNat.log2 + 2
  let fm1 := Fb - 1
  let N := (d0 + 1) * (d1 + 1) * (d2 + 1)
  IO.println s!"A {A.ks} {A.d0} {A.d1} {A.d2} D {d0} {d1} {d2} FB {Fb} N {N}"
  let s2 := Fb
  let s1 := Fb * (d2 + 1)
  let s0 := Fb * ((d1 + 1) * (d2 + 1))
  let R := evalFExS P 0 s0 s1 s2 e
  let V := liftS P s0 s1 s2 R ks d0 d1 d2
  let Q := (V + intShl (repFast N Fb : ℤ) fm1).toNat
  let ds := digsFast Fb 16 N Q
  let fs := fac3Fast d0 d1 d2
  IO.println s!"LEN {ds.length} {fs.length}"
  for (d, f) in ds.zip fs do
    IO.println s!"V {(f : ℤ) * (d : ℤ) - (f : ℤ) * ((2 ^ fm1 : ℕ) : ℤ)}"
''' % dict(imp=a.tab_import, T=TAB, t=t, L=L, F=Flean, J=Jlean, c=a.c)

PPROBE = PROBE.split('  let A := evalFEx1 P 0 e')[0] + '''  let A := evalFEx1 P 0 e
  let (g0, g1, g2) := gdeg g
  IO.println s!"FULL {max A.d0 g0} {max A.d1 g1} {max A.d2 g2}"
  let pcs := chartFExPieces P FT t %(T)s.%(L)s F J
  IO.println s!"NP {pcs.length}"
  for e in pcs do
    let A := evalFEx1 P 0 e
    let d0 := A.d0
    let d1 := A.d1
    let d2 := A.d2
    let ks := A.ks
    let lf := lift1 P A ks d0 d1 d2
    let Fb := lf.toNat.log2 + 2
    let fm1 := Fb - 1
    let N := (d0 + 1) * (d1 + 1) * (d2 + 1)
    let D0 := (kf P ks).toNat * (d0.factorial * d1.factorial * d2.factorial)
    IO.println s!"PIECE {ks} {d0} {d1} {d2} FB {Fb} D0 {D0}"
    let s2 := Fb
    let s1 := Fb * (d2 + 1)
    let s0 := Fb * ((d1 + 1) * (d2 + 1))
    let R := evalFExS P 0 s0 s1 s2 e
    let V := liftS P s0 s1 s2 R ks d0 d1 d2
    let Q := (V + intShl (repFast N Fb : ℤ) fm1).toNat
    let ds := digsFast Fb 16 N Q
    let fs := fac3Fast d0 d1 d2
    for (d, f) in ds.zip fs do
      IO.println s!"V {(f : ℤ) * (d : ℤ) - (f : ℤ) * ((2 ^ fm1 : ℕ) : ℤ)}"
    IO.println "ENDPIECE"
''' % dict(T=TAB, L=L)


def run_probe(src, cache):
    if cache and os.path.exists(cache):
        return open(cache).read()
    pf = os.path.join(a.atlas, '_probe_chart_%s_%d.lean' % (a.cid, os.getpid()))
    open(pf, 'w').write(src)
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    lk = os.environ.get('LEAN_LOCK')
    # the timeout bounds lean itself, not the wait for the lock (PROBE_TIMEOUT seconds, default 3500)
    tmo = os.environ.get('PROBE_TIMEOUT', '3500')
    try:
        r = subprocess.run((['flock', lk] if lk else []) + ['timeout', tmo, 'lake', 'env', 'lean', pf], cwd=a.atlas,
                           capture_output=True, text=True, env=env)
    finally:
        if os.path.exists(pf):
            os.remove(pf)
    if r.returncode != 0 or 'OK true' not in r.stdout:
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        sys.exit('probe failed rc=%d' % r.returncode)
    if cache:
        open(cache, 'w').write(r.stdout)
    return r.stdout


mode = a.mode
pcache = a.probe_cache
out = None
if mode in ('auto', 'pieces'):
    out = run_probe(PPROBE, pcache and pcache + '.pieces')
    full = [int(v) for v in re.search(r'^FULL (\d+) (\d+) (\d+)$', out, re.M).groups()]
    Nfull = (full[0] + 1) * (full[1] + 1) * (full[2] + 1)
    if mode == 'auto':
        mode = 'mono' if Nfull <= a.mono_max else 'pieces'
if mode == 'mono':
    out = run_probe(PROBE, pcache)
T_PROBE = time.time() - T0

lines = out.splitlines()
if mode == 'mono':
    mA = re.search(r'^A \[([0-9, ]*)\] (\d+) (\d+) (\d+) D (\d+) (\d+) (\d+) FB (\d+) N (\d+)$', out, re.M)
    ks = [int(v) for v in mA.group(1).split(',') if v.strip()]
    dd = [int(mA.group(i)) for i in (5, 6, 7)]
    Fb, N = int(mA.group(8)), int(mA.group(9))
    vals = [int(l[2:]) for l in lines if l.startswith('V ')]
    assert len(vals) == N, (len(vals), N)
else:
    pieces, cur = [], None
    for l in lines:
        if l.startswith('PIECE '):
            m = re.match(r'^PIECE \[([0-9, ]*)\] (\d+) (\d+) (\d+) FB (\d+) D0 (\d+)$', l)
            cur = dict(ks=[int(v) for v in m.group(1).split(',') if v.strip()],
                       d=[int(m.group(i)) for i in (2, 3, 4)], Fb=int(m.group(5)), D0=int(m.group(6)), v=[])
        elif l.startswith('V ') and cur is not None:
            cur['v'].append(int(l[2:]))
        elif l == 'ENDPIECE':
            pieces.append(cur); cur = None
    NP = int(re.search(r'^NP (\d+)$', out, re.M).group(1))
    assert len(pieces) == NP
    for q in pieces:
        assert len(q['v']) == (q['d'][0] + 1) * (q['d'][1] + 1) * (q['d'][2] + 1)
    dd = [max([full[i]] + [q['d'][i] for q in pieces]) for i in range(3)]
    N = (dd[0] + 1) * (dd[1] + 1) * (dd[2] + 1)
shape = [d + 1 for d in dd]
assert shape[0] * shape[1] * shape[2] == N

# ---------------------------------------------------------------- Gram (exact, from Lean's Poly3)
gl = next(l for l in lines if l.startswith('G '))[2:]
gpy = json.loads(re.sub(r'(-?\d+(?:/\d+)?)', r'"\1"', gl))
gq = {}
for i, p2 in enumerate(gpy):
    for j, p1 in enumerate(p2):
        for k, c in enumerate(p1):
            q = Fraction(c)
            if q: gq[(i, j, k)] = q
EG = 1
for q in gq.values(): EG = lcm(EG, q.denominator)
G = {}                                      # (i, j) -> list over k
for (i, j, k), q in gq.items():
    assert i <= dd[0] and j <= dd[1] and k <= dd[2]
    G.setdefault((i, j), [0] * (k + 1))
    row = G[(i, j)]
    if len(row) <= k: row.extend([0] * (k + 1 - len(row)))
    row[k] = int(q * EG)
if a.plant == 'gram':
    EG += 1
Gterms = [(1, [0] * i + [1], [0] * j + [1], G[(i, j)]) for (i, j) in sorted(G)]


def descf(i, j):
    r = 1
    for m in range(j): r *= i - m
    return r


def fact(n):
    r = 1
    for m in range(2, n + 1): r *= m
    return r


def bvec(n, q):
    return [sum(descf(i, j) * fact(n - j) * (q[j] if j < len(q) else 0) for j in range(i + 1))
            for i in range(n + 1)]


def rootnet(terms):
    """the packed root net's integers of a sum of terms c * u(z0) * v(z1) * w(z2), and the field width bound"""
    conv = [(c, bvec(dd[0], u), bvec(dd[1], v), bvec(dd[2], w)) for c, u, v, w in terms]
    out = [0] * N
    for c, u, v, w in conv:
        for i, ui in enumerate(u):
            if not ui: continue
            for j, vj in enumerate(v):
                if not vj: continue
                base = (i * shape[1] + j) * shape[2]
                for l, wl in enumerate(w):
                    if wl: out[base + l] += c * ui * vj * wl
    bnd = sum(abs(c) * max(map(abs, u)) * max(map(abs, v)) * max(map(abs, w)) for c, u, v, w in conv)
    return out, bnd.bit_length() + 2


grt, FG = rootnet(Gterms)

# ---------------------------------------------------------------- engine (bit-exact model)
B = a.B
O = 1 << B
W = B + max(shape) + 2 + a.wextra           # Cfg.Good: B + n_i + 2 <= W; extra bits widen M-leaf multipliers


def rep(n, w): return ((1 << (w * n)) - 1) // ((1 << w) - 1)


R = rep(N, W)
GUARD = R << (W - 1)
MASK = (1 << W) - 1


def pack(v):
    x = 0
    for i, z in enumerate(v):
        assert -O <= z <= O, z
        x |= (z + O) << (W * i)
    return x


def unpack(x): return [((x >> (W * i)) & MASK) - O for i in range(N)]


def stride(ax):
    s = 1
    for n in shape[ax + 1:]: s *= n
    return s


SEL = {}


def sel(ax, j):
    if (ax, j) not in SEL:
        n, st = shape[ax], stride(ax)
        outer = N // (n * st)
        SEL[(ax, j)] = rep(outer, W * n * st) * ((rep(st, W) * MASK) << (W * st * j))
    return SEL[(ax, j)]


def low(k): return R * ((1 << (W - k)) - 1)


def halve(x, ax, side, up):
    n, st = shape[ax], stride(ax)
    d = n - 1
    Q = [x]
    for k in range(d): Q.append(Q[-1] + (Q[-1] >> (W * st)))
    out = 0
    for j in range(n):
        k = j if side == 0 else d - j
        q = Q[k] + (R * ((1 << k) - 1) if up else 0)
        part = (q >> k) & (low(k) & sel(ax, 0 if side == 0 else j))
        out += part << (W * st * j) if side == 0 else part
    return out


def leafP(x): return (x + R * ((1 << (W - 1)) - O)) & GUARD == GUARD
def leafG(y): return (y + R * ((1 << (W - 1)) - O)) & GUARD == 0


def leafM(x, y, num, den):
    K = 1 << (B + 2)
    T = den * O + num * (K - O)
    if not (0 < den and T < (1 << (W - 1))): return False
    X = den * x + num * (R * K - y) + R * ((1 << (W - 1)) - T)
    return X & GUARD == GUARD


def simplest(lo, hi):
    if lo.denominator == 1: return lo
    n = lo.numerator // lo.denominator
    if n + 1 <= hi: return Fraction(n + 1)
    r = simplest(1 / (hi - n), 1 / (lo - n))
    return n + 1 / r


def multiplier(p, g):
    lo, hi = Fraction(0), None
    for u, v in zip(p, g):
        if v > 0:
            if u < 0: return None
            hi = Fraction(u, v) if hi is None else min(hi, Fraction(u, v))
        elif v < 0:
            if u < 0: lo = max(lo, Fraction(u, v))
        elif u < 0: return None
    if hi is not None and lo > hi: return None
    return simplest(lo, hi if hi is not None else lo + 1)


# ---------------------------------------------------------------- roots
from math import comb


def elevH(p, dq, n):
    """homogeneous elevation: H_j = sum_i p_i prod_a C(dq_a, i_a) C(n_a - dq_a, j_a - i_a), last axis fastest"""
    cur, cs = p, [dq[0] + 1, dq[1] + 1, dq[2] + 1]
    for ax in range(3):
        m, nn = dq[ax], n[ax]
        w = [[comb(m, i) * comb(nn - m, j - i) if 0 <= j - i <= nn - m else 0 for j in range(nn + 1)]
             for i in range(m + 1)]
        ns = list(cs); ns[ax] = nn + 1
        st_in = 1
        for v in cs[ax + 1:]: st_in *= v
        outer = 1
        for v in cs[:ax]: outer *= v
        res = [0] * (ns[0] * ns[1] * ns[2])
        for o in range(outer):
            for r in range(st_in):
                col = [cur[(o * cs[ax] + i) * st_in + r] for i in range(m + 1)]
                for j in range(nn + 1):
                    acc = 0
                    for i in range(m + 1):
                        if col[i] and w[i][j]: acc += col[i] * w[i][j]
                    res[(o * ns[ax] + j) * st_in + r] = acc
        cur, cs = res, ns
    return cur


if mode == 'mono':
    kp = 0
    while max(abs(v >> kp) for v in vals) > O: kp += 1
    xv = [v >> kp for v in vals]
    if a.plant == 'field':
        xv[N // 2] += 1
    x = pack(xv)
else:
    extra = a.extra
    bm = [comb(dd[0], i) * comb(dd[1], j) * comb(dd[2], l)
          for i in range(shape[0]) for j in range(shape[1]) for l in range(shape[2])]
    # exact elevated total, scaled by Dall, to pick shR
    Dall = 1
    for q in pieces: Dall = lcm(Dall, q['D0'])
    Hs = [elevH(q['v'], q['d'], dd) for q in pieces]
    tot = [sum(H[j] * (Dall // q['D0']) for H, q in zip(Hs, pieces)) for j in range(N)]
    M = max(abs(tv) // (b * Dall) + 1 for tv, b in zip(tot, bm))
    shR = max(M.bit_length() - B + 1, 0)
    while True:
        ps_ = []
        for q in pieces:
            Dq = q['D0'] << shR
            ps_.append([(v << extra) // Dq for v in q['v']])
        Hp = [elevH(pv, q['d'], dd) for pv, q in zip(ps_, pieces)]
        xv = [sum(H[j] for H in Hp) // (bm[j] << extra) for j in range(N)]
        if max(abs(v) for v in xv) <= O: break
        shR += 1
    if a.plant == 'field':
        xv[N // 2] += 1
    x = pack(xv)
    pnets = []
    for pv, q in zip(ps_, pieces):
        Bq = max(a.Bq, max(abs(v) for v in pv).bit_length())
        Wq = Bq + 2
        Oq = 1 << Bq
        xq = 0
        for i, v in enumerate(pv): xq |= (v + Oq) << (Wq * i)
        pnets.append(dict(B=Bq, W=Wq, O=Oq, x=xq))
    sumb = sum(1 << (pn['B'] + 1 + dd[0] + dd[1] + dd[2]) for pn in pnets)
    We = sumb.bit_length()
kg = 0
while max(abs(-((-v) >> kg)) for v in grt) > O: kg += 1
y = pack([-((-v) >> kg) for v in grt])

def ceilings():
    """per side: cap (constant, then the slope in z0, z1, z2), the side's own variable or None if tight, the ceiling"""
    if not a.ceil: return []
    dj, ty = json.load(open(os.path.join(os.environ['DEP'], 'certificates', a.deposit))), [int(ch) for ch in a.t[1:]]
    FR = lambda v: Fraction(v, 10 ** 6)
    Fl = [v.strip() for v in a.F.split(',')]
    Jl = {int(v) for v in a.J.split(',') if v.strip()}
    free = [i for i in range(3) if Fl[i] == 'n']
    side = [e for e in range(3) if e not in Jl]
    res = []
    for e, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
        r, s_ = ty[i], ty[j]
        cc = [FR(dj['b'][r][s_]), Fraction(0), Fraction(0), Fraction(0)]
        for v, wv, hv in ((i, dj['w'][r][s_], dj['h'][r]), (j, dj['w'][s_][r], dj['h'][s_])):
            if Fl[v] == 'n': cc[1 + free.index(v)] += FR(wv) * FR(hv)
            elif Fl[v] == '1': cc[0] += FR(wv) * FR(hv)
        res.append((cc, len(free) + side.index(e) if e in side else None, FR(dj['upper_cos'][r][s_])))
    return res




def ceil_terms(cap, v, k):
    """E (k - cosine) as terms, E the common denominator; None if the cosine never passes the ceiling"""
    p = {}                                       # exponents of z0, z1, z2 -> coefficient of k - cosine
    def add(e, q): p[tuple(e)] = p.get(tuple(e), 0) + q
    unit = lambda i: [int(m == i) for m in range(3)]
    add([0, 0, 0], k + (v is not None))          # cosine = cap, or -1 + z_v (cap + 1)
    z = unit(v) if v is not None else [0, 0, 0]
    add(z, -cap[0] - (v is not None))
    for i in range(3):
        if cap[1 + i]: add([m + n for m, n in zip(z, unit(i))], -cap[1 + i])
    if sum(cap) <= k: return None
    E = 1
    for q in p.values(): E = lcm(E, Fraction(q).denominator)
    return E, [(1, [0] * e[0] + [1], [0] * e[1] + [1], [0] * e[2] + [int(q * E)]) for e, q in sorted(p.items()) if q]


# the constraint nets after the Gram determinant: (side, E, terms, net, shift, field width)
CEIL = []
for e_, (cc_, v_, k_) in enumerate(ceilings()):
    if a.plant == 'ceil': k_ += Fraction(1, 10 ** 6)   # every ceiling 1e-6 too high
    ct = ceil_terms(cc_, v_, k_)
    if ct is None: continue
    rt_, F_ = rootnet(ct[1])
    sh_ = 0
    while max(abs(-((-v) >> sh_)) for v in rt_) > O: sh_ += 1
    CEIL.append((e_, ct[0], ct[1], pack([-((-v) >> sh_) for v in rt_]), sh_, F_))
YS = [y] + [q[3] for q in CEIL]

live = [ax for ax in range(3) if shape[ax] > 1]
st = dict(boxes=0, P=0, G=0, M=0, fail=0)


def leaf(xx, yy):
    if leafP(xx): return 'P'
    if leafG(yy): return 'G'
    m = multiplier(unpack(xx), unpack(yy))
    if m is not None and leafM(xx, yy, m.numerator, m.denominator):
        return ['M', m.numerator, m.denominator]
    return None


def search(xx, yy, depth):
    st['boxes'] += 1
    lf = leaf(xx, yy)
    if lf is not None:
        st[lf if isinstance(lf, str) else 'M'] += 1
        return lf
    if depth >= a.depth or st['boxes'] > a.max_boxes:
        st['fail'] += 1
        if st['fail'] <= 5:
            u = unpack(xx); g = unpack(yy)
            st.setdefault('fails', []).append(dict(depth=depth, minx=min(u), ming=min(g), maxg=max(g)))
        return 'P'
    ax = live[depth % len(live)]
    return [ax] + [search(halve(xx, ax, s, False), halve(yy, ax, s, True), depth + 1) for s in (0, 1)]


sys.setrecursionlimit(10000)


def search_c(xx, yys):
    """the same search by treesearch.c; None if it can't run (no compiler, B out of range)"""
    import ctypes, tempfile
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'treesearch.c')
    try:
        with tempfile.TemporaryDirectory() as td:
            so = os.path.join(td, 'ts.so')
            subprocess.run(['cc', '-O3', '-march=native', '-shared', '-fPIC', '-o', so, src] + (['-DWIDE'] if B > 60 else []), check=True, capture_output=True)
            lib = ctypes.CDLL(so)
    except Exception as e:
        print('treesearch.c not usable: %r' % e, file=sys.stderr)
        return None
    I64 = ctypes.c_int64
    lib.tree_search.restype = I64
    lib.tree_search.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_int] * 3 + [I64, ctypes.c_int, ctypes.c_int] + [ctypes.c_void_p] * 2
    lib.tree_free.argtypes = [ctypes.c_void_p]
    nb = 16 if B > 60 else 8
    arr = lambda v: b''.join((z + O).to_bytes(nb, 'little') for z in unpack(v))
    s5, ptr = (I64 * 16)(), ctypes.POINTER(I64)()
    m = lib.tree_search(arr(xx), b''.join(arr(yy) for yy in yys), (ctypes.c_int * 3)(*shape), B, W, a.depth, a.max_boxes,
                        0 if a.engine == 'both' else 5, len(yys), s5, ctypes.byref(ptr))
    if m < 0:
        return None
    toks = ptr[:m]
    lib.tree_free(ptr)
    cst = dict(zip(('boxes', 'P', 'G', 'M', 'fail'), s5))
    pos = 0

    def rd():
        """the subtree, and for each net the same subtree closed by that net alone (or None)"""
        nonlocal pos
        if pos >= m: return 'P', ['P'] * len(yys)  # search stopped early: a FAIL, the tree is not used
        k = toks[pos]; pos += 1
        if k == 0: return 'P', ['P'] * len(yys)
        if k == 1:
            alt = []
            for _ in yys:
                z = toks[pos]; pos += 1
                if z == 2:
                    alt.append(['M', toks[pos], toks[pos + 1]]); pos += 2
                else: alt.append('G' if z else None)
            return ['L', alt], alt
        (l_, la), (r_, ra) = rd(), rd()
        alt = [None if p is None or q is None else [k - 3, p, q] for p, q in zip(la, ra)]
        return (['L', alt] if any(q is not None for q in alt) else [k - 3, l_, r_]), alt
    u, alt = rd()
    if len(yys) == 1: u = alt[0]
    else:
        def pick(q):                               # one net for a whole subtree: the Gram determinant if it works
            if q == 'P': return ['L', 0, 'P']
            if q[0] == 'L':
                e = next(i for i, p in enumerate(q[1]) if p is not None)
                return ['L', e, q[1][e]]
            return [q[0], pick(q[1]), pick(q[2])]
        u = pick(u)
        cst['use'] = [0] * len(yys); cst['top'] = 0
        def cnt(q):
            if q[0] == 'L': cst['use'][q[1]] += 1
            else: cst['top'] += 1; cnt(q[1]); cnt(q[2])
        cnt(u)
    assert pos == m or cst['fail']
    for i in range(s5[5]):                         # where it failed: replay the turns
        d, turns = s5[6 + 2 * i], s5[7 + 2 * i]
        fx, fy, box = xx, yys[0], [[Fraction(0), Fraction(1)] for _ in range(3)]
        for t in range(d):
            ax, sd = live[t % len(live)], turns >> t & 1
            fx, fy = halve(fx, ax, sd, False), halve(fy, ax, sd, True)
            box[ax][1 - sd] = sum(box[ax]) / 2
        ux, uy = unpack(fx), unpack(fy)
        cst.setdefault('fails', []).append(dict(depth=d, minx=min(ux), ming=min(uy), maxg=max(uy),
                                                box=['%.6f..%.6f' % (float(p), float(q)) for p, q in box]))
    return u, cst


TOP = bool(a.ceil)                    # emit a CTree: leaves ['L', constraint, tree] under nodes that halve every net
if TOP: assert a.engine != 'py', 'the ceilings need treesearch.c'
res_c = search_c(x, YS) if a.engine != 'py' else None
if a.engine in ('c', 'both'): assert res_c is not None, 'treesearch.c did not run'
if res_c is not None and a.engine != 'both':
    tree, st = res_c
else:
    tree = search(x, y, 0)
    if a.engine == 'both':
        assert res_c[0] == tree and all(res_c[1][k] == st[k] for k in ('boxes', 'P', 'G', 'M', 'fail')), 'engines differ: %s %s' % (res_c[1], st)
        for f, h in zip(res_c[1].get('fails', []), st.get('fails', [])): assert all(f[k] == h[k] for k in h)
        print('ENGINES_AGREE %s' % json.dumps(res_c[1]))
T_TREE = time.time() - T0 - T_PROBE
if os.environ.get('GEN_TREE_ONLY'):              # timing and tree sizes only, nothing written
    print(json.dumps(dict(cid=a.cid, t=t, tree=st)))
    sys.exit(0)
stats = dict(cid=a.cid, t=t, F=a.F, J=a.J, mode=mode, shape=shape, N=N, kg=kg, FG=FG, EG=EG,
             B=B, W=W, tree=st, probe_s=round(T_PROBE, 1), tree_s=round(T_TREE, 1), plant=a.plant)
if mode == 'mono':
    stats.update(ks=ks, Fb=Fb, kp=kp)
else:
    stats.update(shR=shR, We=We, extra=extra,
                 pieces=[dict(d=q['d'], Fb=q['Fb'], B=pn['B']) for q, pn in zip(pieces, pnets)])
if st['fail']:
    stats['status'] = 'FAIL'
    if a.stats: json.dump(stats, open(a.stats, 'w'))
    print(json.dumps(stats))
    sys.exit(2)
if TOP and tree[0] != 'L' and len(YS) == 1:
    tree = ['L', 0, tree]
if a.plant == 'con':                  # a leaf of the top tree is given the wrong constraint
    def holds(u, xx, yy):
        if u == 'P': return leafP(xx)
        if u == 'G': return leafG(yy)
        if u[0] == 'M': return leafM(xx, yy, u[1], u[2])
        return all(holds(u[1 + sd], halve(xx, u[0], sd, False), halve(yy, u[0], sd, True)) for sd in (0, 1))

    def other(u, xx, ys):
        """the first leaf that a wrong constraint does not close (one that closes with both would be no defect)"""
        if u[0] == 'L':
            assert holds(u[2], xx, ys[u[1]])
            for e in range(len(ys)):
                if not holds(u[2], xx, ys[e]): return ['L', e, u[2]], True
            return u, False
        r = list(u)
        for sd in (0, 1):
            r[1 + sd], f = other(u[1 + sd], halve(xx, u[0], sd, False), [halve(q, u[0], sd, True) for q in ys])
            if f: return r, True
        return r, False
    assert len(YS) > 1, 'no ceiling in this chart'
    tree, stats['plant_at'] = other(tree, x, YS)
    assert stats['plant_at'], 'plant not placed'
if a.plant == 'leaf':
    def flip(u):
        if u[0] == 'L': return ['L', u[1], flip(u[2])]
        if isinstance(u, list) and u[0] != 'M': return [u[0], u[1], flip(u[2])]
        return 'G' if u == 'P' else 'P'
    tree = flip(tree)


# ---------------------------------------------------------------- subtree cutting (FastCut)
HS = []


def nleaves(u):
    if u[0] == 'L': return nleaves(u[2])
    return nleaves(u[1]) + nleaves(u[2]) if isinstance(u, list) and u[0] != 'M' else 1


def cutpass(u, xx, yy, root):
    """top-down: every maximal subtree with <= a.cut leaves becomes a hole (holes never nest)."""
    if not (isinstance(u, list) and u[0] != 'M'):
        return u, 1
    nl = nleaves(u)
    if not root and nl <= a.cut:
        if nl < 16:
            return u, nl
        HS.append((u, xx, yy))
        return ['H', len(HS) - 1], 1
    ax = u[0]
    l, _ = cutpass(u[1], halve(xx, ax, 0, False), halve(yy, ax, 0, True), False)
    r, _ = cutpass(u[2], halve(xx, ax, 1, False), halve(yy, ax, 1, True), False)
    return [ax, l, r], 0


def ontop(f, u, xx, ys):
    """apply f(tree, x, y, root) to the leaves of a top tree, each with its own box and constraint net"""
    if u[0] == 'L': return ['L', u[1], f(u[2], xx, ys[u[1]], False)]
    return [u[0]] + [ontop(f, u[1 + sd], halve(xx, u[0], sd, False), [halve(q, u[0], sd, True) for q in ys]) for sd in (0, 1)]


if a.cut > 0 and nleaves(tree) > a.cut:
    if TOP: tree = ontop(lambda *q: cutpass(*q)[0], tree, x, YS)
    else: tree, _ = cutpass(tree, x, y, True)
stats['cuts'] = len(HS)

# second level: the stub's own check (checkCut down to the holes) is split into pieces of <= a.cut2
# nodes, each checked in its own declaration; every hole left outside a piece is passed through.
HS2 = []


def nnodes(u):
    if u[0] == 'L': return nnodes(u[2])
    return 1 + nnodes(u[1]) + nnodes(u[2]) if isinstance(u, list) and u[0] not in ('M', 'H', 'H2') else 0


def cut2(u, xx, yy, root):
    if isinstance(u, list) and u[0] == 'H':
        HS2.append(('hole', u[1], xx, yy))
        return ['H2', len(HS2) - 1]
    if not (isinstance(u, list) and u[0] != 'M'):
        return u
    n = nnodes(u)
    if not root and n <= a.cut2:
        HS2.append(('piece', u, xx, yy))
        return ['H2', len(HS2) - 1]
    ax = u[0]
    return [ax, cut2(u[1], halve(xx, ax, 0, False), halve(yy, ax, 0, True), False),
            cut2(u[2], halve(xx, ax, 1, False), halve(yy, ax, 1, True), False)]


stats['stub_nodes'] = nnodes(tree)
if HS and a.cut2 > 0 and nnodes(tree) > a.cut2_min:
    tree = ontop(cut2, tree, x, YS) if TOP else cut2(tree, x, y, True)
    stats['cut2'] = sum(1 for e in HS2 if e[0] == 'piece')


def flip1(u):
    """flip the first P/G leaf of u that is not inside a hole; returns (tree, flipped)"""
    if u in ('P', 'G'):
        return ('G' if u == 'P' else 'P'), True
    if u[0] == 'L':
        l, f = flip1(u[2])
        return ['L', u[1], l], f
    if isinstance(u, list) and u[0] not in ('M', 'H', 'H2'):
        l, f = flip1(u[1])
        if f:
            return [u[0], l, u[2]], True
        r, f = flip1(u[2])
        return [u[0], u[1], r], f
    return u, False


if a.plant == 'pcleaf':           # a leaf of the first stub piece that has one (checked by its hcut2)
    for j, e in enumerate(HS2):
        if e[0] == 'piece':
            u2, f = flip1(e[1])
            if f:
                HS2[j] = ('piece', u2, e[2], e[3]); stats['plant_at'] = 'pc_%d' % j
                break
if a.plant == 'topleaf':          # a leaf of the top stub (checked by hcut)
    tree, f = flip1(tree)
    stats['plant_at'] = 'top' if f else 'none'


# ---------------------------------------------------------------- Lean emission
def lt(tt):
    if tt == 'P': return '.P'
    if tt == 'G': return '.G'
    if tt[0] == 'L': return '(.leaf %d %s)' % (tt[1], lt(tt[2]))
    if tt[0] == 'M': return '(.M %d %d)' % (tt[1], tt[2])
    if tt[0] in ('H', 'H2'): return '(.M %d 0)' % tt[1]
    return '(.node %d %s %s)' % (tt[0], lt(tt[1]), lt(tt[2]))


def wrap(s, w=98, ind='    '):
    out, line = [], ''
    for tok in s.split(' '):
        if line and len(line) + 1 + len(tok) > w:
            out.append(line); line = ind + tok
        else:
            line = tok if not line else line + ' ' + tok
    out.append(line)
    return '\n'.join(out)


def chunks(v):
    h = '%x' % v
    h = '0' * (-len(h) % 80) + h
    return '  ofChunksTree320 [\n' + ',\n'.join('    0x' + h[i:i + 80] for i in range(0, len(h), 80)) + ']'


PARTS = []
PART_HDR = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import %(imp)s

/-!
# Cut subtrees %(ks)s of a chart (part %(j)d of %(n)d)

Each `hsub` is `check cfg sub hx hy = true` for one hole of the chart's `FastCut` stub; the chart's
module imports the last part and assembles the holes with `check_fill`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace %(ns)s

open PackedBernstein D4Packing.CasePairs.T2a.W19.FastFEx D4Packing.CasePairs.T2a.FastCut

%(body)s
end %(ns)s
'''


def topchk(tr, cfg, xn, hs, stub, term, hchk):
    """the check of a top tree against its holes, with the holes' own checks as hS"""
    return ('set_option maxHeartbeats 0 in\nprivate theorem hS_%s : ∀ p ∈ (%s : List (Tree × ℕ × ℕ)), check %s p.1 p.2.1 p.2.2 = true :=\n  %s\n' % (
                tr, hs, cfg, term) +
            'private theorem %s : checkC %s %s %s %s (cons.map Con.y) = true := by\n  decide +kernel\n' % (hchk, cfg, hs, stub, xn))


def cutlean(tr, cfg, xn, yn, hchk):
    """tree definition(s) and the hchk theorem, cut at HS holes (FastCut.check_fill)."""
    if TOP and not HS:
        return ('private noncomputable def %s : CTree :=\n  %s\n' % (tr, wrap(lt(tree), 98, '    ')),
                topchk(tr, cfg, xn, '[]', tr, 'fun _ h => nomatch h', hchk), tr)
    if not HS:
        d = 'private noncomputable def %s : Tree :=\n  %s\n' % (tr, wrap(lt(tree), 98, '    '))
        h = 'private theorem %s : check %s %s %s %s = true := by\n  decide +kernel\n' % (hchk, cfg, tr, xn, yn)
        return d, h, tr
    D = ['private noncomputable def stub_%s : %s :=\n  %s\n' % (tr, 'CTree' if TOP else 'Tree', wrap(lt(tree), 98, '    '))]
    subs = []
    for k, (u, hx, hy) in enumerate(HS):
        subs.append('noncomputable def hx_%s_%d : ℕ :=\n%s\n' % (tr, k, chunks(hx)) +
                    'noncomputable def hy_%s_%d : ℕ :=\n%s\n' % (tr, k, chunks(hy)) +
                    'noncomputable def sub_%s_%d : Tree :=\n  %s\n' % (tr, k, wrap(lt(u), 98, '    ')))
    groups = [[]]
    for k, txt in enumerate(subs):
        if groups[-1] and sum(len(subs[i]) for i in groups[-1]) + len(txt) > a.part_bytes:
            groups.append([])
        groups[-1].append(k)
    if len(groups) == 1 and not HS2:  # one module: everything private, as before
        q = {k: '' for k in range(len(HS))}
        for k in range(len(HS)):
            D.append(subs[k].replace('noncomputable def', 'private noncomputable def'))
        H0 = ['private theorem hsub_%s_%d : check %s sub_%s_%d hx_%s_%d hy_%s_%d = true := by\n  decide +kernel' % (
            tr, k, cfg, tr, k, tr, k, tr, k) for k in range(len(HS))]
    else:                           # chained part modules <out>_p<j>, each importing the previous
        q, H0 = {}, []
        rel = os.path.relpath(a.out, a.atlas)[:-len('.lean')]
        cl = '⟨%d, %d, %d, %d, %d, %d⟩' % (W, O, B, shape[0], shape[1], shape[2])
        for j, g in enumerate(groups):
            ns = '%s_p%d' % (a.ns, j)
            imp = (rel.replace('/', '.') + '_p%d' % (j - 1)) if j else (
                'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFEx\n'
                'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut')
            body = ['def cfg : Cfg := %s' % cl if j == 0 else 'abbrev cfg : Cfg := %s_p0.cfg' % a.ns]
            for k in g:
                q[k] = ns + '.'
                body.append(subs[k])
                body.append('theorem hsub_%s_%d : check cfg sub_%s_%d hx_%s_%d hy_%s_%d = true := by\n  decide +kernel\n' % (
                    tr, k, tr, k, tr, k, tr, k))
            PARTS.append((rel + '_p%d.lean' % j, rel.replace('/', '.') + '_p%d' % j, PART_HDR % dict(
                imp=imp, j=j, n=len(groups), ks='%d..%d' % (g[0], g[-1]), ns=ns, body='\n'.join(body))))
    if HS2:
        # q0: HS1 and its proof; q1..: the stub pieces, each with checkCut against HS1
        last = PARTS[-1][1]
        q0 = '%s_q0' % a.ns
        hs1 = ', '.join('(%ssub_%s_%d, %shx_%s_%d, %shy_%s_%d)' % (q[k], tr, k, q[k], tr, k, q[k], tr, k)
                        for k in range(len(HS)))
        t1 = 'fun _ h => nomatch h'
        for k in reversed(range(len(HS))):
            t1 = 'List.forall_mem_cons.2 ⟨%shsub_%s_%d,\n    %s⟩' % (q[k], tr, k, t1)
        b0 = ['abbrev cfg : Cfg := %s_p0.cfg' % a.ns,
              'noncomputable def HS1 : List (Tree × ℕ × ℕ) :=\n  [%s]\n' % hs1,
              'set_option maxHeartbeats 0 in\ntheorem hS1 : ∀ p ∈ HS1, check cfg p.1 p.2.1 p.2.2 = true :=\n  %s\n' % t1]
        QS = [(q0, last, b0, 'HS1')]
        pcs = [j for j, e in enumerate(HS2) if e[0] == 'piece']
        ptxt = {}
        for j in pcs:
            _, u, hx, hy = HS2[j]
            ptxt[j] = ('noncomputable def pc_%d : Tree :=\n  %s\n' % (j, wrap(lt(u), 98, '    ')) +
                       'noncomputable def hx2_%d : ℕ :=\n%s\n' % (j, chunks(hx)) +
                       'noncomputable def hy2_%d : ℕ :=\n%s\n' % (j, chunks(hy)) +
                       'theorem hcut2_%d : checkCut cfg %s.HS1 pc_%d hx2_%d hy2_%d = true := by\n  decide +kernel\n' % (
                           j, q0, j, j, j) +
                       'theorem hpc_%d : check cfg (fillT %s.HS1 pc_%d) hx2_%d hy2_%d = true :=\n'
                       '  check_fill %s.hS1 pc_%d hx2_%d hy2_%d hcut2_%d\n' % (j, q0, j, j, j, q0, j, j, j, j))
        g2 = [[]]
        for j in pcs:
            if g2[-1] and sum(len(ptxt[i]) for i in g2[-1]) + len(ptxt[j]) > a.part_bytes:
                g2.append([])
            g2[-1].append(j)
        qn = {}
        for i, g in enumerate(g2):
            if not g:
                continue
            nsq = '%s_q%d' % (a.ns, i + 1)
            for j in g:
                qn[j] = nsq + '.'
            QS.append((nsq, None, ['abbrev cfg : Cfg := %s_p0.cfg' % a.ns] + [ptxt[j] for j in g], '%d..%d' % (g[0], g[-1])))
        rel = os.path.relpath(a.out, a.atlas)[:-len('.lean')]
        prev = last
        for i, (nsq, _, body, ks) in enumerate(QS):
            PARTS.append((rel + '_q%d.lean' % i, rel.replace('/', '.') + '_q%d' % i, PART_HDR % dict(
                imp=prev, j=len(PARTS), n=len(PARTS) + len(QS) - i, ks=ks, ns=nsq, body='\n'.join(body))))
            prev = rel.replace('/', '.') + '_q%d' % i
        ent, prf = [], []
        for j, e in enumerate(HS2):
            if e[0] == 'piece':
                ent.append('(fillT %s.HS1 %spc_%d, %shx2_%d, %shy2_%d)' % (q0, qn[j], j, qn[j], j, qn[j], j))
                prf.append('%shpc_%d' % (qn[j], j))
            else:
                k = e[1]
                ent.append('(%ssub_%s_%d, %shx_%s_%d, %shy_%s_%d)' % (q[k], tr, k, q[k], tr, k, q[k], tr, k))
                prf.append('%shsub_%s_%d' % (q[k], tr, k))
        D.append('private noncomputable def HS_%s : List (Tree × ℕ × ℕ) :=\n  [%s]' % (tr, ', '.join(ent)))
    else:
        D.append('private noncomputable def HS_%s : List (Tree × ℕ × ℕ) :=\n  [%s]' % (
            tr, ', '.join('(%ssub_%s_%d, %shx_%s_%d, %shy_%s_%d)' % (q[k], tr, k, q[k], tr, k, q[k], tr, k)
                          for k in range(len(HS)))))
        prf = ['%shsub_%s_%d' % (q[k], tr, k) for k in range(len(HS))]
    H = ['private theorem hcut_%s : checkCut %s HS_%s stub_%s %s %s = true := by\n  decide +kernel' % (
        tr, cfg, tr, tr, xn, yn)] + H0
    fx = '(fillT HS_%s stub_%s)' % (tr, tr)
    term = 'fun _ h => nomatch h'
    for pr in reversed(prf):
        term = 'List.forall_mem_cons.2 ⟨%s,\n    %s⟩' % (pr, term)
    if TOP:
        return '\n'.join(D), '\n'.join(H0) + '\n' + topchk(tr, cfg, xn, 'HS_%s' % tr, 'stub_%s' % tr, term, hchk), 'stub_%s' % tr
    H.append('set_option maxHeartbeats 0 in\nprivate theorem hS_%s : ∀ p ∈ HS_%s, check %s p.1 p.2.1 p.2.2 = true :=\n  %s' % (
        tr, tr, cfg, term))
    H.append('private theorem %s : check %s %s %s %s = true :=\n  check_fill hS_%s stub_%s %s %s hcut_%s\n' % (
        hchk, cfg, fx, xn, yn, tr, tr, xn, yn, tr))
    return '\n'.join(D), '\n'.join(H), fx


def ilist(l): return '[%s]' % ', '.join(str(v) if v >= 0 else '(%d)' % v for v in l)


c = a.cid
if mode == "pieces":
    ks, Fb, kp = [], 0, 0          # mono template is rendered only for its header and statement
ts = '%s.%s' % ('Tab', t)
vt = '![%s.1, %s.2.1, %s.2.2]' % (ts, ts, ts)
DNS = a.data_ns
G_lean = '[\n' + ',\n'.join('    (%d, %s, %s,\n      %s)' % (cc, ilist(u), ilist(v), wrap(ilist(w), 96, '        '))
                            for cc, u, v, w in Gterms) + ']'
dep = a.deposit
MONO_CUT = cutlean('tr_%s' % c, 'cfg_%s' % c, 'x_%s' % c, 'y_%s' % c, 'hchk_%s' % c) if mode == 'mono' else ('', '', '')
src = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import %(imp)s
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut

/-!
# Monolithic canonical chart `%(c)s` (`F = %(F)s`, `J = %(J)s`) of triple `%(t)s`

Deposit file: `%(dep)s`
sha256: `%(sha)s`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid %(sh)s, %(boxes)d boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace %(ns)s

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.W19.FastFEx
open D4Packing.CasePairs.T2a.W19.FExBridge D4Packing.CasePairs.T2a.FastCut %(pkg)s

section Chart_%(c)s

private def F_%(c)s : Fin 3 → Option Bool := %(Fl)s
private def J_%(c)s : Finset (Fin 3) := %(Jl)s
private def cfg_%(c)s : Cfg := ⟨%(W)d, %(O)d, %(B)d, %(n0)d, %(n1)d, %(n2)d⟩
private def ks_%(c)s : List ℕ := %(ks)s
private noncomputable def x_%(c)s : ℕ :=
%(x)s
private noncomputable def y_%(c)s : ℕ :=
%(y)s
private noncomputable def G_%(c)s : List Term :=
  %(G)s
%(trdefs)s
private theorem hJ_%(c)s : J_%(c)s.card = nfree F_%(c)s := by decide
private theorem hFEx_%(c)s :
    chartFExOK Tab.P Tab.fastTab %(ts)s Tab.%(L)s F_%(c)s J_%(c)s = true := by
  decide +kernel
private theorem hc_%(c)s : cfg_%(c)s.Good := by decide
private theorem hb_%(c)s :
    bindFEx cfg_%(c)s Tab.P 0 (chartFEx Tab.P Tab.fastTab %(ts)s Tab.%(L)s F_%(c)s J_%(c)s)
      ks_%(c)s %(Fb)d %(kp)d x_%(c)s = true := by
  decide +kernel
private theorem hx_%(c)s : okBFast cfg_%(c)s x_%(c)s = true := by decide +kernel
private theorem hy_%(c)s : okBFast cfg_%(c)s y_%(c)s = true := by decide +kernel
private theorem hGOK_%(c)s :
    let vt : Fin 3 → Fin %(cc)d := %(vt)s
    gramTermsOK (fun k => %(DNS)s.ubar (vt k))
      (fun k => Tab.bQ (vt (ends k).1) (vt (ends k).2))
      (wrow (Tab.wQ %(ts)s.1 %(ts)s.2.1) (Tab.wQ %(ts)s.2.1 %(ts)s.1)
        (Tab.wQ %(ts)s.1 %(ts)s.2.2) (Tab.wQ %(ts)s.2.2 %(ts)s.1)
        (Tab.wQ %(ts)s.2.1 %(ts)s.2.2) (Tab.wQ %(ts)s.2.2 %(ts)s.2.1))
      F_%(c)s J_%(c)s %(EG)d G_%(c)s = true := by
  decide +kernel
private theorem hG_%(c)s : Terms.fits cfg_%(c)s G_%(c)s = true := by decide +kernel
private theorem hbG_%(c)s :
    bindUpFast cfg_%(c)s y_%(c)s %(kg)d %(FG)d (Terms.conv cfg_%(c)s G_%(c)s) = true := by
  decide +kernel
%(hchkthm)s
theorem %(c)s :
ChartOK
  ![(%(DNS)s.ubar %(ts)s.1 : ℝ), (%(DNS)s.ubar %(ts)s.2.1 : ℝ),
    (%(DNS)s.ubar %(ts)s.2.2 : ℝ)]
  ![(Tab.bQ %(ts)s.1 %(ts)s.2.1 : ℝ), (Tab.bQ %(ts)s.1 %(ts)s.2.2 : ℝ),
    (Tab.bQ %(ts)s.2.1 %(ts)s.2.2 : ℝ)]
  (triW (Tab.wQ %(ts)s.1 %(ts)s.2.1 : ℝ) (Tab.wQ %(ts)s.2.1 %(ts)s.1 : ℝ)
    (Tab.wQ %(ts)s.1 %(ts)s.2.2 : ℝ) (Tab.wQ %(ts)s.2.2 %(ts)s.1 : ℝ)
    (Tab.wQ %(ts)s.2.1 %(ts)s.2.2 : ℝ) (Tab.wQ %(ts)s.2.2 %(ts)s.2.1 : ℝ))
  (Tab.%(L)s : ℝ) (rowT %(sys)s %(DNS)s.tab.fd %(DNS)s.tab.md %(ts)s)
  %(Fl)s %(Jl)s :=
  chartOK_of_FEx Tab.fastTab %(DNS)s.tab %(DNS)s.ubar Tab.bQ Tab.wQ %(sys)s
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches %(ts)s Tab.%(t)s_mem Tab.%(L)s
    F_%(c)s J_%(c)s hJ_%(c)s Tab.hP (by rfl) (by decide) hFEx_%(c)s hc_%(c)s
    hb_%(c)s hx_%(c)s hy_%(c)s hGOK_%(c)s hG_%(c)s hbG_%(c)s
    %(trexpr)s hchk_%(c)s

end Chart_%(c)s

end %(ns)s
''' % dict(imp=a.tab_import, c=c, F=Fs, J=Jl, t=t, dep=dep, sha=a.sha, sh='x'.join(map(str, shape)),
           boxes=st['boxes'], ns=a.ns, pkg=(a.tab_pkg + ' ' + a.open).strip(), Fl=Flean, Jl=Jlean, W=W, O=O, B=B, n0=shape[0],
           n1=shape[1], n2=shape[2], ks=ilist(ks), x=chunks(x), y=chunks(y), G=G_lean,
           tr=wrap(lt(tree), 98, '    '), ts=ts, L=L, Fb=Fb, kp=kp, vt=vt, DNS=DNS, EG=EG, kg=kg, FG=FG,
           sys=a.sys, cc=a.c, trdefs=MONO_CUT[0], hchkthm=MONO_CUT[1], trexpr=MONO_CUT[2])
if mode == 'pieces':
    hdr = src.split('section Chart_')[0]
    hdr = hdr.replace('Monolithic canonical chart', 'Piece-split canonical chart')
    hdr = hdr.replace('open D4Packing.CasePairs.T2a.W19.FExBridge',
                      'open D4Packing.CasePairs.T2a.W19.FastFExPieces D4Packing.CasePairs.T2a.W19.FExBridge')
    np_ = len(pieces)
    D = []
    D.append('private def F_ch : Fin 3 → Option Bool := %s' % Flean)
    D.append('private def J_ch : Finset (Fin 3) := %s' % Jlean)
    D.append('private def cfg : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (W, O, B, shape[0], shape[1], shape[2]))
    D.append('private def pcs : List FEx := chartFExPieces Tab.P Tab.fastTab %s Tab.%s F_ch J_ch\n' % (ts, L))
    for k, (q, pn) in enumerate(zip(pieces, pnets)):
        D.append('private def cp_%d : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (
            k, pn['W'], pn['O'], pn['B'], q['d'][0] + 1, q['d'][1] + 1, q['d'][2] + 1))
        D.append('private def ks_%d : List ℕ := %s' % (k, ilist(q['ks'])))
        D.append('private noncomputable def x_%d : ℕ :=\n%s' % (k, chunks(pn['x'])))
    D.append('\nprivate noncomputable def ps : List (FEx × Cfg × List ℕ × ℕ × ℕ) :=\n  [\n' +
             ',\n'.join('  (pcs.getD %d (.c 0 []), cp_%d, ks_%d, %d, x_%d)' % (k, k, k, q['Fb'], k)
                        for k, q in enumerate(pieces)) + ']\n')
    D.append('private noncomputable def x_tot : ℕ :=\n%s' % chunks(x))
    D.append('private noncomputable def y_tot : ℕ :=\n%s' % chunks(y))
    D.append('private noncomputable def G_ch : List Term :=\n  %s' % G_lean)
    PC_CUT = cutlean('tr_ch', 'cfg', 'x_tot', 'y_tot', 'hchk')
    D.append(PC_CUT[0])
    D.append('private theorem hJ : J_ch.card = nfree F_ch := by decide')
    D.append('private theorem hFEx :\n    chartFExOK Tab.P Tab.fastTab %s Tab.%s F_ch J_ch = true := by\n'
             '  decide +kernel' % (ts, L))
    D.append('private theorem hc : cfg.Good := by decide')
    D.append('private theorem hps :\n    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab %s Tab.%s F_ch J_ch := by\n'
             '  rfl\n' % (ts, L))
    for k, q in enumerate(pieces):
        D.append('private theorem hp_%d :\n    bindFExScaled cp_%d Tab.P 0 (pcs.getD %d (.c 0 [])) ks_%d %d (0 + %d) %d x_%d\n'
                 '      = true := by\n  decide +kernel' % (k, k, k, k, q['Fb'], extra, shR, k))
    D.append('')
    for k in range(np_):
        D.append('private theorem hqB_%d : okBFast cp_%d x_%d = true := by decide +kernel' % (k, k, k))
    if np_ > 1:
        cases = '  rcases hq with ' + ' | '.join(['rfl'] * np_) + '\n'
        ex_p = ''.join('  · exact hp_%d\n' % k for k in range(np_))
        ex_q = ''.join('  · exact hqB_%d\n' % k for k in range(np_))
    else:
        cases, ex_p, ex_q = '  subst hq\n', '  exact hp_0\n', '  exact hqB_0\n'
    body = '''
private theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + EXTRA) SHR q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
CASESEXP
private theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
CASESEXQ
private theorem helev :
    elevSumOK cfg EXTRA WE x_tot (ps.map fun q => (q.2.1, q.2.2.2.2)) = true := by
  decide +kernel
private theorem hx : okBFast cfg x_tot = true := by decide +kernel
private theorem hy : okBFast cfg y_tot = true := by decide +kernel
private theorem hGOK :
    let vt : Fin 3 → Fin CC := VT
    gramTermsOK (fun k => DNS.ubar (vt k))
      (fun k => Tab.bQ (vt (ends k).1) (vt (ends k).2))
      (wrow (Tab.wQ TS.1 TS.2.1) (Tab.wQ TS.2.1 TS.1)
        (Tab.wQ TS.1 TS.2.2) (Tab.wQ TS.2.2 TS.1)
        (Tab.wQ TS.2.1 TS.2.2) (Tab.wQ TS.2.2 TS.2.1))
      F_ch J_ch EGV G_ch = true := by
  decide +kernel
private theorem hG : Terms.fits cfg G_ch = true := by decide +kernel
private theorem hbG :
    bindUpFast cfg y_tot KGV FGV (Terms.conv cfg G_ch) = true := by
  decide +kernel
HCHKTHM'''
    for k_, v_ in (('CASESEXP', cases + ex_p), ('CASESEXQ', cases + ex_q), ('EXTRA', str(extra)),
                   ('SHR', str(shR)), ('WE', str(We)), ('CC', str(a.c)), ('VT', vt), ('DNS', DNS),
                   ('HCHKTHM', PC_CUT[1]), ('TS', ts), ('EGV', str(EG)), ('KGV', str(kg)), ('FGV', str(FG))):
        body = body.replace(k_, v_)
    D.append(body)
    stmt = src.split('theorem %s :' % c)[1].split(':=\n  chartOK_of_FEx')[0]
    D.append('theorem %s :%s:=' % (c, stmt))
    D.append('''  chartOK_of_FEx_pieces Tab.fastTab %s.tab %s.ubar Tab.bQ Tab.wQ %s
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches %s Tab.%s_mem Tab.%s
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hc ps hps hp hqB helev hx hy hGOK hG hbG
    %s hchk

end %s
''' % (DNS, DNS, a.sys, ts, t, L, PC_CUT[2], a.ns))
    src = hdr + '\n'.join(D)
def between(s, p, q, new):
    """replace the part of s from p up to q (each found once, or q the first after p)"""
    assert s.count(p) == 1, (s.count(p), p)
    i = s.index(p); j = s.index(q, i)
    return s[:i] + new + s[j:]


if TOP:
    # constraint data and one check per constraint in place of the Gram net's; the statement is ChartK
    m = mode == 'mono'
    cf, Fn, Jn = ('cfg_' + c, 'F_' + c, 'J_' + c) if m else ('cfg', 'F_ch', 'J_ch')
    cdat = [('none', EG, Gterms, y, kg, FG)] + [('some %d' % q[0],) + tuple(q[1:]) for q in CEIL]
    D_, H_ = [], []
    for i, (kd, E_, tm, yn, k_, f_) in enumerate(cdat):
        gl_ = '[\n' + ',\n'.join('    (%d, %s, %s,\n      %s)' % (cc, ilist(u), ilist(v), wrap(ilist(w), 96, '        ')) for cc, u, v, w in tm) + ']'
        D_.append('private noncomputable def y_con%d : ℕ :=\n%s' % (i, chunks(yn)))
        D_.append('private noncomputable def con%d : Con where\n  kind := %s\n  E := %d\n  y := y_con%d\n  kg := %d\n  FG := %d\n  G := %s' % (
            i, kd, E_, i, k_, f_, gl_))
        H_.append('private theorem hcon%d :\n    con%d.ok %s (tH %s.ubar %s) (tB Tab.bQ %s) (tW Tab.wQ %s) (tB Tab.kapQ %s) %s %s = true := by\n'
                  '  decide +kernel' % (i, i, cf, DNS, ts, ts, ts, ts, Fn, Jn))
    D_.append('private noncomputable def cons : List Con := [%s]\n' % ', '.join('con%d' % i for i in range(len(cdat))))
    t_ = 'fun _ h => nomatch h'
    for i in reversed(range(len(cdat))): t_ = 'List.forall_mem_cons.2 ⟨hcon%d, %s⟩' % (i, t_)
    H_.append('private theorem hcons : ∀ q ∈ cons,\n    q.ok %s (tH %s.ubar %s) (tB Tab.bQ %s) (tW Tab.wQ %s) (tB Tab.kapQ %s) %s %s = true :=\n  %s\n' % (
        cf, DNS, ts, ts, ts, ts, Fn, Jn, t_))
    trd = MONO_CUT[0] if m else PC_CUT[0]
    src = between(src, 'private noncomputable def %s : ' % ('y_' + c if m else 'y_tot'), trd, '\n'.join(D_) + '\n')
    src = between(src, 'private theorem %s : okBFast' % ('hy_' + c if m else 'hy'), (MONO_CUT[1] if m else PC_CUT[1]), '\n'.join(H_) + '\n')
    src = src[:src.rindex('\ntheorem %s :' % c)] + """
theorem %s {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin %d) ι)
    (hh : ∀ r, S.h r = (%s.ubar r : ℝ)) (hn : ∀ r, ncl S.cls r = (%s.tab.n.getD r 0 : ℝ)) :
    ChartK %s.tab %s.ubar Tab.bQ Tab.wQ Tab.kapQ S %s Tab.%s %s %s :=
""" % (c, a.c, DNS, DNS, DNS, DNS, ts, L, Flean, Jlean)
    args = 'Tab.fastTab %s.tab %s.ubar Tab.bQ Tab.wQ Tab.kapQ S hh hn\n    Tab.fastTab_matches %s Tab.%s_mem Tab.%s %s %s' % (DNS, DNS, ts, t, L, Fn, Jn)
    if m:
        src += """  chartOK_ceil_of_FEx %s hJ_%s
    Tab.hP (by rfl) (by decide) hFEx_%s hc_%s hb_%s hx_%s cons hcons hS_tr_%s %s hchk_%s

end Chart_%s
""" % (args, c, c, c, c, c, c, MONO_CUT[2], c, c)
    else:
        src += """  chartOK_ceil_of_FEx_pieces %s hJ
    Tab.hP (by rfl) (by decide) hFEx hc ps hps hp hqB helev hx cons hcons hS_tr_ch %s hchk
""" % (args, PC_CUT[2])
    src += '\nend %s\n' % a.ns
    o_ = 'open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx\n'
    assert src.count(o_) == 1
    src = src.replace(o_, o_ + 'open D4Packing.CasePairs.T2a.CeilChart\n')
    src = src.replace('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut\n',
                      'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut\n'
                      'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilChart\n', 1)
if PARTS:
    src = src.replace('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut\n',
                      'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut\n'
                      'public import %s\n' % PARTS[-1][1], 1)
    assert PARTS[-1][1] in src
    for prel, pmod, ptxt in PARTS:
        open(os.path.join(a.atlas, prel + ''), 'w').write(ptxt)
    stats['parts'] = len(PARTS)
if a.split_base and '\nprivate theorem hchk :' in src:
    # the kernel keeps gigabytes from the earlier checks, on top of which the last one would run
    i = src.index('\nopen '); j = src.index('\nprivate '); k = src.index('\nprivate theorem hchk :')
    end = '\nend %s\n' % a.ns
    assert src.endswith(end) and i < j < k
    bimp = os.path.relpath(a.out, a.atlas)[:-len('.lean')].replace('/', '.') + '_b0'
    base = src[:k].replace('\nprivate ', '\n') + '\n' + end
    imp = [l for l in src[:i].split('\n') if l.startswith('public import ')]
    src = src[:src.index(imp[0])] + '\n'.join(imp) + '\npublic import ' + bimp + src[src.index(imp[-1]) + len(imp[-1]):j] + '\n' + src[k:]
    open(a.out[:-len('.lean')] + '_b0.lean', 'w').write(base)
    stats['split_base'] = 1
    if TOP and tree[0] != 'L':
        # ... and the last check itself, one chained module <chart>_d<i> per subtree of at most a.split_nodes nodes
        # (CeilSplit.checkC_node puts them together; the halved nets are given as numbers)
        head = src[:src.index('\nprivate theorem hchk :')]; stem = a.out[:-len('.lean')]; smod = bimp[:-len('_b0')]
        assert head.count('public import ' + bimp) == 1
        extra_ = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilSplit\n'
        ds, top_ = [], []

        def nets(i, xx, ys):
            return 'noncomputable def dx_%d : ℕ :=\n%s\n' % (i, chunks(xx)) + ''.join(
                'noncomputable def dy_%d_%d : ℕ :=\n%s\n' % (i, e, chunks(q)) for e, q in enumerate(ys)) + \
                'noncomputable def dys_%d : List ℕ := [%s]\n' % (i, ', '.join('dy_%d_%d' % (i, e) for e in range(len(ys))))

        def split(u, xx, ys, i):
            """the check of subtree number i (0: the root), its children numbered 2 i + 1, 2 i + 2"""
            if i and (u[0] == 'L' or nnodes(u) <= a.split_nodes):
                ds.append(nets(i, xx, ys) + 'noncomputable def dt_%d : CTree :=\n  %s\n' % (i, wrap(lt(u), 98, '    ')) +
                          'theorem hd_%d : checkC cfg HS_tr_ch dt_%d dx_%d dys_%d = true := by\n  decide +kernel\n' % (i, i, i, i))
                return
            for sd in (0, 1): split(u[1 + sd], halve(xx, u[0], sd, False), [halve(q, u[0], sd, True) for q in ys], 2 * i + 1 + sd)
            X, Y = ('dx_%d' % i, 'dys_%d' % i) if i else ('x_tot', '(cons.map Con.y)')
            l_, r_ = 2 * i + 1, 2 * i + 2
            top_.append((nets(i, xx, ys) if i else '') +
                        'noncomputable def dt_%d : CTree := .node %d dt_%d dt_%d\n' % (i, u[0], l_, r_) +
                        'theorem hd_%d : checkC cfg HS_tr_ch dt_%d %s %s = true :=\n' % (i, i, X, Y) +
                        '  checkC_node (xl := dx_%d) (yl := dys_%d) (xr := dx_%d) (yr := dys_%d) (by decide +kernel)\n'
                        '    (by decide +kernel) (by decide +kernel) (by decide +kernel) hd_%d hd_%d\n' % (l_, l_, r_, r_, l_, r_))
        split(tree, x, YS, 0)
        tail = src[src.index('\ntheorem %s ' % c):]
        assert tail.count('hS_tr_ch stub_tr_ch hchk\n') == 1
        prev = bimp
        for i, d in enumerate(ds):
            open('%s_d%d.lean' % (stem, i), 'w').write(head.replace('public import ' + bimp, extra_ + 'public import ' + prev) + '\n' + d + end)
            prev = '%s_d%d' % (smod, i)
        src = head.replace('public import ' + bimp, extra_ + 'public import ' + prev) + '\n' + '\n'.join(top_) + \
            tail.replace('hS_tr_ch stub_tr_ch hchk\n', 'hS_tr_ch dt_0 hd_0\n')
        stats['split_top'] = len(ds)
open(a.out, 'w').write(src)
stats['status'] = 'OK'
stats['bytes'] = len(src)
stats['gen_s'] = round(time.time() - T0, 1)
if a.stats: json.dump(stats, open(a.stats, 'w'))
print(json.dumps(stats))
