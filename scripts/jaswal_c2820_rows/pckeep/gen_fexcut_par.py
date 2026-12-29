"""One cut-chart cell of a Jaswal root(b) file (28-20) -> one Lean module closing it through FastFEx
(FExCut + FExRootB.cutPiecesB). Port of scripts/jaswal_t2a_cut/gen_fexcut.py: same numerics, the pieces
are cutPiecesB (cutPieces ++ rbPieces), and `cell` is stated for every System with S.h = ubar.

usage: gen_fexcut.py DUMP CID OUT.lean --mod MODULE --data DATAMOD --cells CELLMOD --cellns NS
         --cellname NAME --tidx I [--Bp 48] [--Br 32] [--Cm 24] [--plant leaf|field]

DUMP is the output of DumpCell.lean (exact QE pieces + Lean's own shape data per piece). For the cell
CID it computes, with exact integer arithmetic only:
  * per piece j: Bernstein coefficients at Lean's HV degree (evalFEx1), the packed floor net x_j
    (fields O + floor(b * 2^S)), checked later by bindFExScaled at shift (shL + extra, shR);
  * the elevated sum and the root x (elevSumOK); the Gram terms G (E_G * gram, one Term per
    monomial) and the root y (bindUpFast);
  * the engine tree (PackedBernstein.check) by adaptive search on the packed root.
It writes the module text; the kernel re-checks everything (decide +kernel). No number is typed.
PLANT leaf: one leaf of the tree flipped P<->G; field: one field of x_0 raised (both must be refused).
"""
import sys, os, argparse, json
from fractions import Fraction
from math import comb, factorial, lcm
sys.setrecursionlimit(100000)
sys.set_int_max_str_digits(0)

ap = argparse.ArgumentParser()
ap.add_argument('dump'); ap.add_argument('cid'); ap.add_argument('out')
ap.add_argument('--mod', required=True)
ap.add_argument('--data', required=True)       # e.g. F27_20_le
ap.add_argument('--cells', required=True)      # module of the cell table
ap.add_argument('--cellns', required=True)     # its namespace
ap.add_argument('--cellname', required=True)   # the Cell def, e.g. cmmm_j0123_0
ap.add_argument('--chartJ', required=True)     # Lean Finset (Fin 4) literal, e.g. {0, 1, 2}
ap.add_argument('--tidx', type=int, required=True)
ap.add_argument('--chartF', required=True)     # Lean Fin 3 → Option Bool literal
ap.add_argument('--sys', default='')        # unused: `cell` is stated for every System
ap.add_argument('--Bp', type=int, default=48)
ap.add_argument('--Br', type=int, default=32)
ap.add_argument('--Cm', type=int, default=24)
ap.add_argument('--depth', type=int, default=40)
ap.add_argument('--plant', default='')
ap.add_argument('--chunk', type=int, default=500)
ap.add_argument('--maxboxes', type=int, default=40000)  # give up (exit 2) past this many boxes
ap.add_argument('--stats', default='')
ap.add_argument('--wextra', type=int, default=0)  # extra field bits (12-29): room for M leaves with a large den (leafM needs T < 2^(W-1)); Lean's Cfg.Good only asks B + n + 2 <= W
ap.add_argument('--egroup', type=float, default=6e7)  # elevation cost budget per group (n0 n1 n2 F); 0 = one level
args = ap.parse_args()

# ---------------------------------------------------------------- read the dump
P = None
pieces, shapes, X, okline, Ltype = {}, {}, {}, None, None
import gzip
import time
with (gzip.open(args.dump, 'rt') if args.dump.endswith('.gz') else open(args.dump)) as fh:
    for line in fh:
        line = line.rstrip('\n')
        if line.startswith('P\t'):
            P = [int(v) for v in line.split('\t')[1].strip()[1:-1].split(',')]
            continue
        if line.startswith('T\t') or line.startswith('END\t'):
            continue
        c_, kind, idx, body = line.split('\t', 3)
        if c_ != args.cid:
            continue
        if kind == 'OK':
            okline = body
        elif kind == 'shape':
            ks_s, rest = body.split(']', 1)
            ks = [int(v) for v in ks_s.strip()[1:].split(',') if v.strip()]
            d0, d1, d2, Fb, kf, Nn, ln = map(int, rest.split())
            assert Nn == ln == (d0 + 1) * (d1 + 1) * (d2 + 1)
            shapes[int(idx)] = (ks, d0, d1, d2, Fb, kf)
        elif kind == 'bern':
            pieces[int(idx)] = [int(v) for v in body.split(' ')]
        elif kind == 'X':
            X[int(idx)] = body
assert pieces, 'cell %s not in dump' % args.cid
assert okline == 'true', 'fOK fails for %s' % args.cid
npc = len(pieces)


# ---------------------------------------------------------------- QE prefix -> dense polynomial
# polynomial: dict (i,j,l) -> Fraction
def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0:
            del r[k]
    return r


def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2])
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def parse(body):
    toks = body.split(' ')
    pos = [0]

    def go():
        t = toks[pos[0]]
        if t == 'Q':
            n, d = int(toks[pos[0] + 1]), int(toks[pos[0] + 2]); pos[0] += 3
            return {(0, 0, 0): Fraction(n, d)} if n else {}
        if t == 'V':
            i = min(int(toks[pos[0] + 1]), 2); pos[0] += 2
            return {tuple(int(a == i) for a in range(3)): Fraction(1)}
        pos[0] += 1
        a = go(); b = go()
        return padd(a, b) if t == 'A' else pmul(a, b)
    r = go()
    assert pos[0] == len(toks)
    return r


def to_int(poly):
    D = 1
    for v in poly.values():
        D = lcm(D, v.denominator)
    return D, {k: int(v * D) for k, v in poly.items()}


def bern(polyI, dg):
    """n0! n1! n2! * Bernstein coefficients at degree dg of the integer polynomial polyI (dict)."""
    n0, n1, n2 = dg
    for k in polyI:
        assert k[0] <= n0 and k[1] <= n1 and k[2] <= n2, (k, dg)
    # bcoef(n, unit j, i) = i!/(i-j)! (n-j)!  for j <= i
    def B(n):
        return [[(factorial(i) // factorial(i - j)) * factorial(n - j) if j <= i else 0
                 for j in range(n + 1)] for i in range(n + 1)]
    B0, B1, B2 = B(n0), B(n1), B(n2)
    # axis 2
    A = {}
    for (a, b, c), v in polyI.items():
        A.setdefault((a, b), [0] * (n2 + 1))[c] += v
    A2 = {key: [sum(B2[i][j] * row[j] for j in range(i + 1)) for i in range(n2 + 1)] for key, row in A.items()}
    Bm = {}
    for (a, b), row in A2.items():
        Bm.setdefault(a, [[0] * (n2 + 1) for _ in range(n1 + 1)])
        Bm[a][b] = row
    A1 = {}
    for a, mat in Bm.items():
        A1[a] = [[sum(B1[i][j] * mat[j][l] for j in range(i + 1)) for l in range(n2 + 1)] for i in range(n1 + 1)]
    out = [0] * ((n0 + 1) * (n1 + 1) * (n2 + 1))
    for i in range(n0 + 1):
        for a, mat in A1.items():
            if a > i:
                continue
            f = B0[i][a]
            if f == 0:
                continue
            base = i * (n1 + 1) * (n2 + 1)
            for j in range(n1 + 1):
                row = mat[j]
                for l in range(n2 + 1):
                    if row[l]:
                        out[base + j * (n2 + 1) + l] += f * row[l]
    return out


# ---------------------------------------------------------------- pieces: exact Bernstein data
PD = []   # per piece: dict(dg, ks, F, num (list ints), den)
for j in range(npc):
    ks, d0, d1, d2, F, kf = shapes[j]
    dg = (d0, d1, d2)
    num = pieces[j]                  # fac3 * (digit - 2^(F-1)), Lean's own (digsFast, fac3Fast)
    den = kf * factorial(d0) * factorial(d1) * factorial(d2)
    PD.append(dict(dg=dg, ks=ks, F=F, num=num, den=den))

# root shape: max piece sizes, and at least the Gram's degrees
gx = [parse(X[e]) for e in range(3)]
one = {(0, 0, 0): Fraction(1)}
gram = padd(padd(one, pmul({(0, 0, 0): Fraction(2)}, pmul(gx[0], pmul(gx[1], gx[2])))),
            pmul({(0, 0, 0): Fraction(-1)}, padd(pmul(gx[0], gx[0]), padd(pmul(gx[1], gx[1]), pmul(gx[2], gx[2])))))
EG, gI = to_int(gram)
shape = [max(p['dg'][a] for p in PD) + 1 for a in range(3)]
for k in gI:
    for a in range(3):
        shape[a] = max(shape[a], k[a] + 1)
assert max(shape) <= 64
dgR = tuple(s - 1 for s in shape)
N = shape[0] * shape[1] * shape[2]

# ---------------------------------------------------------------- scales
Bp, Br = args.Bp, args.Br
# piece scale S (fields = floor(b * 2^S)), chosen so every |b| * 2^S < 2^(Bp-1)
mx = max(Fraction(max(abs(v) for v in p['num']), p['den']) for p in PD)
S = 0
while mx * Fraction(2) ** S >= 2 ** (Bp - 1):
    S -= 1
while mx * Fraction(2) ** (S + 1) < 2 ** (Bp - 1):
    S += 1


def floor_scaled(nv, den, s):
    return (nv << s) // den if s >= 0 else nv // (den << (-s))


OP = 1 << Bp
xs = []   # packed piece nets and their cfgs
for p in PD:
    fl = [floor_scaled(v, p['den'], S) for v in p['num']]
    assert all(-OP <= v <= OP for v in fl)
    p['fields'] = [v + OP for v in fl]

# elevation to the root degree: e(k) = sum_q sum_j field_q(j) prod C(dq,j) C(n-dq, k-j)
def elev_sum(PL):
    n0, n1, n2 = dgR
    E = [0] * N
    for p in PL:
        q0, q1, q2 = p['dg']
        fld = p['fields']
        e0, e1, e2 = n0 - q0, n1 - q1, n2 - q2
        # separable: elevate along each axis with C(dq,j) C(e,k-j)
        arr = [[[fld[(a * (q1 + 1) + b) * (q2 + 1) + c] * comb(q0, a) * comb(q1, b) * comb(q2, c)
                 for c in range(q2 + 1)] for b in range(q1 + 1)] for a in range(q0 + 1)]
        # axis 2
        arr = [[[sum(row[c] * comb(e2, k - c) for c in range(max(0, k - e2), min(q2, k) + 1))
                 for k in range(n2 + 1)] for row in mat] for mat in arr]
        # axis 1
        arr = [[[sum(mat[b][l] * comb(e1, k - b) for b in range(max(0, k - e1), min(q1, k) + 1))
                 for l in range(n2 + 1)] for k in range(n1 + 1)] for mat in arr]
        # axis 0
        for k in range(n0 + 1):
            for j in range(n1 + 1):
                for l in range(n2 + 1):
                    s = 0
                    for a in range(max(0, k - e0), min(q0, k) + 1):
                        s += arr[a][j][l] * comb(e0, k - a)
                    E[(k * (n1 + 1) + j) * (n2 + 1) + l] += s
    return E


bm = [comb(dgR[0], k0) * comb(dgR[1], k1) * comb(dgR[2], k2)
      for k0 in range(shape[0]) for k1 in range(shape[1]) for k2 in range(shape[2])]
OR = 1 << Br
# contiguous groups of pieces for a two-level elevation (each group one kernel check)
pcost = [(p['dg'][0] + 1) * (p['dg'][1] + 1) * (p['dg'][2] + 1) * p['F'] for p in PD]
GR = []
if args.egroup and sum(pcost) > args.egroup:
    cur, cc = [], 0
    for j in range(npc):
        if cur and cc + pcost[j] > args.egroup:
            GR.append(cur); cur, cc = [], 0
        cur.append(j); cc += pcost[j]
    GR.append(cur)
def netof(js):
    E = elev_sum([PD[j] for j in js])
    return [E[m] - OP * len(js) * bm[m] for m in range(N)]   # = bm * (elevated sum of decoded nets)
net = netof(range(npc))
gnet = [netof(g) for g in GR]
# extra: root (and group) fields floor(net / (bm 2^extra)) within 2^(Br-1)
extra = 0
while max(abs(nt[m]) // bm[m] for nt in [net] + gnet for m in range(N)) >= (1 << (extra + Br - 1)):
    extra += 1
if GR:
    xgrp = [[OR + (nt[m] // (bm[m] << extra)) for m in range(N)] for nt in gnet]
    assert all(0 <= v <= 2 * OR for xg in xgrp for v in xg)
    xroot = [OR + sum(xg[m] - OR for xg in xgrp) for m in range(N)]
    Weg = [(sum(1 << (Bp + 1) for _ in g) << sum(dgR)).bit_length() + 1 for g in GR]
    Wout = (sum(1 << (Br + 1) for _ in GR) << sum(dgR)).bit_length() + 1
else:
    xroot = [OR + (net[m] // (bm[m] << extra)) for m in range(N)]
assert all(0 <= v <= 2 * OR for v in xroot)
# shL/shR: pieces were scaled by 2^S = 2^(shL + extra - shR)
if S - extra <= 0:
    shL, shR = 0, extra - S
else:
    shL, shR = S - extra, 0
We = (sum(1 << (Bp + 1) for _ in PD) << sum(dgR)).bit_length() + 1

# ---------------------------------------------------------------- engine (PackedBernstein model)
def rep(n, w):
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)


class Eng:
    def __init__(self, shape, B, W):
        self.shape, self.B, self.W = shape, B, W
        self.N = shape[0] * shape[1] * shape[2]
        self.O = 1 << B
        self.R = rep(self.N, W)
        self.guard = self.R << (W - 1)

    def pack(self, vals):
        x = 0
        for i, v in enumerate(vals):
            assert 0 <= v <= 2 * self.O
            x |= v << (self.W * i)
        return x

    def unpack(self, x):
        W, N = self.W, self.N
        b = format(x, 'b').zfill(W * N)
        L = len(b)
        assert L == W * N, (L, W * N)
        return [int(b[L - W * (i + 1):L - W * i], 2) for i in range(N)]

    def stride(self, a):
        return self.shape[1] * self.shape[2] if a == 0 else (self.shape[2] if a == 1 else 1)

    def mask(self, a, j, k):
        key = (a, j, k)
        if not hasattr(self, '_mc'):
            self._mc = {}
        if key not in self._mc:
            self._mc[key] = self._mask(a, j, k)
        return self._mc[key]

    def _mask(self, a, j, k):
        st, n = self.stride(a), self.shape[a]
        return rep(self.N // (n * st), self.W * n * st) * ((rep(st, self.W) * ((1 << (self.W - k)) - 1)) << (self.W * st * j))

    def halve(self, x, a, side, up):
        st = self.stride(a)
        d = self.shape[a] - 1
        qs = [x]
        for _ in range(d):
            qs.append(qs[-1] + (qs[-1] >> (self.W * st)))
        out = 0
        if side == 0:
            for j in range(d + 1):
                q = qs[j]
                part = ((q + self.R * ((1 << j) - 1) if up else q) >> j) & self.mask(a, 0, j)
                out += part << (self.W * st * j)
        else:
            for j in range(d + 1):
                k = d - j
                q = qs[k]
                part = ((q + self.R * ((1 << k) - 1) if up else q) >> k) & self.mask(a, j, k)
                out += part
        return out

    def leafP(self, x):
        return ((x + self.R * ((1 << (self.W - 1)) - self.O)) & self.guard) == self.guard

    def leafG(self, y):
        return ((y + self.R * ((1 << (self.W - 1)) - self.O)) & self.guard) == 0

    def leafM(self, x, y, num, den):
        K = 1 << (self.B + 2)
        T = den * self.O + num * (K - self.O)
        if not (0 < den and T < (1 << (self.W - 1))):
            return False
        return ((den * x + num * (self.R * K - y) + self.R * ((1 << (self.W - 1)) - T)) & self.guard) == self.guard


WR = Br + max(shape) + 2 + args.wextra
EN = Eng(shape, Br, WR)
x_tot = EN.pack(xroot)

# Gram terms: one Term per monomial of EG * gram
terms = [(c, k) for k, c in sorted(gI.items())]


def unit(a):
    return [0] * a + [1]


def bvecU(n, a):
    return [(factorial(i) // factorial(i - a)) * factorial(n - a) if a <= i else 0 for i in range(n + 1)]


conv = [(c, bvecU(dgR[0], k[0]), bvecU(dgR[1], k[1]), bvecU(dgR[2], k[2])) for c, k in terms]
grt = [0] * N
for c, u, v, w in conv:
    for i in range(shape[0]):
        if u[i] == 0:
            continue
        for j in range(shape[1]):
            if v[j] == 0:
                continue
            cuv = c * u[i] * v[j]
            base = (i * shape[1] + j) * shape[2]
            for l in range(shape[2]):
                if w[l]:
                    grt[base + l] += cuv * w[l]
kg = max(max(abs(v) for v in grt).bit_length() - (Br - 1), 0)
yroot = [OR + (-((-v) >> kg)) for v in grt]
assert all(0 <= v <= 2 * OR for v in yroot)
y_tot = EN.pack(yroot)
gbnd = sum(abs(c) * max(map(abs, u)) * max(map(abs, v)) * max(map(abs, w)) for c, u, v, w in conv)
FG = gbnd.bit_length() + 2


def simplest(lo, hi):
    if lo.denominator == 1 or int(lo) < lo and int(lo) + 1 <= hi:
        return Fraction(int(lo) if lo.denominator == 1 else int(lo) + 1)
    n = int(lo)
    if n + 1 <= hi:
        return Fraction(n + 1)
    r = simplest(1 / (hi - n), 1 / (lo - n))
    return n + 1 / r


def multiplier(p, g):
    lo, hi = Fraction(0), None
    for a, b in zip(p, g):
        if b > 0:
            if a < 0:
                return None
            hi = Fraction(a, b) if hi is None else min(hi, Fraction(a, b))
        elif b < 0:
            if a < 0:
                lo = max(lo, Fraction(a, b))
        elif a < 0:
            return None
    if hi is not None and lo > hi:
        return None
    return simplest(lo, hi if hi is not None else lo + 1)


live = [a for a in range(3) if shape[a] > 1]
stats = dict(boxes=0, P=0, G=0, M=0, fail=0, maxdepth=0)


def leaf(xx, yy):
    if EN.leafP(xx):
        return 'P'
    if EN.leafG(yy):
        return 'G'
    m = multiplier([v - EN.O for v in EN.unpack(xx)], [v - EN.O for v in EN.unpack(yy)])
    if m is not None and max(m.numerator, m.denominator).bit_length() <= args.Cm and \
            EN.leafM(xx, yy, m.numerator, m.denominator):
        return ['M', m.numerator, m.denominator]
    return None


AXIS = os.environ.get('R2820_AXIS', 'spread')


def pick_axis(xx, depth):
    """Split axis of a box: `cycle` (round robin over live axes, as c2720), or `spread`: the live axis along
    which the root's net changes most between neighbours (any axis is sound: the tree records it)."""
    if AXIS == 'cycle' or len(live) == 1:
        return live[depth % len(live)]
    v = EN.unpack(xx)
    n0, n1, n2 = shape
    best, ba = -1, live[0]
    for a in live:
        st = EN.stride(a)
        m = 0
        for i in range(len(v)):
            idx = (i // (n1 * n2), (i // n2) % n1, i % n2)[a]
            if idx + 1 < shape[a]:
                d = abs(v[i + st] - v[i])
                if d > m: m = d
        if m > best:
            best, ba = m, a
    return ba


def search(xx, yy, depth):
    stats['boxes'] += 1
    stats['maxdepth'] = max(stats['maxdepth'], depth)
    lf = leaf(xx, yy)
    if lf is not None:
        stats[lf if isinstance(lf, str) else 'M'] += 1
        return lf
    if depth >= args.depth or stats['boxes'] > args.maxboxes:
        stats['fail'] += 1
        return 'F'
    a = pick_axis(xx, depth)
    return [a] + [search(EN.halve(xx, a, s_, False), EN.halve(yy, a, s_, True), depth + 1) for s_ in (0, 1)]


PAR = int(os.environ.get('GEN_PAR', '1'))
if PAR > 1:
    # Parallel search (12-28): the top GEN_PAR_DEPTH levels are walked here exactly as search() would (same leaf
    # tests, same pick_axis), each open box at that depth is searched by search() in a worker, and the subtrees are
    # put back in place. Successful output is identical to GEN_PAR=1 (search is deterministic). Only the box cap
    # differs: --maxboxes bounds each subtree here, not the whole search.
    import multiprocessing as mp
    # split depth: GEN_PAR_DEPTH fixes it; else adaptive (12-28): the smallest depth at which at least GEN_PAR_SUBS
    # (default 16*N) boxes are still open, capped at GEN_PAR_MAXD (40). Subtrees are handed out one at a time,
    # longest-first is unknown, so in tree order with chunksize 1 (a free worker takes the next).
    PD_ = int(os.environ.get('GEN_PAR_DEPTH', '0'))

    def _sub(path):
        xx, yy = x_tot, y_tot
        for a, s_ in path:
            xx, yy = EN.halve(xx, a, s_, False), EN.halve(yy, a, s_, True)
        for k in stats:
            stats[k] = 0
        t = search(xx, yy, len(path))
        return t, dict(stats)

    def top(xx, yy, depth, path, out):
        stats['boxes'] += 1
        stats['maxdepth'] = max(stats['maxdepth'], depth)
        lf = leaf(xx, yy)
        if lf is not None:
            stats[lf if isinstance(lf, str) else 'M'] += 1
            return lf
        if depth >= args.depth:
            stats['fail'] += 1
            return 'F'
        if depth == PD_:
            stats['boxes'] -= 1   # counted again by the worker's search()
            out.append(tuple(path))
            return ('SUB', len(out) - 1)
        a = pick_axis(xx, depth)
        return [a] + [top(EN.halve(xx, a, s_, False), EN.halve(yy, a, s_, True), depth + 1, path + [(a, s_)], out)
                      for s_ in (0, 1)]

    def walk(d):
        global PD_
        PD_ = d
        for k in stats:
            stats[k] = 0
        out = []
        return top(x_tot, y_tot, 0, [], out), out
    if PD_ > 0:
        skel, subs = walk(PD_)
    else:
        want = int(os.environ.get('GEN_PAR_SUBS', str(16 * PAR))); maxd = int(os.environ.get('GEN_PAR_MAXD', '40'))
        d = 1
        skel, subs = walk(d)
        while subs and len(subs) < want and d < min(maxd, args.depth - 1):
            d += 1
            skel, subs = walk(d)
    base = dict(stats)
    # Per-subtree report + checkpoint (12-29). GEN_PAR_CKPT=<dir>: each finished subtree is written there as
    # <i>.json {path, tree, stats}; a rerun reuses a saved subtree only if its path (carried in the file) equals the
    # path now at that index and it had fail == 0, so a restart loses at most the subtrees in flight, and a rerun with
    # a bigger --maxboxes redoes only the subtrees that hit the cap. One stderr line per subtree: SUB i path boxes fail.
    CK = os.environ.get('GEN_PAR_CKPT', '')
    res = [None] * len(subs)
    if CK:
        os.makedirs(CK, exist_ok=True)
        for i, pth in enumerate(subs):
            f_ = os.path.join(CK, '%d.json' % i)
            if os.path.exists(f_):
                try:
                    r_ = json.load(open(f_))
                except ValueError:
                    continue
                if [tuple(q) for q in r_['path']] == list(pth) and r_['stats']['fail'] == 0:
                    res[i] = (r_['tree'], r_['stats'])
        print('GEN_PAR_CKPT reused', sum(r is not None for r in res), 'of', len(subs), file=sys.stderr)

    def _subi(i):
        t0_ = time.time()
        t, st_ = _sub(subs[i])
        return i, t, st_, time.time() - t0_
    todo = [i for i in range(len(subs)) if res[i] is None]
    with mp.get_context('fork').Pool(PAR) as pool:
        for i, t, st_, sec in pool.imap_unordered(_subi, todo, chunksize=1):
            res[i] = (t, st_)
            print('SUB', i, ''.join('%d%d' % q for q in subs[i]), 'boxes', st_['boxes'], 'fail', st_['fail'],
                  'maxdepth', st_['maxdepth'], 'sec', round(sec), file=sys.stderr, flush=True)
            if CK:
                tmp = os.path.join(CK, '%d.json.tmp' % i)
                json.dump(dict(path=subs[i], tree=t, stats=st_), open(tmp, 'w'))
                os.replace(tmp, os.path.join(CK, '%d.json' % i))
    for k in stats:
        stats[k] = max([base[k]] + [r[1][k] for r in res]) if k == 'maxdepth' else base[k] + sum(r[1][k] for r in res)

    def fill(u):
        if isinstance(u, tuple) and u[0] == 'SUB':
            return res[u[1]][0]
        if isinstance(u, list) and u[0] != 'M':
            return [u[0], fill(u[1]), fill(u[2])]
        return u
    tree = fill(skel)
    print('GEN_PAR', PAR, 'depth', PD_, 'subtrees', len(subs), file=sys.stderr)
else:
    tree = search(x_tot, y_tot, 0)
info = dict(cid=args.cid, shape=shape, pieces=[dict(dg=p['dg'], F=p['F']) for p in PD], S=S, extra=extra,
            shL=shL, shR=shR, We=We, kg=kg, FG=FG, EG=EG, groups=GR, stats=stats)
print(json.dumps(info))
if args.stats:
    json.dump(info, open(args.stats, 'w'))
if stats['fail']:
    sys.exit(2)

if args.plant == 'leaf':
    def flip(u):
        if isinstance(u, list) and u[0] != 'M':
            return [u[0], u[1], flip(u[2])]
        return 'G' if u == 'P' else 'P'
    tree = flip(tree)
if args.plant == 'field':
    PD[0]['fields'][len(PD[0]['fields']) // 2] += 1


# ---------------------------------------------------------------- Lean emission
def chunks320(v):
    if v == 0:
        return '0'
    cs = []
    while v:
        cs.append(v & ((1 << 320) - 1)); v >>= 320
    cs.reverse()
    return 'ofChunksTree320 [\n    ' + ',\n    '.join('0x%x' % c for c in cs) + ']'


def packP(p):
    W = Bp + 2
    x = 0
    for i, v in enumerate(p['fields']):
        assert 0 <= v <= 2 * OP
        x |= v << (W * i)
    return x


def tlean(t, ind=0):
    if t == 'P':
        return '.P'
    if t == 'G':
        return '.G'
    if t[0] == 'M':
        return '(.M %d %d)' % (t[1], t[2])
    return '(.node %d %s %s)' % (t[0], tlean(t[1]), tlean(t[2]))


def wrap(s, w=96, ind='    '):
    out, line = [], ''
    for tok in s.split(' '):
        if line and len(line) + 1 + len(tok) > w:
            out.append(line); line = ind + tok
        else:
            line = tok if not line else line + ' ' + tok
    out.append(line)
    return '\n'.join(out)


def memchain(nm, n):
    """`∀ q ∈ [a_0, ..., a_{n-1}], P q` from the n facts nm_j, as one term (no case split)."""
    t = 'List.forall_mem_nil _'
    for j in reversed(range(n)):
        t = 'List.forall_mem_cons.2 ⟨%s_%d, %s⟩' % (nm, j, t)
    return wrap(t, 96, '    ')


def term_lean(c, k):
    def il(l):
        return '[' + ', '.join(('(%d)' % v) if v < 0 else str(v) for v in l) + ']'
    return '(%s, %s, %s, %s)' % (('(%d)' % c) if c < 0 else str(c), il(unit(k[0])), il(unit(k[1])), il(unit(k[2])))


TabNS = 'D4Packing.CasePairs.Ordinary.' + args.data
CellsNS = 'D4Packing.CasePairs.RootB.Cells.' + args.data
L = []
L.append('''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import %s.CutTab
public import %s

/-!
# Cut cell `%s` of `%s`

Generated by `scripts/jaswal_rootb_cut/gen_fexcut.py` (no number typed): the pieces of `L - rowTB`
(`cutPiecesB`) on the cell, each bound
at its own degree grid, elevated into the root, and the engine's tree.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace %s

open PackedBernstein PackedBernstein.Hom D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2a.FExCut D4Packing.CasePairs.RootB.FExRootB %s %s
''' % (args.mod.rsplit('.', 1)[0], args.cells, args.cid, args.data, args.mod.replace('MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.', 'D4Packing.CasePairs.'), TabNS, CellsNS))
L.append('private def cl : Cell := %s.%s' % (args.cellns, args.cellname))
L.append('private def Jc : Finset (Fin 4) := %s' % args.chartJ)
L.append('private def tt : Fin 2 × Fin 2 × Fin 2 := %s.tab.ts.getD %d (0, 0, 0)' % (TabNS, args.tidx))
L.append('private def Fc : Fin 3 → Option Bool := %s' % args.chartF)
L.append('private def pcs : List FEx := CutTab.fpieces tt Fc Jc cl')
L.append('private def cfg : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (WR, OR, Br, shape[0], shape[1], shape[2]))
for j, p in enumerate(PD):
    n = [d + 1 for d in p['dg']]
    L.append('')
    L.append('private def cp_%d : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (j, Bp + 2, OP, Bp, n[0], n[1], n[2]))
    L.append('private def ks_%d : List ℕ := [%s]' % (j, ', '.join(map(str, p['ks']))))
    L.append('private def x_%d : ℕ :=\n  %s' % (j, chunks320(packP(p))))
L.append('')
L.append('private def ps : List (FEx × Cfg × List ℕ × ℕ × ℕ) :=')
L.append('  [' + ',\n   '.join('(pcs.getD %d (.c 0 []), cp_%d, ks_%d, %d, x_%d)' % (j, j, j, PD[j]['F'], j)
                           for j in range(npc)) + ']')
if GR:
    for i, g in enumerate(GR):
        L.append('private def xg_%d : ℕ :=\n  %s' % (i, chunks320(EN.pack(xgrp[i]))))
        L.append('private def qg_%d : List (Cfg × ℕ) := [%s]' % (i, ', '.join('(cp_%d, x_%d)' % (j, j) for j in g)))
    L.append('private def gs : List (ℕ × ℕ × List (Cfg × ℕ)) :=\n  [' +
             ',\n   '.join('(%d, xg_%d, qg_%d)' % (Weg[i], i, i) for i in range(len(GR))) + ']')
L.append('private def x_tot : ℕ :=\n  %s' % chunks320(x_tot))
L.append('private def y_tot : ℕ :=\n  %s' % chunks320(y_tot))
L.append('private def G_ch : List Term :=\n  [' + ',\n   '.join(term_lean(c, k) for c, k in terms) + ']')
# split the tree check into kernel-sized pieces: subtree t_p on data x_p, y_p (halves of the parent)
def nboxes(t):
    return 1 + nboxes(t[1]) + nboxes(t[2]) if isinstance(t, list) and t[0] != 'M' else 1
SPL = []          # (path, tree, parent path or None, side, axis of parent)
def split(t, path, parent, side, ax):
    internal = isinstance(t, list) and t[0] != 'M' and nboxes(t) > args.chunk
    SPL.append((path, t, parent, side, ax, internal))
    if internal:
        split(t[1], path + 'L', path, 0, t[0]); split(t[2], path + 'R', path, 1, t[0])
split(tree, 'r', None, 0, 0)
L.append('private def x_r : ℕ := x_tot')
L.append('private def y_r : ℕ := y_tot')
for path, t, parent, side, ax, internal in SPL:
    if parent is not None:
        L.append('private def x_%s : ℕ := halve cfg %d %d false x_%s' % (path, ax, side, parent))
        L.append('private def y_%s : ℕ := halve cfg %d %d true y_%s' % (path, ax, side, parent))
for path, t, parent, side, ax, internal in reversed(SPL):
    if internal:
        L.append('private def t_%s : Tree := .node %d t_%sL t_%sR' % (path, t[0], path, path))
    else:
        L.append('private def t_%s : Tree :=\n  %s' % (path, wrap(tlean(t))))
L.append('private def tr_ch : Tree := t_r')
L.append('')
L.append('private theorem hOK : chartFExOK CutTab.P fastTab tt (CutTab.L tt) Fc ∅ = true := by\n  decide +kernel')
L.append('private theorem hcut : cutOK CutTab.P ubar tt Fc (CutTab.bq tt) (CutTab.wq tt) Jc cl = true := by\n  decide +kernel')
L.append('private theorem hrb : rbOK CutTab.rb tab.n tt = true := by\n  decide +kernel')
L.append('private theorem ht : tt ∈ tab.ts := by decide')
L.append('private theorem hg3 : (CutTab.cpieces tt Fc Jc cl).all FExBridge.g3ok = true := by\n  decide +kernel')
L.append('private theorem hc : cfg.Good := by decide')
L.append('private theorem hps : ps.map Prod.fst = CutTab.fpieces tt Fc Jc cl := by\n  decide +kernel')
for j, p in enumerate(PD):
    L.append('private theorem hp_%d :\n    bindFExScaled cp_%d CutTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d\n      (%d + %d) %d x_%d = true := by\n  decide +kernel'
             % (j, j, j, j, p['F'], shL, extra, shR, j))
    L.append('private theorem hqB_%d : okBFast cp_%d x_%d = true := by decide +kernel' % (j, j, j))
CL = []
for path, t, parent, side, ax, internal in reversed(SPL):
    if internal:
        CL.append('private theorem hchk_%s : check cfg t_%s x_%s y_%s = true :=\n  check_node_of (c := cfg) (a := %d) (l := t_%sL) (r := t_%sR) hchk_%sL hchk_%sR'
                  % (path, path, path, path, t[0], path, path, path, path))
    else:
        CL.append('private theorem hchk_%s : check cfg t_%s x_%s y_%s = true := by decide +kernel' % (path, path, path, path))
CL.append('private theorem hchk : check cfg tr_ch x_tot y_tot = true := hchk_r')
CHK = '\n'.join(CL)
alts = ' | '.join(['rfl'] * npc)
L.append('''
private theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 CutTab.P 2 q.1 q.2.2.1 q.2.2.2.1 (%d + %d) %d q.2.2.2.2 = true := by
  dsimp only [ps]; with_reducible exact (
  %s)

private theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  dsimp only [ps]; with_reducible exact (
  %s)
''' % (shL, extra, shR, memchain('hp', npc), memchain('hqB', npc)))
if GR:
    ga = ' | '.join(['rfl'] * len(GR))
    for i in range(len(GR)):
        L.append('private theorem hgel_%d : elevSumOK cfg %d %d xg_%d qg_%d = true := by\n  decide +kernel'
                 % (i, extra, Weg[i], i, i))
        L.append('private theorem hgx_%d : okBFast cfg xg_%d = true := by decide +kernel' % (i, i))
    qgs = ', '.join('qg_%d' % i for i in range(len(GR)))
    # simp only / reducible chains (ported back from the ladder kit 6d8470963): main module 127 s -> 9 s there
    # (the unusedSimpArgs linter is off in the header: a `set_option .. in` prefix here was split off by
    # split_cell.py onto the previous declaration, and dangled before `end` in a one-check module)
    L.append('''private theorem hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2) := by
  simp only [gs, ps, %s, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
private theorem hgel : ∀ g ∈ gs, elevSumOK cfg %d g.1 g.2.1 g.2.2 = true := by
  dsimp only [gs]; with_reducible exact (
  %s)
private theorem hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true := by
  dsimp only [gs]; with_reducible exact (
  %s)
private theorem helev : elevSumOK cfg 0 %d x_tot (gs.map fun g => (cfg, g.2.1)) = true := by
  decide +kernel''' % (qgs, extra, memchain('hgel', len(GR)), memchain('hgx', len(GR)), Wout))
    HEL = ''
    CELLTHM, ELEVARGS = 'cellOK_of_cutPiecesB_groups', 'gs hgs hgel hgx helev'
else:
    HEL = '''private theorem helev :
    elevSumOK cfg %d %d x_tot (ps.map fun q => (q.2.1, q.2.2.2.2)) = true := by
  decide +kernel
''' % (extra, We)
    CELLTHM, ELEVARGS = 'cellOK_of_cutPiecesB', 'helev'
L.append(HEL + '''private theorem hx : okBFast cfg x_tot = true := by decide +kernel
private theorem hy : okBFast cfg y_tot = true := by decide +kernel
private theorem hGOK : gramTermsOKC (CutTab.bq tt) (CutTab.wq tt) Jc cl %d G_ch = true := by
  decide +kernel
private theorem hG : Terms.fits cfg G_ch = true := by decide +kernel
private theorem hbG : bindUpFast cfg y_tot %d %d (Terms.conv cfg G_ch) = true := by
  decide +kernel
%s

/-- The cell: on it, `rowTB ≤ L` for every system with the file's `ū` and class counts. -/
theorem cell {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin 2) ι)
    (hh : ∀ r, S.h r = (ubar r : ℝ)) (hn : ∀ r, ncl S.cls r = (tab.n.getD r 0 : ℝ)) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl e).ev z) →
        rowTB S ⟨tab.fd, CutTab.rb⟩ tab.md tt ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 0).ev z)
          ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 1).ev z)
          ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z)
          (cl.u2.ev z) ≤ CutTab.L tt :=
  %s CutTab.hP CutTab.hi2 CutTab.hilen fastTab tab CutTab.rb CutTab.hsym ubar bQ wQ S%s hh hn
    fastTab_matches tt ht (CutTab.L tt) Fc (CutTab.bq tt) (CutTab.wq tt) Jc cl hOK hrb hcut CutTab.splits hg3
    hc ps hps
    hp hqB %s hx hy hGOK hG hbG tr_ch hchk

end %s
''' % (EG, kg, FG, CHK, CELLTHM, '', ELEVARGS, args.mod.replace('MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.', 'D4Packing.CasePairs.')))
open(args.out, 'w').write('\n'.join(L))
