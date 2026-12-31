"""One cell of a floored or bent piece's cell table (T2f G4b) -> one Lean module bounding the triple
row on it through FastFEx (`CellCharts.cellOK_of_cutPiecesK` / `K1`).

usage: gen_cellfex.py DUMP CID OUT.lean --mod MODULE --slice S2275 --cells CELLMOD --cellns NS
         --tname t011 [--Bp 48] [--Br 32] [--Cm 24] [--plant leaf|field|xtot] (--eval plants: gate_piece.sh edits the evalNat% terms)

DUMP is the output of DumpCells.lean (cell CID = e<entry>_c<cell>). The numerics are those of
scripts/jaswal_t2a_cut/gen_fexcut.py (copied verbatim, exact integers only); only the emission differs:
the cell and its caps come from the cell table, the pieces are CellTab.kpieces (cut pieces, then the
product transfers). PLANT leaf / field as in gen_fexcut.py (both must be refused by the kernel).
"""

import sys, argparse, json
from fractions import Fraction
from math import comb, factorial, lcm
sys.setrecursionlimit(100000)
sys.set_int_max_str_digits(0)

ap = argparse.ArgumentParser()
ap.add_argument('dump'); ap.add_argument('cid'); ap.add_argument('out')
ap.add_argument('--mod', required=True)        # module of this file
ap.add_argument('--slice', required=True)      # e.g. S2275
ap.add_argument('--cells', default='')      # module of the piece's cell table
ap.add_argument('--cellns', default='')     # its namespace
ap.add_argument('--tname', required=True)      # triple def in <slice>.Tab, e.g. t011
ap.add_argument('--Bp', type=int, default=48)
ap.add_argument('--Br', type=int, default=32)
ap.add_argument('--Cm', type=int, default=24)
ap.add_argument('--wextra', type=int, default=0)  # extra packed-word bits for M-leaf multipliers (Cfg.Good only needs B + n_i + 2 <= W); near-zero corner cells need 32 with --Cm 32
ap.add_argument('--depth', type=int, default=40)
ap.add_argument('--shared', default='')   # literal cell JSON: a module shared by every piece with this cell
ap.add_argument('--axis', default='spread', choices=['spread', 'cycle'])
ap.add_argument('--plant', default='')
ap.add_argument('--chunk', type=int, default=500)
ap.add_argument('--stats', default='')
ap.add_argument('--small', action='store_true')   # piece and Gram nets computed in Lean (T2a/FastNet), not stored
ap.add_argument('--eval', action='store_true')    # every net computed while elaborating (T2a/EvalNat, T2a/FastNet), not stored; the checks are the stored form's
ap.add_argument('--egroup', type=float, default=6e7)
ap.add_argument('--fail-list', default=None)   # write each failing box (depth/budget, t-box per axis) as JSON lines; output only
ap.add_argument('--max-boxes', type=int, default=40000)   # tree budget (cells that pass need < 10^4)
args = ap.parse_args()

# ---------------------------------------------------------------- read the dump
P = None
pieces, shapes, X, okline, Ltype = {}, {}, {}, None, None
import gzip
with (gzip.open(args.dump, 'rt') if args.dump.endswith('.gz') else open(args.dump)) as fh:
    for line in fh:
        line = line.rstrip('\n')
        if line.startswith('P\t'):
            P = [int(v) for v in line.split('\t')[1].strip()[1:-1].split(',')]
            continue
        if line.startswith('T\t') or line.startswith('END'):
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
    # integer cross-multiplication (Fractions only for the final simplest()): hi = min a/b over b > 0,
    # lo = max a/b over b < 0 with a < 0
    hn, hd, ln, ld = None, None, 0, 1
    for a, b in zip(p, g):
        if b > 0:
            if a < 0:
                return None
            if hn is None or a * hd < hn * b:
                hn, hd = a, b
        elif b < 0:
            if a < 0 and (-a) * ld > ln * (-b):
                ln, ld = -a, -b
        elif a < 0:
            return None
    lo = Fraction(ln, ld)
    if hn is not None and ln * hd > hn * ld:
        return None
    return simplest(lo, Fraction(hn, hd) if hn is not None else lo + 1)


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


def pick_axis(xx, depth):
    """Split axis: `cycle` (round robin over live axes) or `spread` (default): the live axis along which the
    root's net changes most between neighbours. Any axis is sound: the tree records it. Ported from the ladder
    cut-file kit (scripts/jaswal_ladder_cut/gen_fexcut.py @ 6d8470963, from scripts/jaswal_rootb_cut)."""
    if args.axis == 'cycle' or len(live) == 1:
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
                if d > m:
                    m = d
        if m > best:
            best, ba = m, a
    return ba


FAILS = []


def search(xx, yy, depth, path=()):
    stats['boxes'] += 1
    stats['maxdepth'] = max(stats['maxdepth'], depth)
    lf = leaf(xx, yy)
    if lf is not None:
        stats[lf if isinstance(lf, str) else 'M'] += 1
        return lf
    if depth >= args.depth or stats['boxes'] > args.max_boxes:
        stats['fail'] += 1
        if args.fail_list is not None:
            FAILS.append((depth >= args.depth, path))
        return 'F'
    a = pick_axis(xx, depth)
    return [a] + [search(EN.halve(xx, a, s_, False), EN.halve(yy, a, s_, True), depth + 1, path + ((a, s_),)) for s_ in (0, 1)]


tree = search(x_tot, y_tot, 0)
info = dict(cid=args.cid, shape=shape, pieces=[dict(dg=p['dg'], F=p['F']) for p in PD], S=S, extra=extra,
            shL=shL, shR=shR, We=We, kg=kg, FG=FG, EG=EG, groups=GR, stats=stats)
print(json.dumps(info))
if args.stats:
    json.dump(info, open(args.stats, 'w'))
if args.fail_list is not None:
    with open(args.fail_list, 'w') as fl:
        for dl, pth in FAILS:
            box = [[Fraction(0), Fraction(1)] for _ in range(3)]   # cell coordinates t in [0,1]^3, halved along each split
            for a, s_ in pth:
                lo, hi = box[a]; mid = (lo + hi) / 2
                box[a] = [lo, mid] if s_ == 0 else [mid, hi]
            fl.write(json.dumps(dict(reason='depth' if dl else 'budget', depth=len(pth),
                                     path=''.join('%d%d' % (a, s_) for a, s_ in pth),
                                     box=[[str(lo), str(hi)] for lo, hi in box])) + '\n')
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


def term_lean(c, k):
    def il(l):
        return '[' + ', '.join(('(%d)' % v) if v < 0 else str(v) for v in l) + ']'
    return '(%s, %s, %s, %s)' % (('(%d)' % c) if c < 0 else str(c), il(unit(k[0])), il(unit(k[1])), il(unit(k[2])))



NSs = 'D4Packing.CasePairs.T2f.' + args.slice
ns = args.mod.replace('MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.', 'D4Packing.CasePairs.')
CELLAT = '''
/-- `cell` for any data equal to this cell's: the form the per-piece modules use. -/
theorem cellAt (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (c : Cell) (hb : b = bc)
    (hw : w = wc) (hJ : J = Jc) (hcl : c = cl) : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC b w J c e).ev z) →
      trow sys (tab.fd.G3 sys) (mdK tab kap) tt ((chartXC b w J c 0).ev z)
        ((chartXC b w J c 1).ev z) ((chartXC b w J c 2).ev z) (c.u0.ev z) (c.u1.ev z)
        (c.u2.ev z) ≤ CellTab.L tt := by
  subst hb hw hJ hcl; exact cell
'''
qi, ci = [int(v[1:]) for v in args.cid.split('_')]
L = []
SM_IMP = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastNet\n' if args.small else ''
SM_OPEN = 'open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.FastNet\n' if args.small else ''
assert not (args.small and args.eval), 'choose --small or --eval'
if args.eval:
    MP = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.'
    SM_IMP = 'public import %sT2a.FastNet\npublic meta import %sT2a.EvalNat\n' % (MP, MP) + ''.join(
        'public meta import %s\n' % m for m in [MP + 'T2a.FastNet', MP + 'T2f.Slices.%s.CellTab' % args.slice] + ([] if args.shared else [args.cells]))
    SM_OPEN = 'open D4Packing.CasePairs.T2a.FastNet\n'
def net(expr, x):
    return 'evalNat% ' + '(%s)' % expr if args.eval else chunks320(x)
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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.%s.CellTab
%s%s
/-!
# Cell `%s` of a cell table of `%s`

Generated by `scripts/jaswal_slices/cells/gen_cellfex.py` (no number typed): the pieces of
`L - trow` on the cell, each bound at its own degree grid, elevated into the root, and the engine's
tree.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace %s

open PackedBernstein PackedBernstein.Hom D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2a.FExCut D4Packing.CasePairs.T2f.CellCharts %s %s.Tab
%s''' % (args.slice, SM_IMP, ('' if args.shared else 'public import %s\n' % args.cells), args.cid, (args.cellns or 'its slice (shared by content)'), ns, NSs, NSs, SM_OPEN))
if args.shared:
    # literals printed exactly as gen_cells.py prints the piece tables, so the thin per-piece modules close
    # bc, wc, cl by rfl (and Jc by decide)
    LIT = json.load(open(args.shared))
    def qL(x):
        x = Fraction(x[0], x[1])
        if x.denominator == 1: return '(%d : ℚ)' % x.numerator
        return '((%d : ℤ) / (%d : ℤ) : ℚ)' % (x.numerator, x.denominator)
    def vecL(v): return '![%s]' % ', '.join(qL(x) for x in v)
    def affL(f): return '⟨%s, %s, %s⟩' % (qL(f[0]), qL(f[1]), qL(f[2]))
    cellLit = '{ lo := ![%s], hi := ![%s] }' % (', '.join(affL(f) for f in LIT['cell'][0]), ', '.join(affL(f) for f in LIT['cell'][1]))
    L.append('def cl : Cell := ' + cellLit)
    L.append('def Jc : Finset (Fin 4) := ' + ('∅' if not LIT['J'] else '{%s}' % ', '.join(str(e) for e in LIT['J'])))
    L.append('def bc : Fin 3 → ℚ := ![%s]' % ', '.join(qL(c[0]) for c in LIT['caps']))
    L.append('def wc : Fin 3 → Fin 3 → ℚ := ![%s]' % ', '.join(vecL(c[1]) for c in LIT['caps']))
else:
    L.append('def cl : Cell := (%s.tab.getD %d default).cells.getD %d default' % (args.cellns, qi, ci))
    L.append('def Jc : Finset (Fin 4) := (%s.tab.getD %d default).capJ %s.rowsQ.length' % (args.cellns, qi, args.cellns))
    L.append('def bc : Fin 3 → ℚ := %s.bq' % args.cellns)
    L.append('def wc : Fin 3 → Fin 3 → ℚ := %s.wq' % args.cellns)
L.append('def tt : Fin 2 × Fin 2 × Fin 2 := %s' % args.tname)
L.append('private def pcs : List FEx := CellTab.kpieces tt bc wc Jc cl')
L.append('private def cfg : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (WR, OR, Br, shape[0], shape[1], shape[2]))
for j, p in enumerate(PD):
    n = [d + 1 for d in p['dg']]
    L.append('')
    L.append('private def cp_%d : Cfg := ⟨%d, %d, %d, %d, %d, %d⟩' % (j, Bp + 2, OP, Bp, n[0], n[1], n[2]))
    L.append('private def ks_%d : List ℕ := [%s]' % (j, ', '.join(map(str, p['ks']))))
    if args.small:
        L.append('private def x_%d : ℕ :=\n  netX cp_%d CellTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d (%d + %d) %d' % (j, j, j, j, p['F'], shL, extra, shR))
    else:
        L.append('private def x_%d : ℕ :=\n  %s' % (j, net('netX cp_%d CellTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d (%d + %d) %d' % (j, j, j, p['F'], shL, extra, shR), packP(p))))
L.append('')
L.append('private def ps : List (FEx × Cfg × List ℕ × ℕ × ℕ) :=')
L.append('  [' + ',\n   '.join('(pcs.getD %d (.c 0 []), cp_%d, ks_%d, %d, x_%d)' % (j, j, j, PD[j]['F'], j)
                           for j in range(npc)) + ']')
if GR:
    for i, g in enumerate(GR):
        XG = 'private def xg_%d : ℕ :=\n  %s' % (i, net('netSum cfg %d %d qg_%d' % (extra, Weg[i], i), EN.pack(xgrp[i])))
        QG = 'private def qg_%d : List (Cfg × ℕ) := [%s]' % (i, ', '.join('(cp_%d, x_%d)' % (j, j) for j in g))
        L += [QG, XG] if args.eval else [XG, QG]
    L.append('private def gs : List (ℕ × ℕ × List (Cfg × ℕ)) :=\n  [' +
             ',\n   '.join('(%d, xg_%d, qg_%d)' % (Weg[i], i, i) for i in range(len(GR))) + ']')
if args.plant == 'xtot' and args.small:   # small-form plant: the stored root net raised by one
    x_tot += 1
L.append('private def x_tot : ℕ :=\n  %s' % net('netSum cfg 0 %d (gs.map fun g => (cfg, g.2.1))' % Wout if GR else 'netSum cfg %d %d (ps.map fun q => (q.2.1, q.2.2.2.2))' % (extra, We), x_tot))
if not (args.small or args.eval): L.append('private def y_tot : ℕ :=\n  %s' % chunks320(y_tot))
L.append('private def G_ch : List Term :=\n  [' + ',\n   '.join(term_lean(c, k) for c, k in terms) + ']')
if args.small: L.append('private def y_tot : ℕ := netUp cfg %d %d (Terms.conv cfg G_ch)' % (kg, FG))
if args.eval: L.append('private def y_tot : ℕ := evalNat% ' + '(netUp cfg %d %d (Terms.conv cfg G_ch))' % (kg, FG))
def pair(nm, xn, var, A, B, stA, stB, nA, nB):
    """two checks on one net in one kernel check, so the net is computed once"""
    out = 'private theorem %s : (bindNat %s fun %s => %s && %s) = true := by\n  decide +kernel\n' % (nm, xn, var, A, B)
    for n, st, i in ((nA, stA, 1), (nB, stB, 2)):
        out += 'private theorem %s : %s = true := by\n  have h := %s\n  rw [bindNat_eq, Bool.and_eq_true] at h\n  exact h.%d\n' % (n, st, nm, i)
    return out[:-1]
def nboxes(t):
    return 1 + nboxes(t[1]) + nboxes(t[2]) if isinstance(t, list) and t[0] != 'M' else 1
SPL = []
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
L.append('private theorem hOK : chartFExOK CellTab.P fastTab tt (CellTab.L tt) CellTab.F0 ∅ = true := by\n  decide +kernel')
L.append('private theorem hcut : cutOK CellTab.P ubar tt CellTab.F0 bc wc Jc cl = true := by\n  decide +kernel')
L.append('private theorem hk : kapOKC CellTab.P kap tt = true := by decide +kernel')
L.append('private theorem ht : tt ∈ tab.ts := by decide')
L.append('private theorem hg3 : (CellTab.cpieces tt bc wc Jc cl).all FExBridge.g3ok = true := by\n  decide +kernel')
L.append('private theorem hc : cfg.Good := by decide')
L.append('private theorem hps : ps.map Prod.fst =\n    splitAll CellTab.splits (cutPieces CellTab.P fastTab ubar tt (CellTab.L tt) CellTab.F0 bc wc Jc cl) ++\n      kapPiecesC CellTab.P kap tt cl := by rfl')
for j, p in enumerate(PD):
    if args.small:
        A = 'bindFExScaled cp_%d CellTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d (%d + %d) %d ' % (j, j, j, p['F'], shL, extra, shR)
        B = 'okBFast cp_%d ' % j
        L.append(pair('hb_%d' % j, 'x_%d' % j, 'X', A + 'X', B + 'X', A + 'x_%d' % j, B + 'x_%d' % j, 'hp_%d' % j, 'hqB_%d' % j)); continue
    L.append('private theorem hp_%d :\n    bindFExScaled cp_%d CellTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d\n      (%d + %d) %d x_%d = true := by\n  decide +kernel'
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
-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)
set_option maxHeartbeats 4000000 in
private theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 CellTab.P 2 q.1 q.2.2.1 q.2.2.2.1 (%d + %d) %d q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with %s
%s

-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)
set_option maxHeartbeats 4000000 in
private theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with %s
%s
''' % (shL, extra, shR, alts, '\n'.join('  · exact hp_%d' % j for j in range(npc)), alts,
       '\n'.join('  · exact hqB_%d' % j for j in range(npc))))
if GR:
    ga = ' | '.join(['rfl'] * len(GR))
    for i in range(len(GR)):
        L.append('private theorem hgel_%d : elevSumOK cfg %d %d xg_%d qg_%d = true := by\n  decide +kernel'
                 % (i, extra, Weg[i], i, i))
        L.append('private theorem hgx_%d : okBFast cfg xg_%d = true := by decide +kernel' % (i, i))
    L.append('''private theorem hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2) := by
  rfl
-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)
set_option maxHeartbeats 4000000 in
private theorem hgel : ∀ g ∈ gs, elevSumOK cfg %d g.1 g.2.1 g.2.2 = true := by
  intro g hg
  simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with %s
%s
-- one membership case per piece: the default budget runs out near 7 pieces (batch 344, 10 pieces)
set_option maxHeartbeats 4000000 in
private theorem hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true := by
  intro g hg
  simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with %s
%s
private theorem helev : elevSumOK cfg 0 %d x_tot (gs.map fun g => (cfg, g.2.1)) = true := by
  decide +kernel''' % (extra, ga, '\n'.join('  · exact hgel_%d' % i for i in range(len(GR))), ga,
                       '\n'.join('  · exact hgx_%d' % i for i in range(len(GR))), Wout))
    HEL = ''
    CELLTHM, ELEVARGS = 'cellOK_of_cutPiecesK', 'gs hgs hgel hgx helev'
else:
    HEL = '''private theorem helev :
    elevSumOK cfg %d %d x_tot (ps.map fun q => (q.2.1, q.2.2.2.2)) = true := by
  decide +kernel
''' % (extra, We)
    CELLTHM, ELEVARGS = 'cellOK_of_cutPiecesK1', 'helev'
L.append(HEL + '''private theorem hx : okBFast cfg x_tot = true := by decide +kernel
%sprivate theorem hGOK : gramTermsOKC bc wc Jc cl %d G_ch = true := by
  decide +kernel
private theorem hG : Terms.fits cfg G_ch = true := by decide +kernel
%s
%s

/-- The triple row `tt` is at most its bound on the cell, wherever its Gram determinant is `≥ 0`. -/
theorem cell : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC bc wc Jc cl e).ev z) →
      trow sys (tab.fd.G3 sys) (mdK tab kap) tt ((chartXC bc wc Jc cl 0).ev z)
        ((chartXC bc wc Jc cl 1).ev z) ((chartXC bc wc Jc cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z)
        (cl.u2.ev z) ≤ CellTab.L tt :=
  %s CellTab.hP CellTab.hi2 CellTab.hilen fastTab tab ubar bQ wQ kap sys hh_sys hn_sys
    fastTab_matches tt ht (CellTab.L tt) CellTab.F0 bc wc Jc cl hOK hcut hk CellTab.splits hg3
    hc ps hps hp hqB %s hx hy hGOK hG hbG tr_ch hchk
%s
end %s
''' % ('' if args.small else 'private theorem hy : okBFast cfg y_tot = true := by decide +kernel\n', EG,
       pair('hyG', 'y_tot', 'Y', 'okBFast cfg Y', 'bindUpFast cfg Y %d %d (Terms.conv cfg G_ch)' % (kg, FG), 'okBFast cfg y_tot',
            'bindUpFast cfg y_tot %d %d (Terms.conv cfg G_ch)' % (kg, FG), 'hy', 'hbG') if args.small else
       'private theorem hbG : bindUpFast cfg y_tot %d %d (Terms.conv cfg G_ch) = true := by\n  decide +kernel' % (kg, FG), CHK, CELLTHM, ELEVARGS, CELLAT, ns))
open(args.out, 'w').write('\n'.join(L))
