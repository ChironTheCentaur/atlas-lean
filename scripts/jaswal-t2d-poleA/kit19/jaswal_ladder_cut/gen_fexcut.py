"""One cut-chart cell of a Jaswal T2a file -> one Lean module closing it through FastFEx (FExCut).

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

--ceil CEILTAB.lean (ladder files with `upper_cos`): the cell is proved only where every cosine is under the file's
ceiling (T2a/CeilCut.lean). Each ceiling the cell can pass gives a second net, kappa_e - cos_e, beside the Gram net;
every leaf of the tree is closed by one of the nets. PLANT ceil: every ceiling 1e-6 too high in the constraint terms;
con: a leaf that needs its net is given another one; cleaf: a G/M leaf closed by a ceiling net turned into P.
The search runs in C (treesearch.c); --engine py|both runs or compares the Python search (Gram net only).
"""
import sys, os, re, argparse, json, subprocess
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
ap.add_argument('--sys', required=True)        # the System, e.g. D4Packing.CasePairs.T2a.sys2720_le
ap.add_argument('--Bp', type=int, default=48)
ap.add_argument('--Br', type=int, default=32)
ap.add_argument('--Cm', type=int, default=24)
ap.add_argument('--depth', type=int, default=40)
ap.add_argument('--maxboxes', type=int, default=200000)  # give up (exit 2) past this many boxes
ap.add_argument('--plant', default='')
ap.add_argument('--chunk', type=int, default=500)
ap.add_argument('--stats', default='')
ap.add_argument('--tabns', default='')     # namespace of the data module (default T2a.<data>)
ap.add_argument('--opens', default='')     # extra namespaces to open (ladder: the data and Tab namespaces)
ap.add_argument('--rootb', action='store_true')  # ladder N22 m5: rows rowTB, pieces cutPiecesB (CutTab.rb, CutTab.hsym)
ap.add_argument('--egroup', type=float, default=6e7)  # elevation cost budget per group (n0 n1 n2 F); 0 = one level
ap.add_argument('--ceil', default='')      # CeilTab.lean of the file: prove the cell under its cosine ceilings kapQ
ap.add_argument('--engine', default='auto', choices=['auto', 'c', 'py', 'both'])   # tree search: treesearch.c, else Python
ap.add_argument('--stopfails', type=int, default=5)  # treesearch.c gives up after this many failing boxes (0: never)
ap.add_argument('--treeonly', action='store_true')   # search only: print the stats, write no module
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


def ceilings():
    """kappa_e of the three sides (0,1), (0,2), (1,2) of the triple type, from the CeilTab module's kapQ"""
    src = open(args.ceil).read()
    kap = {(int(i), int(j)): Fraction(int(n), int(d)) for i, j, n, d in
           re.findall(r'\| (\d), (\d) => \(\((\d+) : ℤ\) / \((\d+) : ℤ\) : ℚ\)', src)}
    assert set(kap) == {(i, j) for i in range(2) for j in range(2)}, 'kapQ not read from %s' % args.ceil
    t = re.match(r'T(\d)(\d)(\d)_', args.cid).groups()
    return [kap[int(t[a]), int(t[b])] for a, b in ((0, 1), (0, 2), (1, 2))]


# the ceilings the cell's cosines can pass: (side, E, E * (kappa - cosine) as an integer polynomial)
KAP = []
if args.ceil:
    for e_, k_ in enumerate(ceilings()):
        if args.plant == 'ceil':
            k_ += Fraction(1, 10 ** 6)
        E_, q_ = to_int(padd({(0, 0, 0): k_}, pmul({(0, 0, 0): Fraction(-1)}, gx[e_])))
        dq = tuple(max([k[a] for k in q_] + [0]) for a in range(3))
        if min(bern(q_, dq)) < 0:
            KAP.append((e_, E_, q_))
shape = [max(p['dg'][a] for p in PD) + 1 for a in range(3)]
for q_ in [gI] + [k_[2] for k_ in KAP]:
    for k in q_:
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


WR = Br + max(shape) + 2 + int(os.environ.get('LCUT_WEXTRA', '0'))   # WEXTRA: room for multipliers with large denominators (M leaves near a tight Gram edge)
EN = Eng(shape, Br, WR)
x_tot = EN.pack(xroot)

# constraint terms: one Term per monomial of E * (the constraint); the Gram determinant, then the ceilings
def unit(a):
    return [0] * a + [1]


def bvecU(n, a):
    return [(factorial(i) // factorial(i - a)) * factorial(n - a) if a <= i else 0 for i in range(n + 1)]


def con_net(polyI):
    """terms, packed upper net, its shift kg and the field width FG (bindUpFast)"""
    terms = [(c, k) for k, c in sorted(polyI.items())]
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
    gbnd = sum(abs(c) * max(map(abs, u)) * max(map(abs, v)) * max(map(abs, w)) for c, u, v, w in conv)
    return terms, EN.pack(yroot), kg, gbnd.bit_length() + 2


terms, y_tot, kg, FG = con_net(gI)
CONS = [('none', EG, terms, y_tot, kg, FG)]        # kind (Lean Option (Fin 3)), E, terms, net, shift, field width
for e_, E_, q_ in KAP:
    CONS.append(('some %d' % e_, E_) + con_net(q_))
YS = [q[3] for q in CONS]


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


AXIS = os.environ.get('LCUT_AXIS', 'spread')


def pick_axis(xx, depth):
    """Split axis of a box: `cycle` (round robin over live axes, as c2720), or `spread` (default): the live axis
    along which the root's net changes most between neighbours. Any axis is sound: the tree records it.
    Ported from the 28-20 kit (scripts/jaswal_rootb_cut), where it cut a tree from 17,779 boxes to 2,031."""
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
                if d > m:
                    m = d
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


def search_c():
    """the same search by treesearch.c, with every constraint net; None if it can't run (no compiler, Br out of range)"""
    import ctypes, tempfile
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'treesearch.c')
    wide = Br > 60
    try:
        with tempfile.TemporaryDirectory() as td:
            so = os.path.join(td, 'ts.so')
            subprocess.run(['cc', '-O3', '-march=native', '-shared', '-fPIC', '-o', so, src] + (['-DWIDE'] if wide else []),
                           check=True, capture_output=True)
            lib = ctypes.CDLL(so)
    except Exception as e:
        print('treesearch.c not usable: %r' % e, file=sys.stderr)
        return None
    I64, vp, ci = ctypes.c_int64, ctypes.c_void_p, ctypes.c_int
    lib.tree_search.restype = I64
    lib.tree_search.argtypes = [vp] * 3 + [ci] * 3 + [I64, ci, ci, ci] + [vp] * 2
    lib.tree_free.argtypes = [vp]
    nb = 16 if wide else 8
    arr = lambda v: b''.join(z.to_bytes(nb, 'little') for z in EN.unpack(v))
    st, ptr = (I64 * 17)(), ctypes.POINTER(I64)()
    m = lib.tree_search(arr(x_tot), b''.join(arr(yy) for yy in YS), (ci * 3)(*shape), Br, WR, args.depth, args.maxboxes,
                        0 if args.engine == 'both' else args.stopfails, len(YS), int(AXIS != 'cycle'), st, ctypes.byref(ptr))
    if m < 0:
        return None
    toks = ptr[:m]
    lib.tree_free(ptr)
    cst = dict(zip(('boxes', 'P', 'G', 'M', 'fail'), st[:5]), maxdepth=st[16])
    FAILREC[:] = [(st[6 + 2 * i], st[7 + 2 * i]) for i in range(st[5])]
    pos = 0

    def rd():
        """the subtree, and for each net the same subtree closed by that net alone (or None)"""
        nonlocal pos
        if pos >= m:
            return 'P', ['P'] * len(YS)            # stopped early: a FAIL, the tree is not used
        k = toks[pos]; pos += 1
        if k == 0:
            return 'P', ['P'] * len(YS)
        if k == 1:
            alt = []
            for _ in YS:
                z = toks[pos]; pos += 1
                if z == 2:
                    alt.append(['M', toks[pos], toks[pos + 1]]); pos += 2
                else:
                    alt.append('G' if z else None)
            return ['L', alt], alt
        (l_, la), (r_, ra) = rd(), rd()
        alt = [None if p is None or q is None else [k - 3, p, q] for p, q in zip(la, ra)]
        return (['L', alt] if any(q is not None for q in alt) else [k - 3, l_, r_]), alt
    u, alt = rd()
    assert pos == m or cst['fail']
    if len(YS) == 1:
        return alt[0], cst

    def pick(q):                                   # one net for a whole subtree: the Gram determinant if it works
        if q == 'P':
            return ['L', 0, 'P']
        if q[0] == 'L':
            e = next(i for i, p in enumerate(q[1]) if p is not None)
            return ['L', e, q[1][e]]
        return [q[0], pick(q[1]), pick(q[2])]
    return pick(u), cst


FAILREC = []   # (depth, turns) of the first failing boxes found by treesearch.c


TOP = bool(KAP)      # some ceiling can bind on this cell (else the old, stronger form): the tree is a CTree: leaves ['L', constraint, tree] under nodes that halve every net
if TOP and len(YS) > 1:
    assert args.engine in ('auto', 'c'), 'the ceilings need treesearch.c'
res_c = search_c() if args.engine != 'py' else None
if args.engine in ('c', 'both') or len(YS) > 1:
    assert res_c is not None, 'treesearch.c did not run'
if res_c is not None and args.engine != 'both':
    tree, stats = res_c
else:
    tree = search(x_tot, y_tot, 0)
    if args.engine == 'both':
        assert res_c[1] == stats and (stats['fail'] or res_c[0] == tree), 'engines differ: %s %s' % (res_c[1], stats)
        print('ENGINES_AGREE', json.dumps(stats))
if TOP and tree[0] != 'L' and len(YS) == 1:
    tree = ['L', 0, tree]
if TOP:
    stats['nets'] = [q[0] for q in CONS]
if os.environ.get('LCUT_FAILBOX') and FAILREC:
    # Diagnosis only (2026-12-25): where the first failing boxes lie, as sub-intervals of the cell's three unit axes.
    # Replays the split axes of the search (pick_axis on the same nets) down each recorded path. With a large
    # --maxboxes and a small --depth these are boxes that do not close by that depth, not boxes cut by the budget.
    fb = []
    for d_, turns in FAILREC:
        xx, iv, ys = x_tot, [[Fraction(0), Fraction(1)] for _ in range(3)], list(YS)
        for dd in range(d_):
            ax = pick_axis(xx, dd); sd = (turns >> dd) & 1 if dd < 62 else 0
            mid = (iv[ax][0] + iv[ax][1]) / 2
            iv[ax] = [iv[ax][0], mid] if sd == 0 else [mid, iv[ax][1]]
            xx = EN.halve(xx, ax, sd, False)
            ys = [EN.halve(yy, ax, sd, True) for yy in ys]
        # least Bernstein coefficient of the piece net and of each constraint net, over the offset O (a negative value
        # that does not shrink with depth points at a real violation; one shrinking like the box width at a tight set)
        mn = lambda v: min(w - EN.O for w in EN.unpack(v)) / EN.O
        px_, py_ = [w - EN.O for w in EN.unpack(xx)], [w - EN.O for w in EN.unpack(ys[0])]
        blk = sum(1 for u_, v_ in zip(px_, py_) if v_ > 0 and u_ < 0) + sum(1 for u_, v_ in zip(px_, py_) if v_ == 0 and u_ < 0)
        lo_ = max([Fraction(u_, v_) for u_, v_ in zip(px_, py_) if v_ < 0 and u_ < 0] + [Fraction(0)])
        hi_ = min([Fraction(u_, v_) for u_, v_ in zip(px_, py_) if v_ > 0 and u_ >= 0] + [Fraction(10 ** 30)])
        fb.append(dict(depth=d_, box=[[float(l), float(h)] for l, h in iv], minx=mn(xx), miny=[mn(yy) for yy in ys],
                       mblock=blk, mlo=float(lo_), mhi=float(hi_), nneg_x=sum(1 for u_ in px_ if u_ < 0), N=len(px_)))
    print('FAILBOXES', json.dumps(fb))
info = dict(cid=args.cid, shape=shape, pieces=[dict(dg=p['dg'], F=p['F']) for p in PD], S=S, extra=extra,
            shL=shL, shR=shR, We=We, kg=kg, FG=FG, EG=EG, groups=GR, stats=stats)
print(json.dumps(info))
if args.stats:
    json.dump(info, open(args.stats, 'w'))
if stats['fail']:
    sys.exit(2)
if args.treeonly:
    sys.exit(0)


def holds(u, xx, yy):
    """the tree u closes the box with the net yy"""
    if u == 'P':
        return EN.leafP(xx)
    if u == 'G':
        return EN.leafG(yy)
    if u[0] == 'M':
        return EN.leafM(xx, yy, u[1], u[2])
    return all(holds(u[1 + s_], EN.halve(xx, u[0], s_, False), EN.halve(yy, u[0], s_, True)) for s_ in (0, 1))


def at_leaf(u, xx, ys, f):
    """replace the first ['L', e, t] of the tree on which f(e, t, box) returns a new leaf; (tree, replaced)"""
    if u[0] == 'L':
        assert holds(u[2], xx, ys[u[1]])
        n = f(u[1], u[2], xx, ys)
        return (n, True) if n else (u, False)
    r_ = list(u)
    for s_ in (0, 1):
        r_[1 + s_], ok = at_leaf(u[1 + s_], EN.halve(xx, u[0], s_, False), [EN.halve(q, u[0], s_, True) for q in ys], f)
        if ok:
            return r_, True
    return r_, False


if args.plant == 'con':          # only where the other net really fails: a leaf that closes with both would be no defect
    tree, ok = at_leaf(tree, x_tot, YS, lambda e, t, xx, ys: next(
        (['L', i, t] for i in range(len(ys)) if i != e and not holds(t, xx, ys[i])), None))
    assert ok, 'plant not placed'
if args.plant == 'cleaf':        # the first leaf inside a ceiling subtree that is not P becomes P (false there)
    def toP(t, xx):
        if t == 'P':
            return None
        if t == 'G' or t[0] == 'M':
            return None if EN.leafP(xx) else 'P'
        for s_ in (0, 1):
            n = toP(t[1 + s_], EN.halve(xx, t[0], s_, False))
            if n:
                return [t[0]] + [n if i == s_ else t[1 + i] for i in (0, 1)]
        return None

    def cleaf(e, t, xx, ys):
        n = toP(t, xx) if e else None
        return ['L', e, n] if n else None
    tree, ok = at_leaf(tree, x_tot, YS, cleaf)
    assert ok, 'plant not placed'
if args.plant in ('ceil', 'con', 'cleaf'):
    assert KAP, 'no ceiling in this cell'

if args.plant == 'leaf':
    def flip(u):
        if u[0] == 'L':
            return ['L', u[1], flip(u[2])]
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
    if t[0] == 'L':
        return '(.leaf %d %s)' % (t[1], tlean(t[2]))
    if t == 'P':
        return '.P'
    if t == 'G':
        return '.G'
    if t[0] == 'M':
        return '(.M %d %d)' % (t[1], t[2])
    return '(.node %d %s %s)' % (t[0], tlean(t[1]), tlean(t[2]))


def memchain(nm, n):
    """`∀ q ∈ [a_0, ..., a_{n-1}], P q` from the n facts nm_j, as one term (no case split; from the 28-20 kit)."""
    t = 'List.forall_mem_nil _'
    for j in reversed(range(n)):
        t = 'List.forall_mem_cons.2 ⟨%s_%d, %s⟩' % (nm, j, t)
    return wrap(t, 96, '    ')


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


TabNS = args.tabns or ('D4Packing.CasePairs.T2a.' + args.data)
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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FExDecEq
public import %s
%s
/-!
# Cut cell `%s` of `%s`

Generated by `gen_fexcut.py` (no number typed): the 13 pieces of `L - rowT` on the cell, each bound
at its own degree grid, elevated into the root, and the engine's tree.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

namespace %s

open PackedBernstein PackedBernstein.Hom D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.W19.FastFEx
open D4Packing.CasePairs.T2a.W19.FastFExPieces D4Packing.CasePairs.T2a.W19.FExBridge
open D4Packing.CasePairs.T2a.W19.FExCut %s%s
''' % (args.mod.rsplit('.', 1)[0], args.cells, ('public import %s.CeilTab\n' % args.mod.rsplit('.', 1)[0]) if TOP else '', args.cid, args.data, args.mod.replace('MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.', 'D4Packing.CasePairs.'), (TabNS + ' ' + args.opens).strip(),
     '\nopen D4Packing.CasePairs.T2a.CeilChart D4Packing.CasePairs.T2a.CeilCut' if TOP else ''))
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
if TOP:
    for i, (kind, E_, tm_, y_, kg_, FG_) in enumerate(CONS):
        L.append('private def y_%d : ℕ :=\n  %s' % (i, chunks320(y_)))
        L.append('private def con_%d : Con :=\n  ⟨%s, %d,\n   [%s],\n   y_%d, %d, %d⟩' % (
            i, kind, E_, ',\n    '.join(term_lean(c, k) for c, k in tm_), i, kg_, FG_))
    L.append('private def cons : List Con := [%s]' % ', '.join('con_%d' % i for i in range(len(CONS))))
else:
    L.append('private def y_tot : ℕ :=\n  %s' % chunks320(y_tot))
    L.append('private def G_ch : List Term :=\n  [' + ',\n   '.join(term_lean(c, k) for c, k in terms) + ']')
# split the tree check into kernel-sized pieces: subtree t_p on data x_p, y_p (halves of the parent)
def nboxes(t):
    if t[0] == 'L':
        return nboxes(t[2])
    return 1 + nboxes(t[1]) + nboxes(t[2]) if isinstance(t, list) and t[0] != 'M' else 1
SPL = []          # (path, tree, parent path or None, side, axis of parent)
def split(t, path, parent, side, ax):
    while t[0] == 'L' and isinstance(t[2], list) and t[2][0] != 'M' and nboxes(t) > args.chunk:
        t = [t[2][0], ['L', t[1], t[2][1]], ['L', t[1], t[2][2]]]   # a big one-net subtree: its root halves every net
    internal = isinstance(t, list) and t[0] not in ('M', 'L') and nboxes(t) > args.chunk
    SPL.append((path, t, parent, side, ax, internal))
    if internal:
        split(t[1], path + 'L', path, 0, t[0]); split(t[2], path + 'R', path, 1, t[0])
split(tree, 'r', None, 0, 0)
L.append('private def x_r : ℕ := x_tot')
YR, YT = ('ys', 'List ℕ') if TOP else ('y', 'ℕ')
TR = 'CTree' if TOP else 'Tree'
L.append('private def ys_r : List ℕ := [%s]' % ', '.join('y_%d' % i for i in range(len(CONS))) if TOP else
         'private def y_r : ℕ := y_tot')
for path, t, parent, side, ax, internal in SPL:
    if parent is not None:
        L.append('private def x_%s : ℕ := halve cfg %d %d false x_%s' % (path, ax, side, parent))
        if TOP:
            L.append('private def ys_%s : List ℕ := ys_%s.map (halve cfg %d %d true)' % (path, parent, ax, side))
        else:
            L.append('private def y_%s : ℕ := halve cfg %d %d true y_%s' % (path, ax, side, parent))
for path, t, parent, side, ax, internal in reversed(SPL):
    if internal:
        L.append('private def t_%s : %s := .node %d t_%sL t_%sR' % (path, TR, t[0], path, path))
    else:
        L.append('private def t_%s : %s :=\n  %s' % (path, TR, wrap(tlean(t))))
L.append('private def tr_ch : %s := t_r' % TR)
L.append('')
L.append('private theorem hOK : chartFExOK CutTab.P fastTab tt (CutTab.L tt) Fc ∅ = true := by\n  decide +kernel')
L.append('private theorem hcut : cutOK CutTab.P ubar tt Fc (CutTab.bq tt) (CutTab.wq tt) Jc cl = true := by\n  decide +kernel')
L.append('private theorem ht : tt ∈ tab.ts := by decide')
if args.rootb:
    L.append('private theorem hrb : D4Packing.CasePairs.RootB.FExRootB.rbOK CutTab.rb tab.n tt = true := by\n  decide +kernel')
L.append('private theorem hg3 : (CutTab.cpieces tt Fc Jc cl).all W19.FExBridge.g3ok = true := by\n  decide +kernel')
L.append('private theorem hc : cfg.Good := by decide')
# decide +kernel with FEx's DecidableEq (FExDecEq): the kernel evaluates both sides; the elaborator's
# with_unfolding_all rfl took 19 s of the main module on N22 m4 T000_00m_j0_c0.
L.append('private theorem hps : ps.map Prod.fst = CutTab.fpieces tt Fc Jc cl := by\n  decide +kernel')
for j, p in enumerate(PD):
    L.append('private theorem hp_%d :\n    bindFExScaled cp_%d CutTab.P 2 (pcs.getD %d (.c 0 [])) ks_%d %d\n      (%d + %d) %d x_%d = true := by\n  decide +kernel'
             % (j, j, j, j, p['F'], shL, extra, shR, j))
    L.append('private theorem hqB_%d : okBFast cp_%d x_%d = true := by decide +kernel' % (j, j, j))
CL = []
CK = 'checkC cfg []' if TOP else 'check cfg'
for path, t, parent, side, ax, internal in reversed(SPL):
    if internal:
        CL.append('private theorem hchk_%s : %s t_%s x_%s %s_%s = true :=\n  %s (c := cfg) (a := %d) (l := t_%sL) (r := t_%sR) hchk_%sL hchk_%sR'
                  % (path, CK, path, path, YR, path, 'checkC_node_of' if TOP else 'check_node_of', t[0], path, path, path, path))
    else:
        CL.append('private theorem hchk_%s : %s t_%s x_%s %s_%s = true := by decide +kernel' % (path, CK, path, path, YR, path))
if TOP:
    CL.append('private theorem hys : cons.map Con.y = ys_r := by\n  simp only [cons, ys_r, %s, List.map_cons, List.map_nil]'
              % ', '.join('con_%d' % i for i in range(len(CONS))))
    CL.append('private theorem hchk : checkC cfg [] tr_ch x_tot (cons.map Con.y) = true := by\n  rw [hys]; exact hchk_r')
else:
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
    L.append('''set_option linter.unusedSimpArgs false in
private theorem hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2) := by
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
    CELLTHM, ELEVARGS = 'cellOK_of_cutPieces_groups', 'gs hgs hgel hgx helev'
else:
    HEL = '''private theorem helev :
    elevSumOK cfg %d %d x_tot (ps.map fun q => (q.2.1, q.2.2.2.2)) = true := by
  decide +kernel
''' % (extra, We)
    CELLTHM, ELEVARGS = 'cellOK_of_cutPieces', 'helev'
assert not (args.rootb and TOP), 'no root(b) file has ceilings'
if args.rootb:
    CELLTHM = 'D4Packing.CasePairs.RootB.FExRootB.' + CELLTHM.replace('cellOK_of_cutPieces', 'cellOK_of_cutPiecesB')
    CONCL = '''D4Packing.MarkedBridge.rowTB %s ⟨tab.fd, CutTab.rb⟩ tab.md tt
          ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 0).ev z) ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 1).ev z)
          ((chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ CutTab.L tt''' % args.sys
    TABARGS, OKARGS = 'fastTab tab CutTab.rb CutTab.hsym ubar bQ wQ', 'hOK hrb hcut'
else:
    CONCL = '0 ≤ ((CutTab.pieces tt Jc cl).map (QE.ev z)).sum'
    TABARGS, OKARGS = 'fastTab tab ubar bQ wQ', 'hOK hcut'
if TOP:
    CELLTHM = CELLTHM.replace('cellOK_', 'cellOKK_')
    HCON = '\n'.join('private theorem hcon_%d :\n    conOKC cfg (CutTab.bq tt) (CutTab.wq tt) (CutTab.kq tt) Jc cl con_%d = true := by\n  decide +kernel' % (i, i)
                     for i in range(len(CONS)))
    HCON += '''
private theorem hcons : ∀ q ∈ cons,
    conOKC cfg (CutTab.bq tt) (CutTab.wq tt) (CutTab.kq tt) Jc cl q = true := by
  dsimp only [cons]; with_reducible exact (
  %s)
private theorem hS : ∀ p ∈ ([] : List (Tree × ℕ × ℕ)), check cfg p.1 p.2.1 p.2.2 = true :=
  List.forall_mem_nil _''' % memchain('hcon', len(CONS))
    HYPK = '''(∀ e, (chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl e).ev z ≤ (CutTab.kq tt e : ℝ)) →
      '''
    KARG, CONARGS = ' (CutTab.kq tt)', 'cons hcons hS'
else:
    HCON = '''private theorem hy : okBFast cfg y_tot = true := by decide +kernel
private theorem hGOK : gramTermsOKC (CutTab.bq tt) (CutTab.wq tt) Jc cl %d G_ch = true := by
  decide +kernel
private theorem hG : Terms.fits cfg G_ch = true := by decide +kernel
private theorem hbG : bindUpFast cfg y_tot %d %d (Terms.conv cfg G_ch) = true :=
  bindUpFast_of_salted (by decide +kernel)''' % (EG, kg, FG)
    HYPK, KARG, CONARGS = '', '', 'hy hGOK hG hbG'
L.append(HEL + '''private theorem hx : okBFast cfg x_tot = true := by decide +kernel
%s
%s

theorem cell : ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC (CutTab.bq tt) (CutTab.wq tt) Jc cl e).ev z) →
      %s%s :=
  %s CutTab.hP CutTab.hi2 CutTab.hilen %s %s hh_sys hn_sys
    fastTab_matches tt ht (CutTab.L tt) Fc (CutTab.bq tt) (CutTab.wq tt)%s Jc cl %s CutTab.splits hg3
    hc ps hps
    hp hqB %s hx %s tr_ch hchk

end %s
''' % (HCON, CHK, HYPK, CONCL, CELLTHM, TABARGS, args.sys, KARG, OKARGS, ELEVARGS, CONARGS, args.mod.replace('MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.', 'D4Packing.CasePairs.')))
open(args.out, 'w').write('\n'.join(L))
