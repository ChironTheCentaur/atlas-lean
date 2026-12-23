"""Reference model of the packed-Nat round-down Bernstein engine (BB7-T1a).
Every operation here is one Nat operation of the Lean engine (add, shiftRight, shiftLeft, land, mul, beq).
usage: model.py CHART.json B C   (B = bits kept at the root, C = max bits of the multiplier num/den)"""
import sys, json, importlib.util
from fractions import Fraction
import os
CK = os.path.join(os.environ['C2624_DEP'], 'checker')
spec = importlib.util.spec_from_file_location('sign', CK + '/marked/sign.py')
S = importlib.util.module_from_spec(spec); spec.loader.exec_module(S)
from flint import fmpq_mpoly_ctx, fmpq, Ordering

import functools

@functools.lru_cache(maxsize=None)
def rep(n, w):
    # memoized (pc/ speed-up, 12-23): the value is unchanged, so generated modules are byte-identical
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)

def load(path):
    d = json.load(open(path))
    nv = d['nv']; ctx = fmpq_mpoly_ctx.get(tuple('x%d' % i for i in range(nv)), Ordering.lex)
    mk = lambda poly: ctx.from_dict({tuple(map(int, k.split(','))): fmpq(Fraction(v).numerator, Fraction(v).denominator)
                                     for k, v in poly.items()})
    P = mk(d['poly']); G = mk(d['gram']) if d['gram'] else None
    shape, gshape = d['shape'], d['gshape']
    p = [-int(c) for c in S.bernstein(P, shape)]
    g = None
    if G is not None:
        g, now = S.bernstein(G, gshape), list(gshape)
        for a in range(nv):
            if shape[a] > now[a]:
                g = S.along(g, now, a, S.elevation(now[a] - 1, shape[a] - 1)); now[a] = shape[a]
        g = [int(x) for x in g]
    return d, shape, p, g

class Engine:
    def __init__(self, shape, B, C):
        self.shape, self.B, self.C = shape, B, C
        self.N = 1
        for n in shape: self.N *= n
        dmax = max(shape) - 1
        self.W = B + max(dmax + 4, C + 5) + 1
        self.O = 1 << B                       # offset of every field
        self.R = rep(self.N, self.W)
        self.guard = self.R << (self.W - 1)
        self.ops = 0
        self._memo = {}
    def pack(self, vals):                     # vals: rounded integers in [-2^B, 2^B]
        x = 0
        for i, v in enumerate(vals):
            assert -self.O <= v <= self.O
            x |= (v + self.O) << (self.W * i)
        return x
    def unpack(self, x):
        # divide and conquer (pc/ speed-up, 12-23): same list as [((x >> (W*i)) & m) - O for i < N]
        W, m, O = self.W, (1 << self.W) - 1, self.O
        out = []
        def rec(x, n):
            if n <= 32:
                for i in range(n): out.append(((x >> (W * i)) & m) - O)
                return
            h = n // 2
            rec(x & ((1 << (W * h)) - 1), h); rec(x >> (W * h), n - h)
        rec(x, self.N)
        return out
    def stride(self, axis):
        s = 1
        for n in self.shape[axis + 1:]: s *= n
        return s
    def sel(self, axis, j):
        key = ('sel', axis, j)
        if key not in self._memo: self._memo[key] = self._sel(axis, j)
        return self._memo[key]
    def _sel(self, axis, j):
        n, st = self.shape[axis], self.stride(axis)
        outer = self.N // (n * st)
        return rep(outer, self.W * n * st) * ((rep(st, self.W) * ((1 << self.W) - 1)) << (self.W * st * j))
    def low(self, k):
        key = ('low', k)
        if key not in self._memo: self._memo[key] = self.R * ((1 << (self.W - k)) - 1)
        return self._memo[key]
    def mask(self, axis, k, j):
        key = ('mask', axis, k, j)
        if key not in self._memo: self._memo[key] = self.low(k) & self.sel(axis, j)
        return self._memo[key]
    def halve(self, x, axis, side, up):
        W, n, st = self.W, self.shape[axis], self.stride(axis)
        d = n - 1
        Q = [x]
        for k in range(d):
            Q.append(Q[-1] + (Q[-1] >> (W * st))); self.ops += 2
        out = 0
        for j in range(n):
            k = j if side == 0 else d - j
            q = Q[k] + (self.R * ((1 << k) - 1) if up else 0)
            part = (q >> k) & self.mask(axis, k, 0 if side == 0 else j)
            out += part << (W * st * j) if side == 0 else part
            self.ops += 5 if up else 4
        return out
    def leafP(self, x):
        self.ops += 3
        return (x + self.R * ((1 << (self.W - 1)) - self.O)) & self.guard == self.guard
    def leafG(self, y):
        self.ops += 3
        return (y + self.R * ((1 << (self.W - 1)) - self.O)) & self.guard == 0
    def leafM(self, x, y, num, den):
        K = 1 << (self.B + 2)
        T = den * self.O + num * (K - self.O)
        assert T < (1 << (self.W - 1))
        self.ops += 7
        X = den * x + num * (self.R * K - y) + self.R * ((1 << (self.W - 1)) - T)
        return X & self.guard == self.guard

def simplest(lo, hi):
    """simplest fraction in [lo, hi] (Stern-Brocot), lo <= hi, lo >= 0"""
    if lo.denominator == 1 or int(lo) < lo and int(lo) + 1 <= hi:
        return Fraction(int(lo) if lo.denominator == 1 else int(lo) + 1)
    n = int(lo)
    if n + 1 <= hi: return Fraction(n + 1)
    r = simplest(1 / (hi - n), 1 / (lo - n))
    return n + 1 / r

def multiplier(p, g):
    lo, hi = Fraction(0), None
    for a, b in zip(p, g):
        if b > 0:
            if a < 0: return None
            hi = Fraction(a, b) if hi is None else min(hi, Fraction(a, b))
        elif b < 0:
            if a < 0: lo = max(lo, Fraction(a, b))
        elif a < 0: return None
    if hi is not None and lo > hi: return None
    return simplest(lo, hi if hi is not None else lo + 1)

def run(path, B, C, verbose=False):
    d, shape, p, g = load(path)
    E = Engine(shape, B, C)
    kp = max(max(abs(v) for v in p).bit_length() - B, 0)
    x = E.pack([v >> kp for v in p])                          # floor: lower bounds
    y = None
    if g is not None:
        kg = max(max(abs(v) for v in g).bit_length() - B, 0)
        y = E.pack([-((-v) >> kg) for v in g])                # ceil: upper bounds
    stats = dict(boxes=0, fail=0, P=0, G=0, M=0, bigmult=0)
    out = []
    def go(t, x, y):
        stats['boxes'] += 1
        if t == 'P' or t == 'G' or t[0] == 'M':
            if E.leafP(x): stats['P'] += 1; return 'P'
            if y is not None and E.leafG(y): stats['G'] += 1; return 'G'
            if y is not None:
                m = multiplier(E.unpack(x), E.unpack(y))
                if m is not None and max(m.numerator, m.denominator).bit_length() <= C and E.leafM(x, y, m.numerator, m.denominator):
                    stats['M'] += 1; return ['M', m.numerator, m.denominator]
                if m is not None: stats['bigmult'] += 1
            stats['fail'] += 1; return 'F'
        a = t[0]
        kids = []
        for side in (0, 1):
            kids.append(go(t[1 + side], E.halve(x, a, side, False), E.halve(y, a, side, True) if y is not None else None))
        return [a] + kids
    tree = go(d['tree'], x, y)
    stats.update(B=B, C=C, W=E.W, N=E.N, kp=kp, ops=E.ops, deposit_boxes=d['boxes'])
    return stats, tree, (x, y, kp)

if __name__ == '__main__':
    st, tree, _ = run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
    print(json.dumps(st))
