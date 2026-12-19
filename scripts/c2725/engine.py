"""Packed round-down Bernstein engine model (copied from BB7-T2f tools/model.py = T1a model): every op is one
Nat op of PackedBernstein.check (halve, leafP, leafG, leafM)."""
from fractions import Fraction

def rep(n, w):
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)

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
    def pack(self, vals):                     # vals: rounded integers in [-2^B, 2^B]
        x = 0
        for i, v in enumerate(vals):
            assert -self.O <= v <= self.O
            x |= (v + self.O) << (self.W * i)
        return x
    def unpack(self, x):
        m = (1 << self.W) - 1
        return [((x >> (self.W * i)) & m) - self.O for i in range(self.N)]
    def stride(self, axis):
        s = 1
        for n in self.shape[axis + 1:]: s *= n
        return s
    def sel(self, axis, j):
        n, st = self.shape[axis], self.stride(axis)
        outer = self.N // (n * st)
        return rep(outer, self.W * n * st) * ((rep(st, self.W) * ((1 << self.W) - 1)) << (self.W * st * j))
    def low(self, k):
        return self.R * ((1 << (self.W - k)) - 1)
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
            part = (q >> k) & (self.low(k) & self.sel(axis, 0 if side == 0 else j))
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

