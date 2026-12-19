"""Model of the homogenised Kronecker binding for one triple chart of a deposit file.

The chart polynomial is built as an expression tree (Ex) from the file's data, exactly along the
deposit's step_c_rows triple row, with rational constants n / prod_j DEN[j]^k_j.  hv(e) evaluates
it at one integer point: (v, ks, d) with
    v = prod_j DEN[j]^ks_j * prod_i (1 + beta_i)^d_i * E(beta / (1 + beta)),
so after lifting to the chart's degrees n_i the base-2^F digits of v + 2^(F-1) rep are the integers
C(n, k) b_k (b_k the Bernstein coefficients of prod DEN^ks * E on the unit cube).
Cross-checked against the deposit's own chart polynomial (sign.chart_polynomials, sign.bernstein).
usage: exmodel.py MARKED_DIR FILE.json TYPE FJ  (e.g. '0,0,0' '00-:0')"""
import sys, json, time
from fractions import Fraction
from math import comb, factorial, lcm
sys.path.insert(0, sys.argv[1])
import marked as M
import sign as S

DEN = [2, 3, 5, 7, 11, 13]


def factor(q):
    """q = n / prod DEN^k (k a tuple), n an integer, or raise."""
    q = Fraction(q)
    d, ks = q.denominator, []
    for b in DEN:
        k = 0
        while d % b == 0 and d > 1 and (b != 10 ** 6 or True):
            if d % b: break
            d //= b; k += 1
        ks.append(k)
    assert d == 1, q
    n = q * 1
    for b, k in zip(DEN, ks): n *= b ** k
    assert n.denominator == 1
    return int(n), tuple(ks)


class Ex:
    __slots__ = ('k', 'a', 'b', 'memo')
    def __init__(self, k, a=None, b=None):
        self.k, self.a, self.b, self.memo = k, a, b, None
    def __add__(self, o): return Ex('add', self, lift(o))
    __radd__ = __add__
    def __mul__(self, o): return Ex('mul', self, lift(o))
    __rmul__ = __mul__
    def __neg__(self): return Ex('mul', C(-1), self)
    def __sub__(self, o): return self + (-lift(o))
    def __rsub__(self, o): return lift(o) + (-self)
    def __pow__(self, n):
        r = C(1)
        for _ in range(n): r = r * self
        return r


def C(q):
    n, ks = factor(q)
    return Ex('c', n, ks)


def lift(o):
    return o if isinstance(o, Ex) else C(o)


def V(i): return Ex('v', i)


ZK = tuple(0 for _ in DEN)


def nodes(e, seen):
    if id(e) in seen: return
    seen.add(id(e))
    if e.k in ('add', 'mul'):
        nodes(e.a, seen); nodes(e.b, seen)


def hv(e, beta, stats):
    """(v, ks, d); memoised per node (the kernel caches shared subterms)."""
    if e.memo is not None: return e.memo
    if e.k == 'c':
        r = (e.a, e.b, (0, 0, 0))
    elif e.k == 'v':
        r = (beta[e.a], ZK, tuple(int(j == e.a) for j in range(3)))
    else:
        v1, k1, d1 = hv(e.a, beta, stats); v2, k2, d2 = hv(e.b, beta, stats)
        if e.k == 'mul':
            r = (v1 * v2, tuple(x + y for x, y in zip(k1, k2)), tuple(x + y for x, y in zip(d1, d2)))
        else:
            ks = tuple(max(x, y) for x, y in zip(k1, k2)); d = tuple(max(x, y) for x, y in zip(d1, d2))
            r = (up(v1, k1, d1, ks, d, beta) + up(v2, k2, d2, ks, d, beta), ks, d)
        stats['ops'] += 1
        stats['maxbits'] = max(stats['maxbits'], abs(r[0]).bit_length())
        stats['sumbits'] = stats.get('sumbits', 0) + abs(r[0]).bit_length()
    e.memo = r
    return r


def up(v, k, d, ks, dd, beta):
    for b, x, y in zip(DEN, k, ks): v *= b ** (y - x)
    for i in range(3): v *= (1 + beta[i]) ** (dd[i] - d[i])
    return v


def projected(K, x, y, z):
    H = [C(1), z - x * y]
    for k in range(1, K):
        H.append(((2 * k + 1) * (z - x * y) * H[k] - k * (1 - x * x) * (1 - y * y) * H[k - 1]) * Fraction(1, k + 1))
    return H[:K + 1]


def poly(var, coeffs):
    cs = [int(a) for a in coeffs]
    while len(cs) > 1 and cs[-1] == 0: cs.pop()
    if not cs: return C(0)
    r = C(cs[-1])
    for a in reversed(cs[:-1]): r = r * var + C(a)
    return r


def chart_row(cert, t, F, J):
    ps = chart_pieces(cert, t, F, J)
    R = ps[0][1]
    for _, e in ps[1:]: R = R + e
    return R, None


def chart_pieces(cert, t, F, J):
    """The deposit's row R_t - L_t on the chart (F, J) as an Ex in s/t variables z_0, z_1, z_2."""
    n = cert.n
    free = [a for a in range(3) if F[a] is None]
    k = len(free)
    nonJ = [e for e in range(3) if e not in J]
    h = [cert.h[r] for r in t]
    U = []
    for a in range(3):
        U.append(C(0) if F[a] == 0 else C(h[a]) if F[a] == 1 else C(h[a]) * V(free.index(a)))
    sides = [(0, 1), (0, 2), (1, 2)]
    X = []
    for e, (i, j) in enumerate(sides):
        capu = C(cert.b[t[i]][t[j]]) + C(cert.w[t[i]][t[j]]) * U[i] + C(cert.w[t[j]][t[i]]) * U[j]
        X.append(capu if e in J else -1 + V(k + nonJ.index(e)) * (capu + 1))
    kmax = max([len(cert.root[a][r]) - 1 for a in range(2) for r in range(cert.c)] + [1])
    N = cert.count(t)
    R = C(-cert.upper[t])
    for r in sorted(set(t)):
        R = R - C(Fraction(cert.marg[t, r], t.count(r))) * sum((U[a] for a in range(3) if t[a] == r), C(0))
    tsides = [(t[i], t[j]) for i, j in sides]

    def moved(p, var, ui, uj):
        if p[0] == p[1]:
            return poly(var, cert.flow[t, p, 0]) + poly(var, cert.flow[t, p, 1]) * (ui + uj) * Fraction(1, 2)
        return poly(var, cert.flow[t, p, 0]) + poly(var, cert.flow[t, p, 1]) * ui + poly(var, cert.flow[t, p, 2]) * uj
    for e, (i, j) in enumerate(sides):
        p, l = tsides[e], 3 - i - j
        part = Fraction(1, tsides.count(p))
        R = R - C(part) * (moved(p, X[e], U[i], U[j]) + C(n[t[l]] - p.count(t[l])) * poly(X[e], cert.edge[p]) * U[l])
    pieces = [('moved', R)]
    for i in range(3):
        j, l = [a for a in range(3) if a != i]
        ej, el, eo = i + j - 1, i + l - 1, j + l - 1
        H = projected(kmax, X[ej], X[el], X[eo])
        om0 = C(1) if F[i] == 0 else C(0) if F[i] == 1 else 1 - V(free.index(i))
        for a, om in ((0, om0), (1, U[i])):
            R = C(0)
            for kk, Mx in enumerate(cert.root[a][t[i]]):
                Bj, Bl = cert.block[a, t[i], kk, t[j]], cert.block[a, t[i], kk, t[l]]
                if Bj and Bl:
                    # bilinear: sum_e1 X^e1 (sum_e2 M Y^e2), Horner in both
                    outer = None
                    for e1 in reversed(range(len(Bj))):
                        inner = poly(X[el], [Mx[Bj[e1]][bl] for bl in Bl])
                        outer = inner if outer is None else outer * X[ej] + inner
                    R = R + C(2 * N) * om * H[kk] * outer
            pieces.append(('root%d_a%d' % (i, a), R))
    return pieces


def main():
    cert = M.Certificate(json.load(open(sys.argv[2])))
    t = tuple(int(v) for v in sys.argv[3].split(','))
    fs, js = sys.argv[4].split(':')
    F = [None if ch == '-' else (0 if ch == '0' else 1) for ch in fs]
    J = tuple(int(v) for v in js.split(',')) if js else ()
    t0 = time.time()
    R, X = chart_row(cert, t, F, J)
    seen = set(); nodes(R, seen)
    print('nodes', len(seen), 'build %.1f s' % (time.time() - t0))
    # the deposit's own chart polynomial, for the shape and the cross-check
    C_, rows = M.step_c_rows(cert)
    piece = next(p for p in M.rows_base(cert, rows) if p.name == 'type %s' % (t,))
    free = [a for a in range(3) if F[a] is None]
    par = []
    for a in range(3):
        hh = piece.polytope[a][1]
        if F[a] == 0: par.append({(0,) * len(free): Fraction(0)})
        elif F[a] == 1: par.append({(0,) * len(free): Fraction(hh)})
        else: par.append({(0,) * len(free): Fraction(0), tuple(int(j == free.index(a)) for j in range(len(free))): Fraction(hh)})
    nv, P, G = S.chart_polynomials(piece, par, J)
    deg = [int(d) for d in P.degrees()]
    gdeg = [int(d) for d in G.degrees()]
    deg = [max(a, b) for a, b in zip(deg, gdeg)]
    shape = [d + 1 for d in deg]
    # first pass: degrees and scale from a small base
    stats = {'ops': 0, 'maxbits': 0}
    _, ks, d = hv(R, [3, 5, 7], stats)
    print('ex degrees', d, 'deposit degrees', deg, 'scale exps', ks)
    assert all(a <= b for a, b in zip(d, deg))
    # absolute bound: evaluate |e| at beta = 1 -> sum of |C(n,k) b_k| upper bound
    def absify(e, memo={}):
        if id(e) in memo: return memo[id(e)]
        if e.k == 'c': r = Ex('c', abs(e.a), e.b)
        elif e.k == 'v': r = e
        else: r = Ex(e.k, absify(e.a), absify(e.b))
        memo[id(e)] = r; return r
    A = absify(R)
    st2 = {'ops': 0, 'maxbits': 0}
    va, ka, da = hv(A, [1, 1, 1], st2)
    va = up(va, ka, da, ks, deg, [1, 1, 1])
    F_ = va.bit_length() + 2
    print('bound bits', va.bit_length(), 'F', F_)
    # clear memo, evaluate at the packing point
    for e in [R]:
        pass
    def clear(e, seen=set()):
        if id(e) in seen: return
        seen.add(id(e)); e.memo = None
        if e.k in ('add', 'mul'): clear(e.a); clear(e.b)
    clear(R)
    beta = [2 ** (F_ * shape[1] * shape[2]), 2 ** (F_ * shape[2]), 2 ** F_]
    st3 = {'ops': 0, 'maxbits': 0}
    t1 = time.time()
    v, ks2, d2 = hv(R, beta, st3)
    v = up(v, ks2, d2, ks, deg, beta)
    print('eval %.2f s, ops %d, max bits %d, final bits %d, sum of result sizes %.0f MB' % (time.time() - t1, st3['ops'], st3['maxbits'], v.bit_length(), st3['sumbits'] / 8e6))
    Ncells = shape[0] * shape[1] * shape[2]
    off = sum(2 ** (F_ - 1) << (F_ * m) for m in range(Ncells))
    Q = v + off
    digs = [((Q >> (F_ * m)) & ((1 << F_) - 1)) - 2 ** (F_ - 1) for m in range(Ncells)]
    # cross-check against the deposit Bernstein tensor of -P? We built R = row - L (= deposit P).
    scale = 1
    for b, k in zip(DEN, ks): scale *= b ** k
    # deposit: bernstein(P, shape) = Lcm * lcd * b_k ; ours: digs = scale * C(n,k) * b_k
    T = S.bernstein(P, shape)
    dd = P.to_dict(); lcd = 1
    for c in dd.values(): lcd = lcm(lcd, int(c.q))
    Ls = [lcm(*[comb(n_, k_) for k_ in range(n_ + 1)]) if n_ > 0 else 1 for n_ in deg]
    # piece.poly is rows[t] times the lcd of its coefficients: compare up to that positive factor
    d0 = rows[t].to_dict(); den = 1
    for c in d0.values(): den = lcm(den, int(c.q))
    bad = 0
    m = 0
    for i in range(shape[0]):
        for j in range(shape[1]):
            for l in range(shape[2]):
                cnk = comb(deg[0], i) * comb(deg[1], j) * comb(deg[2], l)
                # b_k from deposit: T / (Ls_prod * lcd)
                lhs = Fraction(digs[m], scale * cnk)
                rhs = Fraction(int(T[m]), Ls[0] * Ls[1] * Ls[2] * lcd * den)
                if lhs != rhs:
                    if bad < 3: print('cell', (i, j, l), lhs, rhs, float(lhs / rhs) if rhs else None)
                    bad += 1
                m += 1
    print('cells', Ncells, 'mismatches', bad, 'digit bits max', max(abs(x) for x in digs).bit_length())


if __name__ == "__main__":
    main()
