"""BB7-T2a rung 3: one triple chart (F, J) of the Jaswal 27-25 file -> Lean modules, restart-proof.

usage: gen_c2725.py MARKED_DIR FILE.json TYPE FJ OUTROOT [--B 40] [--C 20] [--S 400] [--plant KIND]
  TYPE '0,0,1', FJ like '0-h:0' (F per mark: 0 / h / - free; J = tight sides).

Per chart it writes OUTROOT/<cid>/ (module prefix MOD below):
  Ex.lean   the pieces as Ex trees (shared nodes), cfg (engine), cfgP (pieces), G (Gram terms)
  B<j>.lean one `bindH cfgP P e_j KS F_j kp x_j = true` per piece (x_j = floor root of the piece)
  T<i>.lean one `check cfg pc_i hx_i hy_i = true` per piece of the engine tree (own literal start)
  Top.lean  root x, y, halve edges to the tree pieces, sumOK/okB/fits/bindUp, and the chart theorem
            (sound_pieces): on [0,1]^3 where Terms.ev G z >= 0, the sum of the pieces' ev is >= 0.
  plan.json what was generated (sizes, F, kp, boxes), for the driver.
Big numerals are balanced `cat k a b = a * 2 ^ k + b` trees of 320-bit chunks (T2f encoder), defs
holding them are noncomputable. Comparisons in the kernel go through bindH's Nat.ble.

The piece expressions come from exmodel.chart_pieces (deposit structure, file h'); a later switch
reads them from a Lean #eval dump of the sibling thread's rowPieces (same Ex syntax).
PLANT: 'leaf' flips one leaf of the last tree piece (P<->G); 'field' raises one field of x_0."""
import sys, os, json, hashlib, argparse
from fractions import Fraction
from math import factorial, comb, lcm
from itertools import combinations
sys.setrecursionlimit(1000000)
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

ap = argparse.ArgumentParser()
ap.add_argument('marked'); ap.add_argument('file'); ap.add_argument('typ'); ap.add_argument('fj')
ap.add_argument('outroot')
ap.add_argument('--B', type=int, default=40)
ap.add_argument('--C', type=int, default=20)
ap.add_argument('--S', type=int, default=400, help='max boxes per tree piece')
ap.add_argument('--plant', default='')
ap.add_argument('--bind', default='lit', help='lit: Ex literals; direct: bind rowPieces itself (needs --dump)')
ap.add_argument('--dump', default='', help='Lean dump (Dump2725.lean) to read pieces and chart cosines from')
ap.add_argument('--bindS', action='store_true', help='B modules check bindHS (shift powers; past the kernel Nat.pow cap)')
ap.add_argument('--mod', default='MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Triples.C2725')
args = ap.parse_args()
sys.argv = [sys.argv[0], args.marked]          # exmodel reads argv[1] for the checker path
import exmodel as X
import engine as EN

P = X.DEN  # replaced by the dump's P below when --dump
cert = X.M.Certificate(json.load(open(args.file)))
fsha = hashlib.sha256(open(args.file, 'rb').read()).hexdigest()
t = tuple(int(v) for v in args.typ.split(','))
fs, js = args.fj.split(':')
F = [None if ch == '-' else (0 if ch == '0' else 1) for ch in fs]
J = tuple(int(v) for v in js.split(',')) if js else ()
k = sum(f is None for f in F)
assert len(J) == k
cid = 't%s_%s_j%s' % (''.join(map(str, t)), fs.replace('-', 'm'), ''.join(map(str, J)) or 'n')
CID = cid[0].upper() + cid[1:]
CIDQ = 'T%s_%s_j%s' % (''.join(map(str, t)), fs.replace('-', 'm'), ''.join(map(str, J)) or 'n')
OUT = os.path.join(args.outroot, CID)
os.makedirs(OUT, exist_ok=True)
MOD = args.mod + '.' + CID
NS = 'D4Packing.C2725.' + CID

# ---------- pieces (negated: target is >= 0) ----------
DUMPED = None
if args.dump:
    # pieces and chart cosines exactly as Lean computes them (rowPieces / chartX through QE.toEx P)
    HC = {}
    def hc(key, mk):
        if key not in HC: HC[key] = mk()
        return HC[key]
    def parse(toks):
        stack = []
        for tok in reversed(toks):
            if tok[0] == 'C':
                _, nn, ks = tok
                stack.append(hc(('c', nn, ks), lambda: X.Ex('c', nn, ks)))
            elif tok[0] == 'V':
                stack.append(hc(('v', tok[1]), lambda: X.Ex('v', tok[1])))
            else:
                a_ = stack.pop(); b_ = stack.pop()
                kk = 'add' if tok[0] == 'A' else 'mul'
                stack.append(hc((kk, id(a_), id(b_)), lambda: X.Ex(kk, a_, b_)))
        assert len(stack) == 1
        return stack[0]
    def tokens(sx):
        w_ = sx.split(' '); i_ = 0; out_ = []
        while i_ < len(w_):
            if w_[i_] == 'C':
                out_.append(('C', int(w_[i_ + 1]), tuple(int(v) for v in w_[i_ + 2].split(',')))); i_ += 3
            elif w_[i_] == 'V':
                out_.append(('V', int(w_[i_ + 1]))); i_ += 2
            else:
                out_.append((w_[i_],)); i_ += 1
        return out_
    want = CIDQ
    DP, DL, DX = {}, None, {}
    with open(args.dump) as fh:
        for line in fh:
            if line.startswith('P\t'):
                PL = [int(v) for v in line.split('\t')[1].strip()[1:-1].split(',')]
                continue
            c_, kind, idx, body = line.rstrip('\n').split('\t', 3)
            if c_ != want: continue
            if kind == 'L': DL = body
            elif kind == 'piece': DP[int(idx)] = parse(tokens(body))
            elif kind == 'X': DX[int(idx)] = parse(tokens(body))
    assert DP and len(DX) == 3, 'chart %s not in dump' % want
    X.DEN = PL
    X.ZK = tuple(0 for _ in PL)
    P = PL
    pieces = [('p%d' % j, DP[j]) for j in sorted(DP)]
    DUMPED = dict(L=DL, X=[DX[0], DX[1], DX[2]], P=PL)
else:
    pieces = [(nm, X.Ex('mul', X.C(-1), e)) for nm, e in X.chart_pieces(cert, t, F, J)]


def clear(e, seen):
    if id(e) in seen: return
    seen.add(id(e)); e.memo = None
    if e.k in ('add', 'mul'): clear(e.a, seen); clear(e.b, seen)


def clear_all():
    s = set()
    for _, e in pieces: clear(e, s)


info = []
for nm, e in pieces:
    clear_all()
    _, ks, d = X.hv(e, [3, 5, 7], {'ops': 0, 'maxbits': 0})
    info.append((ks, d))
clear_all()
KS = tuple(max(i[0][j] for i in info) for j in range(len(P)))


# ---------- Gram polynomial on the chart (exact, small) ----------
def expand(e, memo):
    """Ex -> {(i,j,l): Fraction}, only for the small Gram expression"""
    if id(e) in memo: return memo[id(e)]
    if e.k == 'c':
        dd = 1
        for p, kk in zip(P, e.b): dd *= p ** kk
        r = {(0, 0, 0): Fraction(e.a, dd)}
    elif e.k == 'v':
        m = [0, 0, 0]; m[min(e.a, 2)] = 1; r = {tuple(m): Fraction(1)}
    elif e.k == 'add':
        r = dict(expand(e.a, memo))
        for kk, v in expand(e.b, memo).items(): r[kk] = r.get(kk, 0) + v
    else:
        r = {}
        for k1, v1 in expand(e.a, memo).items():
            for k2, v2 in expand(e.b, memo).items():
                kk = tuple(a + b for a, b in zip(k1, k2)); r[kk] = r.get(kk, 0) + v1 * v2
    r = {kk: v for kk, v in r.items() if v}
    memo[id(e)] = r
    return r


def chart_X():
    """the chart point's cosines, as in exmodel.chart_pieces"""
    free = [a for a in range(3) if F[a] is None]
    nonJ = [e for e in range(3) if e not in J]
    h = [cert.h[r] for r in t]
    U = [X.C(0) if F[a] == 0 else X.C(h[a]) if F[a] == 1 else X.C(h[a]) * X.V(free.index(a)) for a in range(3)]
    Xs = []
    for e, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
        capu = X.C(cert.b[t[i]][t[j]]) + X.C(cert.w[t[i]][t[j]]) * U[i] + X.C(cert.w[t[j]][t[i]]) * U[j]
        Xs.append(capu if e in J else -1 + X.V(k + nonJ.index(e)) * (capu + 1))
    return Xs


Xs = DUMPED['X'] if DUMPED else chart_X()
gram_ex = 1 + 2 * Xs[0] * Xs[1] * Xs[2] - Xs[0] * Xs[0] - Xs[1] * Xs[1] - Xs[2] * Xs[2]
gpoly = expand(gram_ex, {})
gl = 1
for v in gpoly.values(): gl = lcm(gl, v.denominator)
gint = {kk: int(v * gl) for kk, v in gpoly.items()}
gdeg = [max([kk[a] for kk in gint] + [0]) for a in range(3)]

n = [max([i[1][a] for i in info] + [gdeg[a], 1]) for a in range(3)]      # chart degrees
shape = [v + 1 for v in n]
N = shape[0] * shape[1] * shape[2]
fa = [[factorial(kk) * factorial(nn - kk) for kk in range(nn + 1)] for nn in n]
fac = [fa[0][i] * fa[1][j] * fa[2][l] for i in range(shape[0]) for j in range(shape[1]) for l in range(shape[2])]

absmemo = {}


def absify(e):
    if id(e) in absmemo: return absmemo[id(e)]
    r = X.Ex('c', abs(e.a), e.b) if e.k == 'c' else e if e.k == 'v' else X.Ex(e.k, absify(e.a), absify(e.b))
    absmemo[id(e)] = r
    return r


res = []
for (nm, e), (ks, d) in zip(pieces, info):
    clear_all()
    ae = absify(e)
    va, ka, da = X.hv(ae, [1, 1, 1], {'ops': 0, 'maxbits': 0})
    FB = X.up(va, ka, da, KS, n, [1, 1, 1]).bit_length() + 2
    beta = [2 ** (FB * shape[1] * shape[2]), 2 ** (FB * shape[2]), 2 ** FB]
    clear_all(); s = set(); clear(ae, s)
    v, k2, d2 = X.hv(e, beta, {'ops': 0, 'maxbits': 0})
    V = X.up(v, k2, d2, KS, n, beta)
    Q = V + (2 ** (FB - 1)) * sum(1 << (FB * m) for m in range(N))
    assert Q >= 0
    dg = [((Q >> (FB * m)) & ((1 << FB) - 1)) - 2 ** (FB - 1) for m in range(N)]
    res.append((nm, e, FB, [f * xx for f, xx in zip(fac, dg)]))
clear_all()

# ---------- roots: floors per piece, summed ----------
B, Cm = args.B, args.C
tot = [sum(r[3][m] for r in res) for m in range(N)]
kp = 0
while True:
    fl = [[v >> kp for v in r[3]] for r in res]
    sm = [sum(f[m] for f in fl) for m in range(N)]
    if max(abs(v) for v in sm) <= 2 ** B: break
    kp += 1
BP = max(max(abs(v) for v in f) for f in fl).bit_length() + 1
OP = 2 ** BP
WP = BP + 5            # four empty top bits per field: up to 16 pieces add without carries (sumOKP)
E = EN.Engine(shape, B, Cm)
x = E.pack(sm)
xs = []
for f in fl:
    assert all(0 <= v + OP < 2 ** WP for v in f)
    xs.append(sum((v + OP) << (WP * m) for m, v in enumerate(f)))

# ---------- Gram terms, Lean's conv/rt, y ----------
# one Term per monomial: (coef, e_{i}, e_{j}, e_{l}) with e_a the unit list of length a+1
terms = [(c, kk) for kk, c in sorted(gint.items())]


def bcoef(nn, q, i):
    return sum(comb(i, j) * factorial(j) * factorial(nn - j) * q[j] for j in range(min(i, len(q) - 1) + 1)
               if j < len(q))


def unit(a): return [0] * a + [1]


def bvec(nn, q): return [bcoef(nn, q, i) for i in range(nn + 1)]


conv = [(c, bvec(n[0], unit(kk[0])), bvec(n[1], unit(kk[1])), bvec(n[2], unit(kk[2]))) for c, kk in terms]
grt = [sum(c * u[i] * vv[j] * w[l] for c, u, vv, w in conv)
       for i in range(shape[0]) for j in range(shape[1]) for l in range(shape[2])]
kg = max(max(abs(v) for v in grt).bit_length() - B, 0)
gceil = [-((-v) >> kg) for v in grt]
y = E.pack(gceil)
gbnd = sum(abs(c) * max(map(abs, u)) * max(map(abs, vv)) * max(map(abs, w)) for c, u, vv, w in conv)
FG = gbnd.bit_length() + 2

# ---------- engine tree (own adaptive search on x, y) ----------
live = [a for a in range(3) if shape[a] > 1]
stats = dict(boxes=0, P=0, G=0, M=0, fail=0)


def leaf(xx, yy):
    if E.leafP(xx): return 'P'
    if E.leafG(yy): return 'G'
    m = EN.multiplier(E.unpack(xx), E.unpack(yy))
    if m is not None and max(m.numerator, m.denominator).bit_length() <= Cm and \
            E.leafM(xx, yy, m.numerator, m.denominator):
        return ['M', m.numerator, m.denominator]
    return None


def search(xx, yy, depth):
    stats['boxes'] += 1
    lf = leaf(xx, yy)
    if lf is not None:
        stats[lf if isinstance(lf, str) else 'M'] += 1
        return lf
    if depth >= 30:
        stats['fail'] += 1
        return 'F'
    a = live[depth % len(live)]
    return [a] + [search(E.halve(xx, a, s_, False), E.halve(yy, a, s_, True), depth + 1) for s_ in (0, 1)]


tree = search(x, y, 0)
if stats['fail']:
    json.dump(dict(cid=cid, status='FAIL', stats=stats, B=B, C=Cm), open(os.path.join(OUT, 'plan.json'), 'w'))
    print(json.dumps(dict(cid=cid, status='FAIL', stats=stats)))
    sys.exit(2)


def isn(tt): return isinstance(tt, list) and tt[0] != 'M'
def boxes(tt): return 1 + boxes(tt[1]) + boxes(tt[2]) if isn(tt) else 1


# cut: top nodes get literals; pieces <= S boxes
tops, tpieces = [], []           # tops: (id, axis, xlit, ylit, kids as ('T', i) or ('N', id))


def cut(tt, xx, yy):
    if boxes(tt) <= args.S or not isn(tt):
        tpieces.append((tt, xx, yy)); return ('T', len(tpieces) - 1)
    me = len(tops); tops.append(None)
    a = tt[0]
    kids = [cut(tt[1 + s_], E.halve(xx, a, s_, False), E.halve(yy, a, s_, True)) for s_ in (0, 1)]
    tops[me] = (me, a, xx, yy, kids)
    return ('N', me)


rootref = cut(tree, x, y)
if args.plant == 'leaf':
    tt, hx, hy = tpieces[-1]
    def last(u):
        if isn(u): return [u[0], u[1], last(u[2])]
        return 'G' if u == 'P' else 'P'
    tpieces[-1] = (last(tt), hx, hy)
if args.plant == 'field':
    xs[0] += 1 << (WP * (N // 2))


# ---------- Lean emission ----------
def wrap(s, w=96, ind='    '):
    out, line = [], ''
    for tok in s.split(' '):
        if line and len(line) + 1 + len(tok) > w:
            out.append(line); line = ind + tok
        else:
            line = tok if not line else line + ' ' + tok
    out.append(line)
    return '\n'.join(out)


def lit(v):
    """balanced cat tree of 320-bit chunks (T2f)"""
    assert v >= 0
    if v < 2 ** 320: return '0x%x' % v
    h = '%x' % v; h = '0' * (-len(h) % 80) + h
    ch = ['0x' + h[i:i + 80] for i in range(0, len(h), 80)]
    def bal(lo, hi):
        if hi - lo == 1: return ch[lo]
        m = (lo + hi) // 2
        return '(cat %d %s %s)' % (320 * (hi - m), bal(lo, m), bal(m, hi))
    return wrap(bal(0, len(ch)), 98)


def lt(tt):
    if tt == 'P': return '.P'
    if tt == 'G': return '.G'
    if tt[0] == 'M': return '(.M %d %d)' % (tt[1], tt[2])
    return '(.node %d %s %s)' % (tt[0], lt(tt[1]), lt(tt[2]))


HDR = '''/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

%(imports)s

/-!
# Jaswal 27-25, triple chart `%(cid)s`: %(what)s

Chart `F = %(fs)s`, `J = %(js)s` of triple type `%(t)s` of the deposit file
`certificates/pairs/27-25/two_class.json` (sha256 `%(sha)s`) of M. Jaswal, *The sphere packing
problem in dimension 4*, data deposit `sphere-packing-dimension-4-data`
(doi:10.5281/zenodo.25255648; certificates CC BY 4.0, checker MIT). Generated by
`gen_c2725.py`; no number was typed.
-/

@[expose] public section

set_option maxRecDepth 100000
set_option Elab.async false

namespace %(ns)s

open PackedBernstein PackedBernstein.Hom
'''


def header(what, imports):
    h = HDR % dict(imports=imports, cid=cid, what=what, fs=fs, js=list(J), t=t, sha=fsha, ns=NS)
    if args.bind == 'direct':
        h += ('open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx\n'
              'open D4Packing.CasePairs.Ordinary.F27_25\n')
    return h


files = {}
# Ex.lean
keys, names, lines = {}, {}, []


def emit(e):
    if id(e) in names: return names[id(e)]
    key = ('c', e.a, e.b) if e.k == 'c' else ('v', e.a) if e.k == 'v' else (e.k, emit(e.a), emit(e.b))
    if key not in keys:
        nm = 'n%d' % len(keys); keys[key] = nm
        body = ('.c (%d) [%s]' % (key[1], ', '.join(map(str, key[2]))) if key[0] == 'c' else
                '.v %d' % key[1] if key[0] == 'v' else '.%s %s %s' % key)
        lines.append(wrap('noncomputable def %s : Ex := %s' % (nm, body), 98))
    names[id(e)] = keys[key]
    return keys[key]


DIRECT = args.bind == 'direct'
assert not DIRECT or DUMPED
tops_e = [emit(e) for _, e in pieces] if not DIRECT else None
old_P = "/-- The denominators' primes. -/\ndef P : List ℕ := [%s]\n" % ', '.join(map(str, P))
ORD = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary'
L = [header('the pieces, layouts and Gram terms',
            'public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom' if not DIRECT else
            'public import %s.Data.F27_25\npublic import %s.TripleEx' % (ORD, ORD))]

L.append('/-- `a` above `k` bits of `b`: the big literals are balanced trees of 320-bit chunks. -/')
L.append('def cat (k a b : Nat) : Nat := a * 2 ^ k + b\n')
L.append('/-- The engine layout of the chart, sizes %s. -/' % '×'.join(map(str, shape)))
L.append('def cfg : Cfg := ⟨%d, 2 ^ %d, %d, %d, %d, %d⟩\n' % (E.W, B, B, *shape))
L.append('/-- The layout of the pieces\' roots. -/')
L.append('def cfgP : Cfg := ⟨%d, 2 ^ %d, %d, %d, %d, %d⟩\n' % (WP, BP, BP, *shape))
if DIRECT:
    L.append('/-- The encoding base: the numerators of `ū`, then small primes. -/')
    L.append('def P : List ℕ := [(ubar 0).num.natAbs, (ubar 1).num.natAbs, 2, 3, 5, 7, 11, 13]\n')
    L.append('theorem P_eq : P = [%s] := by decide +kernel\n' % ', '.join(map(str, P)))
    L.append('/-- `10⁶`, the file\'s unit. -/\ndef E : ℚ := 1000000\n')
    L.append('/-- The triple type. -/\ndef t : Fin 2 × Fin 2 × Fin 2 := (%d, %d, %d)\n' % t)
    ti = ['%d' % v for v in t]
    L.append('/-- The bound of the type\'s row. -/\ndef L0 : ℚ := %s\n' % (
        '(%s : ℚ)' % DUMPED['L'] if '/' not in DUMPED['L'] else '((%s : ℤ) / (%s : ℤ) : ℚ)' % tuple(DUMPED['L'].split('/'))))
    L.append('/-- The file\'s mark box of the positions. -/')
    L.append('def hA : Fin 3 → ℚ := ![%s]\n' % ', '.join('hF[%s]! / E' % v for v in ti))
    L.append('/-- The caps of the sides `01`, `02`, `12`. -/')
    L.append('def b : Fin 3 → ℚ := ![%s]\n' % ', '.join('(bF[%s]!)[%s]! / E' % pr for pr in
                                                          [(ti[0], ti[1]), (ti[0], ti[2]), (ti[1], ti[2])]))
    L.append('/-- The slopes, in the layout of `wrow`. -/')
    L.append('def w : Fin 3 → Fin 3 → ℚ :=\n  wrow %s\n' % wrap(' '.join('((wF[%s]!)[%s]! / E)' % pr for pr in
             [(ti[0], ti[1]), (ti[1], ti[0]), (ti[0], ti[2]), (ti[2], ti[0]), (ti[1], ti[2]), (ti[2], ti[1])]), 94))
    fl = {None: 'none', 0: 'some false', 1: 'some true'}
    L.append('/-- The chart\'s marks. -/\ndef F : Fin 3 → Option Bool := ![%s]\n' % ', '.join(fl[f] for f in F))
    L.append('/-- The chart\'s tight sides. -/\ndef J : Finset (Fin 3) := %s\n' % (
        '{%s}' % ', '.join(map(str, J)) if J else '∅'))
    L.append('/-- The pieces of the row on the chart. -/')
    L.append('noncomputable def ps : List Ex := (rowPieces tab ubar t L0 hA b w F J).map (QE.toEx P)\n')
else:
    L.append(old_P)
L.append('/-- The cleared denominator\'s exponents. -/\ndef KS : List ℕ := [%s]\n' % ', '.join(map(str, KS)))
if not DIRECT:
    L.append('-- The nodes of the pieces (shared subterms are shared definitions).')
    L.extend(lines)
    L.append('')
    for (nm, _), te in zip(pieces, tops_e):
        L.append('/-- Piece `%s`. -/\nnoncomputable abbrev e_%s : Ex := %s\n' % (nm, nm, te))
else:
    for j, (nm, _) in enumerate(pieces):
        L.append('/-- Piece %d. -/\nnoncomputable abbrev e_%s : Ex := ps.getD %d (.v 0)\n' % (j, nm, j))


def tl(q): return '[%s]' % ', '.join(map(str, q))


L.append('/-- The Gram determinant at the chart point, times %d, as terms. -/' % gl)
L.append('def G : List Term := [\n  ' + ',\n  '.join('(%d, %s, %s, %s)' % (c, tl(unit(kk[0])), tl(unit(kk[1])),
                                                                  tl(unit(kk[2]))) for c, kk in terms) + ']\n')
L.append('end %s\n' % NS)
files['Ex'] = '\n'.join(L)

for j, ((nm, _), xj, r) in enumerate(zip(pieces, xs, res)):
    L = [header('binding of piece `%s`' % nm, 'public import %s.Ex' % MOD +
                ('\npublic import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHomBig' if args.bindS else ''))]
    L.append('/-- The floor root of piece `%s` at `2 ^ %d`, fields moved up by `2 ^ %d`. -/' % (nm, kp, BP))
    L.append('noncomputable def x_%s : Nat :=\n  %s\n' % (nm, lit(xj)))
    L.append(('theorem bind_%s : bindH cfgP P e_%s KS %d %d x_%s = true :=\n  bindH_of_S (by decide +kernel)\n'
              if args.bindS else
              'theorem bind_%s : bindH cfgP P e_%s KS %d %d x_%s = true := by\n  decide +kernel\n')
             % (nm, nm, r[2], kp, nm))
    L.append('end %s\n' % NS)
    files['B%d' % j] = '\n'.join(L)

for i, (tt, hx, hy) in enumerate(tpieces):
    L = [header('engine tree piece %d' % i, 'public import %s.Ex' % MOD)]
    L.append('/-- Start data (lower bounds of the pieces\' sum). -/\nnoncomputable def hx : Nat :=\n  %s\n' % lit(hx))
    L.append('/-- Start data (upper bounds of the Gram terms). -/\nnoncomputable def hy : Nat :=\n  %s\n' % lit(hy))
    L.append('/-- The tree piece (%d boxes). -/\ndef pc : Tree :=\n  %s\n' % (boxes(tt), wrap(lt(tt))))
    L.append('theorem ok : check cfg pc hx hy = true := by\n  decide +kernel\n')
    L.append('end %s\n' % NS)
    files['T%d' % i] = '\n'.join(L).replace('namespace %s\n' % NS, 'namespace %s.T%d\n' % (NS, i)).replace(
        'end %s\n' % NS, 'end %s.T%d\n' % (NS, i))

# S / Y / N / Top modules
COMMON = 'public import %s.Common' % args.mod
pcs_s = ', '.join('(e_%s, %d, x_%s)' % (nm, r[2], nm) for (nm, _), r in zip(pieces, res))
# x, y and the pieces list live in X.lean (small module, imported by S, N, Top)
imp = '\n'.join(['public import %s.Ex' % MOD] + ['public import %s.B%d' % (MOD, j) for j in range(len(pieces))])
L = [header('the root of the tree and the Gram root', imp)]
L.append("/-- The root of the tree: the pieces' floor roots summed field by field. -/")
L.append('noncomputable def x : Nat :=\n  %s\n' % lit(x))
L.append('/-- The Gram root, rounded up at `2 ^ %d`. -/' % kg)
L.append('noncomputable def y : Nat :=\n  %s\n' % lit(y))
L.append('/-- The pieces with their digit widths and roots. -/')
L.append('noncomputable def pcs : List (Ex × ℕ × ℕ) :=\n  %s\n' % wrap('[' + pcs_s + ']', 98))
L.append('end %s\n' % NS)
files['X'] = '\n'.join(L)

L = [header('the root sum and the ranges', 'public import %s.X\n%s' % (MOD, COMMON))]
L.append('theorem hsumP : D4Packing.C2725.sumOKP cfg cfgP x (pcs.map fun q => q.2.2) = true := by\n  decide +kernel\n')
L.append('theorem hsum : sumOK cfg cfgP x (pcs.map fun q => q.2.2) = true :=\n  D4Packing.C2725.sumOKP_sumOK hsumP\n')
L.append('theorem hx_ok : cfg.okB x = true :=\n  D4Packing.C2725.okBD_okB (by decide +kernel)\n')
L.append('theorem hy_ok : cfg.okB y = true :=\n  D4Packing.C2725.okBD_okB (by decide +kernel)\n')
L.append('theorem hG : Terms.fits cfg G = true := by decide +kernel\n')
L.append('theorem hbG : bindUp cfg y %d %d (Terms.conv cfg G) = true :=\n  D4Packing.C2725.bindUpD_bindUp (by decide +kernel)\n' % (kg, FG))
L.append('end %s\n' % NS)
files['S'] = '\n'.join(L)

imp = '\n'.join(['public import %s.X' % MOD, COMMON] + ['public import %s.T%d' % (MOD, i) for i in range(len(tpieces))])
L = [header('the engine tree from its pieces', imp)]
for (me, a, xx, yy, kids) in tops[1:]:
    L.append('noncomputable def nx%d : Nat :=\n  %s\n' % (me, lit(xx)))
    L.append('noncomputable def ny%d : Nat :=\n  %s\n' % (me, lit(yy)))


def ref_tree(r):
    return ('%s.T%d.pc' % (NS, r[1])) if r[0] == 'T' else 'tree%d' % r[1]


def ref_x(r): return ('%s.T%d.hx' % (NS, r[1])) if r[0] == 'T' else ('x' if r[1] == 0 else 'nx%d' % r[1])
def ref_y(r): return ('%s.T%d.hy' % (NS, r[1])) if r[0] == 'T' else ('y' if r[1] == 0 else 'ny%d' % r[1])


for (me, a, xx, yy, kids) in reversed(tops):
    L.append('/-- Top node %d of the tree. -/\ndef tree%d : Tree := .node %d %s %s\n'
             % (me, me, a, ref_tree(kids[0]), ref_tree(kids[1])))
    for s_ in (0, 1):
        L.append('theorem hx%d_%d : halve cfg %d %d false %s = %s := by decide +kernel'
                 % (me, s_, a, s_, ref_x(('N', me)), ref_x(kids[s_])))
        L.append('theorem hy%d_%d : halve cfg %d %d true %s = %s := by decide +kernel'
                 % (me, s_, a, s_, ref_y(('N', me)), ref_y(kids[s_])))
    ok = ['%s.T%d.ok' % (NS, r[1]) if r[0] == 'T' else 'ok%d' % r[1] for r in kids]
    L.append('theorem ok%d : check cfg tree%d %s %s = true :=\n'
             '  D4Packing.C2725.check_node hx%d_0 hy%d_0 hx%d_1 hy%d_1 %s %s\n'
             % (me, me, ref_x(('N', me)), ref_y(('N', me)), me, me, me, me, ok[0], ok[1]))
if rootref[0] == 'T':
    L.append('/-- The tree (one piece). -/\nabbrev tree : Tree := %s.T0.pc\n' % NS)
    L.append('theorem hx_root : x = %s.T0.hx := by decide +kernel' % NS)
    L.append('theorem hy_root : y = %s.T0.hy := by decide +kernel\n' % NS)
    L.append('theorem hchk : check cfg tree x y = true := by\n  rw [hx_root, hy_root]; exact %s.T0.ok\n' % NS)
else:
    L.append('/-- The tree. -/\nabbrev tree : Tree := tree0\n')
    L.append('theorem hchk : check cfg tree x y = true := ok0\n')
L.append('end %s\n' % NS)
files['N'] = '\n'.join(L)

if DIRECT:
    L = [header('the pieces have exact constants', 'public import %s.Ex' % MOD)]
    L.append('theorem rp_len : (rowPieces tab ubar t L0 hA b w F J).length = %d := by decide +kernel\n' % len(pieces))
    for j_ in range(len(pieces)):
        L.append('theorem ok_%d : ((rowPieces tab ubar t L0 hA b w F J).getD %d (.q 0)).ok P = true := by\n'
                 '  decide +kernel\n' % (j_, j_))
    L.append('end %s\n' % NS)
    files['K'] = '\n'.join(L)

imp = '\n'.join(['public import %s.S' % MOD, 'public import %s.N' % MOD, COMMON] +
                (['public import %s.K' % MOD] if DIRECT else []))
L = [header('the chart theorem', imp)]
L.append('theorem hb : ∀ q ∈ pcs, bindH cfgP P q.1 KS q.2.1 %d q.2.2 = true := by' % kp)
L.append('  simp only [pcs, List.mem_cons, List.not_mem_nil, or_false]')
L.append('  rintro q (%s)' % ' | '.join(['rfl'] * len(pieces)))
for (nm, _) in pieces:
    L.append('  · exact bind_%s' % nm)
L.append('')
L.append('/-- On the unit cube, wherever the Gram terms are `≥ 0`, the sum of the pieces is `≥ 0`. -/')
L.append('theorem chart_pcs (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :\n'
         '    0 ≤ (pcs.map fun q => q.1.ev P z).sum :=\n'
         '  sound_pieces (c := cfg) (cP := cfgP) (by decide) rfl rfl rfl %s pcs hb hsum hx_ok hy_ok\n'
         '    hG hbG tree hchk z hz hz0\n' % ('(by rw [P_eq]; decide)' if DIRECT else '(by decide)'))
if DIRECT:
    np_ = len(pieces)
    L.append('theorem ps_len : ps.length = %d := by decide +kernel\n' % np_)
    L.append('theorem pcs_fst : pcs.map (·.1) = ps := by\n'
             '  rw [D4Packing.C2725.eq_range_getD ps (.v 0) ps_len]; rfl\n')
    L.append('theorem ps_ok : (rowPieces tab ubar t L0 hA b w F J).all (QE.ok P) = true :=\n'
             '  D4Packing.C2725.all_of_getD _ (.q 0) _ rp_len fun j hj => by\n'
             '    match j, hj with\n%s\n'
             '    | _ + %d, h => exact absurd h (by omega)\n' % (
                 '\n'.join('    | %d, _ => exact ok_%d' % (j_, j_) for j_ in range(np_)), np_))
    L.append('set_option linter.unusedSimpArgs false in')
    L.append('/-- The Gram terms are `%d` times the Gram determinant of the chart point. -/' % gl)
    L.append('theorem gram_eq (z : Fin 3 → ℝ) :\n'
             '    Terms.ev G z = %d *\n'
             '      D4Packing.MarkedBridge.Charts.gram (fun e => (chartX hA b w F J e).ev z) := by\n'
             '  simp only [Terms.ev, Term.ev, Term.fac, G, List.map_cons, List.map_nil, List.sum_cons,\n'
             '    List.sum_nil, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,\n'
             '    Matrix.cons_val_two, IPoly.ev, D4Packing.MarkedBridge.Charts.gram, chartX, capQ, chartU,\n'
             '    QE.ev, hA, b, w, F, J, E, hF, bF, wF, wrow, ends, sidx, nf, fidx, QE.zv]\n'
             '  norm_num [Finset.mem_insert, Finset.mem_singleton, List.finRange, List.filter, QE.ev, QE.zv]\n'
             '  ring\n' % gl)
    L.append('/-- **The chart.** On the unit cube, wherever the chart point\'s Gram determinant is `≥ 0`,\n'
             'the pieces of the row sum to `≥ 0`, so the row is at most its bound there. -/')
    L.append('theorem chart (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)\n'
             '    (hg : 0 ≤ D4Packing.MarkedBridge.Charts.gram (fun e => (chartX hA b w F J e).ev z)) :\n'
             '    0 ≤ ((rowPieces tab ubar t L0 hA b w F J).map (QE.ev z)).sum := by\n'
             '  have h := chart_pcs z hz (by rw [gram_eq]; positivity)\n'
             '  rw [D4Packing.C2725.sum_pieces_eq P z pcs_fst, ps, List.map_map] at h\n'
             '  rw [← sum_toEx P z _ ps_ok]\n'
             '  exact h\n')
else:
    L.append('theorem chart := @chart_pcs\n')
L.append("/-- info: '%s.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/" % NS)
L.append('#guard_msgs (whitespace := lax) in\n#print axioms chart\n')
L.append('end %s\n' % NS)
files['Top'] = '\n'.join(L)

for nm, txt in files.items():
    open(os.path.join(OUT, nm + '.lean'), 'w').write(txt)
plan = dict(cid=cid, status='OK', t=t, F=fs, J=list(J), shape=shape, kp=kp, B=B, C=Cm, W=E.W, BP=BP, WP=WP,
            kg=kg, FG=FG, pieces=[dict(name=nm, F=r[2]) for (nm, _), r in zip(pieces, res)],
            tree=dict(stats, total=boxes(tree), pieces=[boxes(tt) for tt, _, _ in tpieces], tops=len(tops)),
            nodes=len(keys), file_sha=fsha, plant=args.plant,
            modules=['Ex'] + ['B%d' % j for j in range(len(pieces))] + ['T%d' % i for i in range(len(tpieces))] + ['X', 'S', 'N'] + (['K'] if DIRECT else []) + ['Top'])
json.dump(plan, open(os.path.join(OUT, 'plan.json'), 'w'), indent=1)
print(json.dumps(dict(cid=cid, shape=shape, kp=kp, boxes=boxes(tree), tpieces=len(tpieces), stats=stats,
                      F=[r[2] for r in res])))
