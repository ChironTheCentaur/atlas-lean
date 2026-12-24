#!/usr/bin/env python3
"""G4c bent slices: the pair rows of a c2624 slice with a bent cap (gamma > 0) as JSON rows for uv2_charts.py.
usage: python3 -I gen_bent_json.py DEPOSIT_DIR SLICE.json OUTDIR PREFIX [--flat] [--counts [--plant drop-counts]]
One row per pair type p and floors' branch: the row shifted to the corner (lo1, lo2) of the branch's box
(the floors l0 <= u for an outer mark, l <= u for the branch's mark; markBranches / products_signs.mark_domains
with the sum rows dropped), R'(y, a, b) = R(y, lo1 + a, lo2 + b) on [0, h_r - lo1] x [0, h_s - lo2], with the
two shifted caps of capParts
  cap1 = b_rs + w_rs (lo1 + a) + w_sr (lo2 + b),
  cap2 = b_rs + gamma t_rs + (1 - gamma) (w_rs (lo1 + a) + w_sr (lo2 + b)),   t_rs = max(w_rs h_r, w_sr h_s).
R is the deposit's rows[p] + upper[p] as in gen_pair_json.py (the Lean pair row, checked by gen_slice_pairs.py);
the claim R <= L_p on {y <= min(cap1, cap2)}. Branch names: p00 'b' (box), p01 'l' (b >= l) and 'f' (b >= l0),
p11 'a' (a >= l) and 'b' (b >= l). Every number exact.

--counts (slices with a count field lat, 2.430-2.445; the rows of the other slices are not touched): only the (0,1)
rows, with the deposit's count part (lem:poleterms) added, one row per closed cosine piece [lo, hi] between
consecutive count thresholds q' (lo = -1 first, hi = none last), exactly as the deposit's own
products_signs.count_pieces (imported, not copied; it checks its pieces against products.count_part). On a piece the
count part is bilinear in the marks and constant in y. The piece is written in the shifted cosine y' = y - (lo + 1)
(so the chart floor y' >= -1 is y >= lo): R'(y', a, b) = R(y' + lo + 1, lo1 + a, lo2 + b), caps lowered by lo + 1,
ceiling kappa = hi - (lo + 1). Name <prefix>_p01<branch>_y<k>; key ys = lo + 1. A piece whose larger cap is below
lo at every box corner is empty and not written (listed as EMPTY).
--flat: allow gamma = 0 (slice 2.275-2.30: no bend, cap2 = cap1), for the floor-shifted boxes; the rows of the other
slices are the same with or without it.
--plant drop-counts (self-test): the same pieces without the count part (the planner must FAIL on them)."""
import sys, os, json
from fractions import Fraction as F
COUNTS = '--counts' in sys.argv
FLAT = '--flat' in sys.argv
PLANT = sys.argv[sys.argv.index('--plant') + 1] if '--plant' in sys.argv else ''
assert PLANT in ('', 'drop-counts')
dep, path, outdir, prefix = sys.argv[1:5]
sys.path.insert(0, os.path.join(dep, 'checker', 'marked', 'two_class')); sys.path.insert(0, os.path.join(dep, 'checker', 'marked'))
import products as Pm, hashlib
raw_b = open(path, 'rb').read(); raw = json.loads(raw_b)
cert = Pm.Certificate(raw); Pm.step_a(cert, hashlib.md5(raw_b).hexdigest())
E, rows = Pm.build_rows(cert)
os.makedirs(outdir, exist_ok=True)
def num(r):
    r = F(r); return r.numerator if r.denominator == 1 else '%d/%d' % (r.numerator, r.denominator)
h, l, l0 = [F(x) for x in cert.h], F(cert.l), F(cert.l0)
def branches(r, s):
    # (name, lo1, lo2): outer marks (class 1) have the floor l0; one branch per outer mark carrying l
    if (r, s) == (0, 0): return [('b', F(0), F(0))]
    if (r, s) == (0, 1): return [('l', F(0), max(l0, l)), ('f', F(0), l0)]
    if (r, s) == (1, 1): return [('a', max(l0, l), l0), ('b', l0, max(l0, l))]
    raise ValueError((r, s))
def pieces(p):
    """[(k, lo, hi, poly)]: one piece of the row; without --counts the whole row (k None, lo = -1, hi None)."""
    if not COUNTS: return [(None, F(-1), None, rows[p])]
    if p != (0, 1): return []
    assert cert.lat, '--counts: the slice has no count field'
    import products_signs as PS
    out = PS.count_pieces(cert, rows[p], Pm.P2)
    return [(k, F(lo), None if hi is None else F(hi), rows[p] if PLANT == 'drop-counts' else poly)
            for k, ((lo, hi), poly) in enumerate(out)]
def shift(c, s0):
    """c(y + s0) for the coefficient list c (exact Taylor shift)."""
    from math import comb
    return [sum(c[j] * comb(j, i) * s0 ** (j - i) for j in range(i, len(c))) for i in range(len(c))]
for p, (k, lo, hi, poly) in [(p, x) for p in Pm.PAIRS for x in pieces(p)]:
    r, s = p
    g = F(cert.gamma[r][s]); assert g > 0 or FLAT, 'not bent: use gen_pair_json.py or --flat'
    R = poly + cert.L[p]
    ys = lo + 1
    co = {'A': {}, 'B1': {}, 'B2': {}, 'W': {}}
    for kk, c in R.to_dict().items():
        ex, eu, ev = (int(e) for e in kk)
        key = {(0, 0): 'A', (1, 0): 'B1', (0, 1): 'B2', (1, 1): 'W'}.get((eu, ev))
        assert key, 'monomial x^%d u^%d v^%d' % (ex, eu, ev)
        co[key][ex] = F(int(c.p), int(c.q))
    n = max(max(d) + 1 if d else 1 for d in co.values())
    P = {key: shift([co[key].get(i, F(0)) for i in range(n)], ys) for key in co}
    b, w1, w2 = F(cert.b[r][s]), F(cert.w[r][s]), F(cert.w[s][r])
    tb = max(w1 * h[r], w2 * h[s])
    for nm, lo1, lo2 in branches(r, s):
        A = [P['A'][i] + P['B1'][i] * lo1 + P['B2'][i] * lo2 + P['W'][i] * lo1 * lo2 for i in range(n)]
        B1 = [P['B1'][i] + P['W'][i] * lo2 for i in range(n)]
        B2 = [P['B2'][i] + P['W'][i] * lo1 for i in range(n)]
        t0 = w1 * lo1 + w2 * lo2
        c1 = b + t0 - ys; c2 = b + g * tb + (1 - g) * t0 - ys
        top = max(min(c1 + w1 * al + w2 * be, c2 + (1 - g) * (w1 * al + w2 * be)) for al in (0, h[r] - lo1) for be in (0, h[s] - lo2))
        nmk = '%s_p%d%d%s' % (prefix, r, s, nm) + ('' if k is None else '_y%d' % k)
        if top < -1: print('EMPTY', nmk, 'lo', lo, 'hi', hi); continue
        js = {'name': nmk, 'A': [num(x) for x in A], 'B1': [num(x) for x in B1],
              'B2': [num(x) for x in B2], 'W': [num(x) for x in P['W']],
              'h1': num(h[r] - lo1), 'h2': num(h[s] - lo2), 'c0': num(c1), 'w1': num(w1), 'w2': num(w2),
              'c0b': num(c2), 'w1b': num((1 - g) * w1), 'w2b': num((1 - g) * w2),
              'L': num(cert.L[p]), 'lo1': num(lo1), 'lo2': num(lo2), 'gamma': num(g), 'tb': num(tb), 'b': num(b)}
        if k is not None:
            js.update({'ys': num(ys), 'ylo': num(lo), 'yhi': None if hi is None else num(hi), 'piece': k})
            if hi is not None: js['kappa'] = num(hi - ys)
        fn = os.path.join(outdir, js['name'] + '.json'); json.dump(js, open(fn, 'w')); print('wrote', fn)
