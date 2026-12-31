"""G4c: the pair rows of a c2624 slice as JSON rows for the u*v chart engine (scripts/jaswal_ladder/uv/uv_charts.py).
usage: python3 -I gen_pair_json.py DEPOSIT_DIR SLICE.json OUTDIR PREFIX [--shift]
One row per pair type p on the plain box [0, h_r] x [0, h_s] with the cap b_rs + w_rs a + w_sr b (gamma = 0 only).
The row is the deposit's rows[p] + upper[p] (== the Lean pair row of gen_slice_pairs.py, checked there exactly),
written R = A(y) + B1(y) a + B2(y) b + W(y) a b; the claim R <= L_p. Aborts on a monomial of another shape."""
import sys, os, json
from fractions import Fraction as F
dep, path, outdir, prefix = sys.argv[1:5]
sys.path.insert(0, os.path.join(dep, 'checker', 'marked', 'two_class')); sys.path.insert(0, os.path.join(dep, 'checker', 'marked'))
import products as Pm, hashlib
raw_b = open(path, 'rb').read(); raw = json.loads(raw_b)
cert = Pm.Certificate(raw); Pm.step_a(cert, hashlib.md5(raw_b).hexdigest())
E, rows = Pm.build_rows(cert)
assert all(g == 0 for r in cert.gamma for g in r), 'bent caps: not the plain box route'
os.makedirs(outdir, exist_ok=True)
def num(r):
    r = F(r); return r.numerator if r.denominator == 1 else '%d/%d' % (r.numerator, r.denominator)
for p in Pm.PAIRS:
    r, s = p
    R = rows[p] + cert.L[p]
    co = {'A': {}, 'B1': {}, 'B2': {}, 'W': {}}
    for k, c in R.to_dict().items():
        ex, eu, ev = (int(e) for e in k)
        key = {(0, 0): 'A', (1, 0): 'B1', (0, 1): 'B2', (1, 1): 'W'}.get((eu, ev))
        assert key, 'monomial x^%d u^%d v^%d' % (ex, eu, ev)
        co[key][ex] = F(int(c.p), int(c.q))
    js = {'name': '%s_p%d%d' % (prefix, r, s)}
    for key in ('A', 'B1', 'B2', 'W'):
        d = co[key]; n = max(d) + 1 if d else 1
        js[key] = [num(d.get(i, 0)) for i in range(n)]
    js.update(h1=num(cert.h[r]), h2=num(cert.h[s]), c0=num(cert.b[r][s]), w1=num(cert.w[r][s]), w2=num(cert.w[s][r]),
              L=num(cert.L[p]))
    fn = os.path.join(outdir, js['name'] + '.json'); json.dump(js, open(fn, 'w')); print('wrote', fn)
