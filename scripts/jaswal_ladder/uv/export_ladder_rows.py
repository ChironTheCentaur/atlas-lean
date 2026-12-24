#!/usr/bin/env python3
"""Export the deposit's own pair rows of a ladder box file as uv_charts.py JSON rows.
Usage: export_ladder_rows.py DEPOSIT_DIR N m OUTDIR
Rows come from the deposit's checkers (products.build_rows after ladders.step_a/b for N = 22,
lower23.prepare for N = 23); the claim is rows <= 0 (L = 0) with marks a (class r) and b (class s),
cap = b_rs + w_rs a + w_sr b, ceiling kappa = upper_cos[r][s], h = h_r, h_s (all / 1e6 as in the
deposit)."""
import sys, json, hashlib, os
from fractions import Fraction as F
DEP, N, m, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
CK = DEP + '/checker/marked'
sys.path[:0] = [CK, CK + '/two_class', CK + '/fixed_steps']
p = '%s/certificates/ladders/N%d/m%d.json' % (DEP, N, m)
raw = json.load(open(p)); sha = hashlib.sha256(open(p, 'rb').read()).hexdigest()
if N == 22:
    import products, ladders
    cd = products.Certificate(raw, n=None); ladders.step_a(cd); ladders.step_b(cd)
    _, rd = products.build_rows(cd)
else:
    import lower23
    _, _, _, _, rd = lower23.prepare(raw, hashlib.md5(open(p, 'rb').read()).hexdigest())
os.makedirs(OUT, exist_ok=True)
S = lambda v: str(F(v, 10 ** 6))
for (r, s) in sorted(k for k in rd if len(k) == 2):
    d = {tuple(int(e) for e in k): F(int(c.p), int(c.q)) for k, c in rd[(r, s)].to_dict().items()}
    assert all(eu <= 1 and ev <= 1 for (_, eu, ev) in d), 'row not bilinear in the marks'
    deg = max(ex for (ex, _, _) in d)
    co = lambda eu, ev: [str(d.get((i, eu, ev), 0)) for i in range(deg + 1)]
    J = dict(name='N%dm%d_p%d%d' % (N, m, r, s), A=co(0, 0), B1=co(1, 0), B2=co(0, 1), W=co(1, 1),
             h1=S(raw['h'][r]), h2=S(raw['h'][s]), c0=S(raw['b'][r][s]), w1=S(raw['w'][r][s]),
             w2=S(raw['w'][s][r]), L=0, kappa=S(raw['upper_cos'][r][s]),
             source=dict(file='certificates/ladders/N%d/m%d.json' % (N, m), sha256=sha, pair=[r, s]))
    json.dump(J, open('%s/%s.json' % (OUT, J['name']), 'w'), indent=0)
    print(J['name'], 'deg', deg)
