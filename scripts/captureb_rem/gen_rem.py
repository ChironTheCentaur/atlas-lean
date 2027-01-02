"""Generate the captureB remainder modules for OrbitRem (atlas-lean, Capture/Rem/): per row the integer
data `RowD`, the multipliers, rho, and the checkpointed segments of the flat stream with their trees.

Untrusted: every claim in the emitted modules is re-checked by the Lean kernel. The script mirrors the Lean
definitions of OrbitRem (aP, bP, linD, smulP, capP, edgeL, cbP, rawG, padP, vP, sP, mulP, flatG) member by
member, because the route words it emits are positional.

usage: gen_rem.py REPO_ROOT ROW [--plant-seg K] [--maxm M] [--dry] [--export]
  inputs: in_<ROW>.json next to this script (the small certificate terms of the cert npz and the multipliers
  of r7c solve.py as monomial codes; `--export` writes it from CERT_DIR and R7C_DIR), and the S0 values
  Capture/S0/s0_pieces.json written by gen_s0.py.
"""
import sys, os, re, json, itertools, pickle, time, math
import numpy as np
from fractions import Fraction as Fr

t0 = time.time()
def log(*a): print(*a, f'[{time.time()-t0:.0f}s]', flush=True)
out = sys.argv[1]; ROW = sys.argv[2]; args = sys.argv[3:]
PLANT = None; MAXM = 15000; MAXMUL = 7500; DRY = '--dry' in args
for i, a in enumerate(args):
    if a == '--plant-seg': PLANT = int(args[i+1])
    if a == '--maxm': MAXM = int(args[i+1])
    if a == '--maxmul': MAXMUL = int(args[i+1])
CAP = 'MathlibExt/Geometry/SpherePackingDimensionFour/Capture'
CERT_DIR = os.environ.get('CERT_DIR', '/mnt/project-files/board-1215-sidework/BB5b3-captureB-sym/cert')
R7C_DIR = os.environ.get('R7C_DIR', '/tmp/claude-0/r7c')
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.environ.get('ORB_CACHE', os.path.join(HERE, '.orb_lean.pkl'))
EXPORT = '--export' in args
NPZ = {'B1': 'gen_mid_t-0.49-0.6084.npz', 'B2': 'gen_mid_t-0.6084-0.7225.npz', 'B3': 'gen_mid_t-0.7225-0.75.npz'}
ROWS = {'B1': (Fr(49, 100), Fr(1521, 2500)), 'B2': (Fr(1521, 2500), Fr(289, 400)), 'B3': (Fr(289, 400), Fr(3, 4))}

# ---------------- Lean sources
def src(f): return open(os.path.join(out, CAP, f)).read()
def mat(s, name):
    i = s.index(':= ![', s.index('def %s :' % name)) + 3; d = 0
    for j in range(i, len(s)):
        if s[j] == '[': d += 1
        elif s[j] == ']':
            d -= 1
            if d == 0: break
    return np.array(eval(s[i:j+1].replace('![', '[')), dtype=np.int64)
wI = mat(src('OrbitCoords.lean'), 'wI'); ckI = mat(src('LowRangeGeometry.lean'), 'ckI')
frIB = mat(src('MidRangeGeometry.lean'), 'frIB')
def _nat(expr):
    tot = 0
    for t in expr.split('+'):
        t = t.strip()
        if '<<<' in t: a, b = t.split('<<<'); tot += int(a.strip(), 0) << int(b.strip())
        else: tot += int(t, 0)
    return tot
def famS():
    s = src('OrbitGroup.lean'); codes = []
    for k in range(18):
        body = re.search(r"def codes%d : List \(ℕ × ℕ\) := \[(.*?)\]\n" % k, s, re.S).group(1)
        for P, S in re.findall(r"\(([^,]*),\s*([^)]*)\)", body): codes.append((_nat(P), _nat(S)))
    assert len(codes) == 1152
    p = np.zeros((1152, 96), np.int64); neg = np.zeros((1152, 96), bool)
    for k, (P, S) in enumerate(codes):
        for c in range(96): p[k, c] = ((P >> (7 * c)) % 128) % 96; neg[k, c] = (S >> c) & 1
    return p, neg

# ---------------- orbit table in Lean code order (same construction as gen_s0.build)
def enc(M): return M[..., 0] + (M[..., 1] << 7) + (M[..., 2] << 14) + (M[..., 3] << 21)
def build():
    if os.path.exists(CACHE): return pickle.load(open(CACHE, 'rb'))
    p, neg = famS()
    PA = np.concatenate([p, np.full((1152, 1), 96)], 1)
    SA = np.concatenate([np.where(neg, -1, 1), np.ones((1152, 1), int)], 1)
    lex = np.array(list(itertools.combinations_with_replacement(range(97), 4)), dtype=np.int64)
    c128 = enc(lex); perm = np.argsort(c128); mons = lex[perm]; code = c128[perm]
    N = len(code); orb = np.full(N, -1, np.int32); wit = np.zeros(N, np.int16); sgn = np.zeros(N, np.int8)
    reps = []; dead = []; ptr = 0
    while True:
        while ptr < N and orb[ptr] >= 0: ptr += 1
        if ptr == N: break
        r = mons[ptr]; img = np.sort(PA[:, r], 1); c = enc(img); s = np.prod(SA[:, r], 1)
        pos = np.searchsorted(code, c); assert (code[pos] == c).all()
        up, first = np.unique(pos, return_index=True)
        o = len(reps); orb[up] = o; wit[up] = first; sgn[up] = s[first]
        dk = np.nonzero((c == code[ptr]) & (s < 0))[0]          # a stabiliser element with sign -1
        dead.append(int(dk[0]) if len(dk) else -1); reps.append(ptr)
    T = dict(mons=mons, code=code, orb=orb, wit=wit, sgn=sgn, reps=np.array(reps), dead=np.array(dead))
    os.makedirs(os.path.dirname(CACHE), exist_ok=True); pickle.dump(T, open(CACHE, 'wb'), protocol=4)
    return T
T = build(); NO = len(T['reps']); repc = T['code'][T['reps']].astype(np.int64)
assert NO == 4497 and (np.diff(repc) > 0).all()
log('orbits', NO, 'dead', int((T['dead'] >= 0).sum()))

def route(codes):
    """member codes (any digit order, 4 base-128 digits) -> (orbit, sign bit, witness)."""
    c = np.asarray(codes, dtype=np.int64)
    D = np.stack([(c >> (7 * i)) & 127 for i in range(4)], 1); D.sort(1)
    pos = np.searchsorted(T['code'], enc(D)); assert (T['code'][pos] == enc(D)).all()
    return T['orb'][pos].astype(np.int64), (T['sgn'][pos] < 0).astype(np.int64), T['wit'][pos].astype(np.int64)

# ---------------- mirrors of the OrbitRem polynomials: lists of (code, neg, mag)
F_, T_ = False, True
def linD(c, d): return [(c, F_, 1)] + ([(96, F_, 1)] if d else [])
def iv(g): return (g < 0, abs(g))
def smulP(g, P): n, m = iv(g); return [(t[0], n ^ t[1], m * t[2]) for t in P]
def rawG(k, P, Q): return [(t[0] + 128**k * s[0], t[1] ^ s[1], t[2] * s[2]) for t in P for s in Q]
def gW(i, a, j, b): return int(sum(wI[i][a][k] * wI[j][b][k] for k in range(4)))
def capP(i, j):
    out = [(96 + 128 * 96, F_, 1272)]
    for a in range(4):
        for b in range(4):
            out += rawG(1, smulP(-625 * gW(i, a, j, b), linD(4*i + a, a == 0)), linD(4*j + b, b == 0))
    return out
def adj(i, j): return int(sum(ckI[i][k] * ckI[j][k] for k in range(4))) == 2
EDGES = [(i, j) for i in range(24) for j in range(24) if i < j and adj(i, j)]; assert len(EDGES) == 96
cbP = [t for (i, j) in EDGES for t in capP(i, j)]
def aP(p, q): return [(4*i, T_, 2*q) for i in range(24)] + [(96, T_, p)]
def bP(p, q): return [(4*i, F_, 2*q) for i in range(24)] + [(96, F_, p)]
def c96(n): return 0 if n == 0 else 96 + 128 * c96(n - 1)
def padP(k, P): return rawG(k, P, [(c96(4 - k), F_, 1)])
def vP(i):
    n = 4 * i
    out = rawG(1, linD(n, F_), linD(n, F_)) + [(n + 128 * 96, F_, 2)]
    for a in range(3): out += rawG(1, linD(n + a + 1, F_), linD(n + a + 1, F_))
    return out
def sC(k, l, i, a): return int(wI[i][a][k] * ckI[i][l] - wI[i][a][l] * ckI[i][k])
def sP(k, l): return [(4*i + a, *iv(sC(k, l, i, a))) for i in range(24) for a in range(4)]
def mulP(m):
    kind, r, j = m[0], m[1], m[2]
    return rawG(3, [(r, F_, 1)], sP(j // 4 % 4, j % 4)) if kind else rawG(2, [(r, F_, 1)], vP(j % 24))

# forms: 'a', 'b', 'cbar', ('cap', i, j)
T0, T1 = ROWS[ROW]; ap, aq = T0.numerator, T0.denominator; bp, bq = T1.numerator, T1.denominator
def fPol(f): return {'a': lambda: aP(ap, aq), 'b': lambda: bP(bp, bq), 'cbar': lambda: cbP}[f]() if isinstance(f, str) else capP(f[1], f[2])
def fSl(f): return 1 if f in ('a', 'b') else 2
def fSc(f): return {'a': aq, 'b': bq, 'cbar': 240000}.get(f, 2500) if isinstance(f, str) else 2500

# ---------------- the certificate terms (exact)
INP = os.path.join(HERE, f'in_{ROW}.json')
if EXPORT:
    zz_ = np.load(os.path.join(CERT_DIR, NPZ[ROW])); assert zz_['Vc'].shape[2] == 0
    sol = pickle.load(open(os.path.join(R7C_DIR, f'sol_{ROW}.pkl'), 'rb'))
    TL = pickle.load(open(os.path.join(R7C_DIR, 'orbtab_all.pkl'), 'rb')); mx = []
    for lam, (kind, o, ix) in zip(sol['lam'], sol['meta']):
        if not lam: continue
        r = [int(c) for c in TL['mons'][TL['reps'][o]]]          # sorted, 96 padding last
        if kind == 'V': assert r[2] == 96 and r[3] == 96; mx.append([0, r[0] + 128 * r[1], int(ix), str(lam)])
        else: assert r[3] == 96; k, l = ix; mx.append([1, r[0] + 128 * r[1] + 16384 * r[2], 4 * k + l, str(lam)])
    del TL
    json.dump(dict(row=ROW, npz=NPZ[ROW], nu=[str(x) for x in zz_['nu']], Q_exp=int(zz_['Q_exp']),
                   Va=zz_['Va'].tolist(), Va_exp=int(zz_['Va_exp']), Vb=zz_['Vb'].tolist(), Vb_exp=int(zz_['Vb_exp']),
                   W=zz_['W'].tolist(), W_exp=int(zz_['W_exp']), z=[int(x) for x in zz_['z']], z_exp=int(zz_['z_exp']),
                   mults=mx), open(INP, 'w'))
    log('exported', INP)
J_ = json.load(open(INP))
z = {k: (np.array(v, dtype=np.int64) if k in ('Va', 'Vb', 'W', 'z') else v) for k, v in J_.items()}
nu = Fr(int(z['nu'][0]), int(z['nu'][1])); Qexp = int(z['Q_exp'])
sc = Fr(1152, 2**(2 * Qexp + 4))
FREE = [(i, a) for i in range(24) for a in range(3) if (i, a) not in [(0, 0), (1, 1), (6, 0), (2, 1), (3, 2), (4, 2)]]
def tau4(i, b):  # 4 tau_ib = sum_a (sum_k wI_iak frIB_ibk) y_{4i+a}
    return {4*i + a: int(sum(wI[i][a][k] * frIB[i][b][k] for k in range(4))) for a in range(4)}
YDEP4 = [{96: 4}] + [{4*i: 4} for i in range(24)] + [tau4(i, a) for i, a in FREE]; assert len(YDEP4) == 91
def lin_forms(V):
    """the 1-slot forms 4 l_k = sum_v V[v,k] (4 ydep_v), one per column, like codes combined."""
    out = []
    for k in range(V.shape[1]):
        d = {}
        for v in range(91):
            c = int(V[v, k])
            if c:
                for code, x in YDEP4[v].items(): d[code] = d.get(code, 0) + c * x
        out.append([(code, *iv(x)) for code, x in sorted(d.items()) if x])
    return out
def key2(p):
    a, b = p & 127, (p >> 7) & 127
    return a + 128 * b if a <= b else b + 128 * a
def gp_of(L):
    d = {}
    for l in L:
        for t in rawG(1, l, l):
            k = key2(t[0]); d[k] = d.get(k, 0) + (-t[2] if t[1] else t[2])
    return [(k, *iv(x)) for k, x in sorted(d.items()) if x]
grams_raw = []
for f, V, e in (('a', z['Va'], int(z['Va_exp'])), ('b', z['Vb'], int(z['Vb_exp']))):
    L = lin_forms(V); grams_raw.append((f, Fr(1, 16) * (Fr(1, 4**e) if e >= 0 else 4**(-e)), L, gp_of(L)))
# weights W on ordered edge pairs, reduced by orbit vectors (Reynolds-equal terms)
W = z['W']; eW = int(z['W_exp']); assert (W >= 0).all() and (W == W.T).all()
live = T['dead'] < 0
def ovec(P):
    o, s, _ = route([t[0] for t in P]); v = {}
    for oo, ss, t in zip(o.tolist(), s.tolist(), P):
        if live[oo]: v[oo] = v.get(oo, 0) + (-t[2] if (t[1] ^ bool(ss)) else t[2])
    return frozenset((k, x) for k, x in v.items() if x)
cls = {}
for p in range(96):
    for q in range(96):
        if W[p, q]:
            key = ovec(rawG(2, capP(*EDGES[p]), capP(*EDGES[q])))
            if key in cls: cls[key][1] += int(W[p, q])
            else: cls[key] = [(EDGES[p], EDGES[q]), int(W[p, q])]
wts_raw = [(pq, Fr(w, 2**eW)) for pq, w in cls.values()]
log('W entries', int((W != 0).sum()), '-> orbit classes', len(wts_raw))
zz = [Fr(int(x), 2**int(z['z_exp'])) for x in z['z']]; assert all(x >= 0 for x in zz)
prods_raw = [('b', 'a', zz[0]), ('a', 'cbar', zz[1]), ('b', 'cbar', zz[2])]
mul_raw = [(bool(k), r, j, Fr(lam)) for k, r, j, lam in J_['mults']]
log('multipliers', len(mul_raw))

# ---------------- the common denominator D
fr = [sc, nu] + [g[1] / aq if g[0] == 'a' else g[1] / bq for g in grams_raw] + [w / 2500**2 for _, w in wts_raw]
fr += [x / (fSc(f) * fSc(g)) for f, g, x in prods_raw] + [m[3] for m in mul_raw]
Dd = 1
for x in fr: Dd = Dd * x.denominator // math.gcd(Dd, x.denominator)
def I(x):
    y = x * Dd; assert y.denominator == 1; return int(y)
NSn = I(sc)
grams = [(f, I(c / (aq if f == 'a' else bq)), L, GP) for f, c, L, GP in grams_raw]
wts = [((pq[0][0], pq[0][1], pq[1][0], pq[1][1]), I(w / 2500**2)) for pq, w in wts_raw]
prods = [(f, g, I(x / (fSc(f) * fSc(g)))) for f, g, x in prods_raw]
assert all(c > 0 for _, c, _, _ in grams) and all(w > 0 for _, w in wts) and all(x >= 0 for *_, x in prods)
MS = [(k, r, j, *iv(I(lam))) for k, r, j, lam in mul_raw]
nuNeg, nuN = iv(I(nu))
log('D bits', Dd.bit_length(), 'NS bits', NSn.bit_length())

# ---------------- groups in Lean order: LPhi ++ MS.map mulG ++ [rho, nu]
def gGs(g): f, c, L, GP = g; return [(padP(fSl(f) + 2, rawG(fSl(f), [t], GP)), F_, c) for t in fPol(f)]
def wG(w): (i, j, k, l), x = w; return (rawG(2, capP(i, j), capP(k, l)), F_, x)
def zGs(p): f, g, x = p; return [(padP(fSl(f) + fSl(g), rawG(fSl(f), [t], fPol(g))), F_, x) for t in fPol(f)]
groups = [h for g in grams for h in gGs(g)] + [wG(w) for w in wts] + [h for p in prods for h in zGs(p)]
NPHI = len(groups)   # groups from here on (multipliers, rho, nu) get the smaller budget MAXMUL
groups += [(mulP(m), m[3], m[4]) for m in MS]
def flat(gs): return [(t[0], t[1] ^ g[1], g[2] * t[2]) for g in gs for t in g[0]]
stream = flat(groups); log('stream before rho', len(stream))
o_, s_, w_ = route([t[0] for t in stream])
acc = np.zeros(NO, dtype=object)
for oo, ss, t in zip(o_.tolist(), s_.tolist(), stream): acc[oo] += (-t[2] if (t[1] ^ bool(ss)) else t[2])
vals = [int(x) for x in json.load(open(os.path.join(out, CAP, 'S0', 's0_pieces.json')))['vals'][ROW]]
assert len(vals) == NO
oone = int(route([c96(4)])[0][0]); acc[oone] += -I(nu)          # the nu group: sv (!nuNeg) nuN = -D nu
rho = {o: -(NSn * vals[o] + int(acc[o])) for o in range(NO) if live[o]}
rho = {o: x for o, x in rho.items() if x}
Rp = [(int(repc[o]), *iv(x)) for o, x in sorted(rho.items())]
L1 = Fr(sum(abs(x) for x in rho.values()), Dd)
marg = nu + L1 * (1 + T1 + T1**2)
log(f'{ROW}: L1(rho) = {float(L1):.6e}, nu + L1(1+T1+T1^2) = {float(marg):.6e}', 'EMPTY' if marg < 0 else 'FAIL')
assert marg < 0
groups += [(Rp, F_, 1), ([(c96(4), F_, 1)], not nuNeg, nuN)]
stream = flat(groups)
o_, s_, w_ = route([t[0] for t in stream])
rws = (o_ + 8192 * (s_ + 2 * w_)).tolist()
# exact re-check of the identity on live orbits, with the tree's (p, n) leaves
pn = np.zeros((NO, 2), dtype=object)
for oo, ss, t in zip(o_.tolist(), s_.tolist(), stream): pn[oo, 1 if (t[1] ^ bool(ss)) else 0] += t[2]
for o in range(NO):
    if live[o]: assert NSn * vals[o] + pn[o, 0] - pn[o, 1] == 0, o
log('stream', len(stream), 'identity exact on', int(live.sum()), 'live orbits')
json.dump(dict(row=ROW, D=str(Dd), NS=str(NSn), L1=str(L1), margin=str(marg), stream=len(stream),
               wclasses=len(wts), mults=len(MS), rho=len(Rp)),
          open(os.path.join(HERE, f'summary_{ROW}.json'), 'w'), indent=1)
if DRY: sys.exit(0)

# ---------------- segments: trees after each segment
gsz = [len(g[0]) for g in groups]; assert sum(gsz) == len(stream) and max(gsz) <= MAXM and max(gsz[NPHI:]) <= MAXMUL
segs = []; a = 0; gi = 0; P = np.zeros((NO, 2), dtype=object)
def tree(pnz):
    leaves = [(int(pnz[o, 0]), int(pnz[o, 1])) if o < NO else (0, 0) for o in range(8192)]
    def tr(ix, d):
        if d == 0: p, n = leaves[ix[0]]; return f'(.lf {p} {n})'
        return f'(.nd {tr(ix[0::2], d-1)} {tr(ix[1::2], d-1)})'
    return tr(list(range(8192)), 13)
while gi < len(groups):
    gn = 0; n = 0
    # bench (cloud, 15 GB): a 15000-member segment of multiplier groups peaks at 13.3-13.4 GB and was OOM-killed
    # once, a gram segment of 12558 at ~10.1 GB; so the multiplier tail is cut at MAXMUL members
    cap = MAXM if gi < NPHI else MAXMUL
    while gi + gn < len(groups) and (gi + gn < NPHI) == (gi < NPHI) and n + gsz[gi + gn] <= cap: n += gsz[gi + gn]; gn += 1
    for oo, ss, t in zip(o_[a:a+n].tolist(), s_[a:a+n].tolist(), stream[a:a+n]):
        P[oo, 1 if (t[1] ^ bool(ss)) else 0] += t[2]
    segs.append((gi, gn, rws[a:a+n], tree(P))); a += n; gi += gn
log('segments', len(segs))
NS_ = 'D4Packing.Capture.Files'; MOD = 'MathlibExt.Geometry.SpherePackingDimensionFour.Capture'
HDR = ('/-\nCopyright (c) 2026 ATLAS Formalization Project. All rights reserved.\n'
       'Released under Apache 2.0 license as described in the file LICENSE.\nAuthors: ATLAS Formalization Project\n-/\nmodule\n\n')
base = os.path.join(out, CAP, 'Rem')
def wr(name, imports, body, doc):
    os.makedirs(base, exist_ok=True)
    open(os.path.join(base, name + '.lean'), 'w', newline='\n').write(
        HDR + ''.join(f'public import {i}\n' for i in imports) + '\n@[expose] public section\n\n'
        f'/-! {doc} (generated by gen_rem.py; checked by the kernel). -/\n\nnamespace {NS_}\n\n'
        'set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n' + body + f'\nend {NS_}\n')
def tp(P): return '[' + ', '.join(f'({c}, {str(n).lower()}, {m})' for c, n, m in P) + ']'
def bf(f): return {'a': '.a', 'b': '.b', 'cbar': '.cbar'}[f]
# rep tree (shared by the rows)
leaves = [f'(.lf {int(repc[o])} 0)' if o < NO else '(.lf 0 0)' for o in range(8192)]
def ntr(ix, d): return leaves[ix[0]] if d == 0 else f'(.nd {ntr(ix[0::2], d-1)} {ntr(ix[1::2], d-1)})'
wr('RT', [f'{MOD}.OrbitRem'], f'/-- The rep codes of the {NO} orbits, by orbit index. -/\ndef remRT : NT := {ntr(list(range(8192)), 13)}\n', 'The orbit rep tree')
body = ''.join(f'/-- Gram term {gi} of row {ROW}. -/\ndef gram{ROW}_{gi} : BForm × ℕ × List TPoly × TPoly × List ℕ :=\n  ({bf(f)}, {c}, ['
               + ', '.join(tp(l) for l in L) + f'], {tp(GP)}, [])\n\n' for gi, (f, c, L, GP) in enumerate(grams))
body += (f'/-- The integer data of row {ROW}. -/\ndef row{ROW} : RowD where\n  ap := {ap}\n  aq := {aq}\n  bp := {bp}\n  bq := {bq}\n'
        f'  D := {Dd}\n  NS := {NSn}\n  QT := qT{ROW}\n'
        '  grams := [' + ', '.join(f'gram{ROW}_{gi}' for gi in range(len(grams))) + ']\n'
        '  wts := [' + ', '.join(f'(({i}, {j}, {k}, {l}), {x}, [])' for (i, j, k, l), x in wts) + ']\n'
        '  prods := [' + ', '.join(f'({bf(f)}, {bf(g)}, {x}, [])' for f, g, x in prods) + ']\n'
        f'  nuNeg := {str(nuNeg).lower()}\n  nuN := {nuN}\n\n'
        f'/-- The multipliers of row {ROW}. -/\ndef ms{ROW} : List (MulT × List ℕ) := [' +
        ', '.join(f'(({str(k).lower()}, {r}, {j}, {str(s).lower()}, {x}), [])' for k, r, j, s, x in MS) + ']\n\n'
        f'/-- The remainder of row {ROW} on orbit reps (`ρ = rhoOf D rp`). -/\ndef rp{ROW} : TPoly := {tp(Rp)}\n\n'
        f'/-- The groups of row {ROW}. -/\ndef lg{ROW} : List Grp :=\n  row{ROW}.LΦ ++ ms{ROW}.map (fun m => mulG m.1 m.2) ++ [(rp{ROW}, false, 1, []), row{ROW}.nuG []]\n\n'
        + ''.join(f'lemma row{ROW}_{k} : row{ROW}.{k} = {v} := rfl\n' for k, v in
                  [('ap', ap), ('aq', aq), ('bp', bp), ('bq', bq), ('D', Dd), ('NS', NSn)])
        + f'lemma row{ROW}_grams : row{ROW}.grams = [' + ', '.join(f'gram{ROW}_{gi}' for gi in range(len(grams))) + '] := rfl\n'
        + f'lemma row{ROW}_nu : row{ROW}.OD.nu = (sv {str(nuNeg).lower()} {nuN} : ℝ) / {Dd} := rfl\n')
wr(f'Row{ROW}', [f'{MOD}.OrbitRem', f'{MOD}.S0.QT{ROW}'], body, f'The data of row {ROW}')
for i, (a, n, rs, tr_) in enumerate(segs):
    wr(f'Tree{ROW}_{i:03d}', [f'{MOD}.OrbitRem'], f'/-- The tree after segment {i} of row {ROW}. -/\ndef at{ROW}_{i:03d} : AT := {tr_}\n', f'Tree {i} of row {ROW}')
for i, (a, n, rs, tr_) in enumerate(segs):
    if PLANT == i: rs = list(rs); rs[len(rs)//2] ^= 8192          # flip one sign bit of a route word
    prev = '(AT.zero 13)' if i == 0 else f'at{ROW}_{i-1:03d}'
    imps = [f'{MOD}.Rem.Row{ROW}', f'{MOD}.Rem.RT', f'{MOD}.Rem.Tree{ROW}_{i:03d}'] + ([] if i == 0 else [f'{MOD}.Rem.Tree{ROW}_{i-1:03d}'])
    wr(f'Seg{ROW}_{i:03d}', imps,
       f'/-- The route words of segment {i} of row {ROW}. -/\ndef rs{ROW}_{i:03d} : List ℕ := [' + ', '.join(map(str, rs)) + ']\n\n'
       f'/-- Segment {i} of row {ROW} checks. -/\ntheorem seg{ROW}_{i:03d} :\n    segOK remRT {NO} lg{ROW} {a} {n} rs{ROW}_{i:03d} {prev} at{ROW}_{i:03d} = true := by\n  decide +kernel\n',
       f'Segment {i} of row {ROW}')
json.dump(dict(row=ROW, segs=[(a, n, len(r)) for a, n, r, _ in segs], groups=len(groups), total=len(stream)), open(os.path.join(base, f'segs_{ROW}.json'), 'w'))
# the final walk: witnesses of dead orbits
wl = [0 if live[o] else int(T['dead'][o]) + 1 for o in range(NO)]
wr(f'Fin{ROW}', [f'{MOD}.Rem.RT', f'{MOD}.Rem.Tree{ROW}_{len(segs)-1:03d}', f'{MOD}.S0.Sum{ROW}'],
   f'/-- The dead-orbit witnesses (0 = live). -/\ndef wl{ROW} : List ℕ := [' + ', '.join(map(str, wl)) + ']\n\n'
   f'/-- The final walk of row {ROW}. -/\ntheorem fin{ROW} :\n    finW remRT at{ROW}_{len(segs)-1:03d} false {NSn} ((memAll.zip val{ROW}All).zip wl{ROW}) 0 = true := by\n  decide +kernel\n',
   f'The final walk of row {ROW}')
log('written', len(segs), 'segments')

GMAXR = int(os.environ.get('GMAXR', '60000'))
def tree14(acc):
    def tr(ix, d):
        if d == 0: p_, n_ = acc[ix[0]]; return f'(.lf {p_} {n_})'
        return f'(.nd {tr(ix[0::2], d-1)} {tr(ix[1::2], d-1)})'
    return tr(list(range(16384)), 14)
for gi, (f, c, L, GP) in enumerate(grams):
    acc = [[0, 0] for _ in range(16384)]; chunks = []; i = 0
    while i < len(L):
        n = 0; r = 0
        while i + n < len(L) and (n == 0 or r + len(L[i+n])**2 <= GMAXR): r += len(L[i+n])**2; n += 1
        for l in L[i:i+n]:
            for t in rawG(1, l, l): acc[key2(t[0])][1 if t[1] else 0] += t[2]
        chunks.append((i, n, tree14(acc))); i += n
    # self-check: the final tree has the normal form of GP
    gpn = {}
    for t in GP: gpn[t[0]] = gpn.get(t[0], 0) + (-t[2] if t[1] else t[2])
    assert all(acc[k][0] - acc[k][1] == gpn.get(k, 0) for k in range(16384))
    for ci, (i, n, tr_) in enumerate(chunks):
        wr(f'G2Tree{ROW}_{gi}_{ci:02d}', [f'{MOD}.OrbitRem'], f'/-- Gram tree {ci} of term {gi}, row {ROW}. -/\ndef bf{ROW}_{gi}_{ci:02d} : AT := {tr_}\n',
           f'Gram tree {ci} of term {gi}, row {ROW}')
    for ci, (i, n, tr_) in enumerate(chunks):
        prev = '(AT.zero 14)' if ci == 0 else f'bf{ROW}_{gi}_{ci-1:02d}'
        imps = [f'{MOD}.Rem.Row{ROW}', f'{MOD}.Rem.G2Tree{ROW}_{gi}_{ci:02d}'] + ([] if ci == 0 else [f'{MOD}.Rem.G2Tree{ROW}_{gi}_{ci-1:02d}'])
        wr(f'G2Seg{ROW}_{gi}_{ci:02d}', imps,
           f'/-- Gram chunk {ci} of term {gi}, row {ROW}, checks. -/\ntheorem g2s{ROW}_{gi}_{ci:02d} :\n'
           f'    g2seg gram{ROW}_{gi}.2.2.1 {i} {n} {prev} bf{ROW}_{gi}_{ci:02d} = true := by\n  decide +kernel\n',
           f'Gram chunk {ci} of term {gi}, row {ROW}')
    lastb = f'bf{ROW}_{gi}_{len(chunks)-1:02d}'
    nest = '⟨hlen, rfl⟩'
    for ci in reversed(range(len(chunks))): nest = f'⟨g2s{ROW}_{gi}_{ci:02d}, {nest}⟩'
    chl = '[' + ', '.join(f'({n}, bf{ROW}_{gi}_{ci:02d})' for ci, (i, n, _) in enumerate(chunks)) + ']'
    wr(f'Gram{ROW}_{gi}', [f'{MOD}.Rem.G2Seg{ROW}_{gi}_{ci:02d}' for ci in range(len(chunks))],
       f'lemma gLen{ROW}_{gi} : gram{ROW}_{gi}.2.2.1.length ≤ {len(L)} := by decide +kernel\n\n'
       f'/-- Gram term {gi} of row {ROW} checks (linear forms, codes, normal form, side condition). -/\n'
       f'theorem gramOK{ROW}_{gi} : (RowD.gramOK gram{ROW}_{gi} && RowD.fOK gram{ROW}_{gi}.1) = true := by\n'
       f'  have hlen := gLen{ROW}_{gi}\n'
       f'  have hc : G2OK gram{ROW}_{gi}.2.2.1 {chl} 0 (AT.zero 14) {lastb} := {nest}\n'
       f'  have h := acc2_G2OK _ _ 0 _ _ hc\n  rw [List.drop_zero] at h\n'
       f'  rw [RowD.gramOK, h]\n  decide +kernel\n',
       f'The Gram check {gi} of row {ROW}')
    log(f'gram {gi}: {len(L)} forms, {sum(len(l)**2 for l in L)} raw squares, {len(chunks)} chunks')
NSEG = len(segs); last = f'at{ROW}_{NSEG-1:03d}'
segl = '[' + ', '.join(f'({n}, rs{ROW}_{i:03d}, at{ROW}_{i:03d})' for i, (a, n, rs, _) in enumerate(segs)) + ']'
def nest(i):
    return f'⟨seg{ROW}_{i:03d}, {nest(i+1)}⟩' if i < NSEG else f'⟨hlen, rfl⟩'
SR = sum(x for _, _, x in Rp)
T0s, T1s = f'({T0.numerator} / {T0.denominator} : ℝ)', f'({T1.numerator} / {T1.denominator} : ℝ)'
imps = [f'{MOD}.Rem.Seg{ROW}_{i:03d}' for i in range(NSEG)] + [f'{MOD}.Rem.Gram{ROW}_{gi}' for gi in range(len(grams))]
body = (f'/-- The segments of row {ROW}. -/\ndef segs{ROW} : List (ℕ × List ℕ × AT) := {segl}\n\n'
  f'lemma lgLen{ROW} : lg{ROW}.length ≤ {len(groups)} := by decide +kernel\n\n'
  f'/-- The segments of row {ROW} chain from the empty tree to the last tree. -/\n'
  f'theorem segsOK{ROW} : SegsOK remRT {NO} lg{ROW} segs{ROW} 0 (AT.zero 13) {last} := by\n'
  f'  have hlen := lgLen{ROW}\n  exact {nest(0)}\n\n'
  f'lemma rpSum{ROW} : (rp{ROW}.map fun t => t.2.2).sum = {SR} := by decide +kernel\n\n'
  f'/-- **The orbit certificate of row {ROW}**, from the S0 orbit sum and the final walk. -/\n'
  f'theorem checkB{ROW}_of (G : List (ℕ × List ℕ)) (V : List (ℕ × ℕ))\n'
  f'    (hS0 : ∀ z, ∑ k : Fin 1152, sqS (qv qT{ROW}) (famW k z) =\n'
  f'      ((G.zip V).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum)\n'
  f'    (L : List (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ)) (hLf : L.map Prod.fst = G.zip V) (hL : L.length = {NO})\n'
  f'    (hfin : finW remRT {last} false row{ROW}.NS L 0 = true) :\n'
  f'    CheckBOrbitY {T0s} {T1s} row{ROW}.OD (rhoOf row{ROW}.D rp{ROW})\n'
  f'      (((rp{ROW}.map fun t => t.2.2).sum : ℚ) / row{ROW}.D) := by\n'
  f'  refine row{ROW}.checkB_row (by rw [row{ROW}_aq, row{ROW}_ap]; norm_num) (by rw [row{ROW}_bq, row{ROW}_bp]; norm_num)\n'
  f'    (by rw [row{ROW}_D]; norm_num) (fun f => by cases f <;> simp [RowD.fSc, row{ROW}_aq, row{ROW}_bq]) ?_\n'
  f'    (List.all_eq_true.1 (by decide +kernel)) (List.all_eq_true.1 (by decide +kernel))\n'
  f'    ms{ROW} (List.all_eq_true.1 (by decide +kernel)) rp{ROW} [] []\n'
  f'    (identity_of_segs qT{ROW} G V hS0 remRT (by norm_num) lg{ROW} segs{ROW} {last}\n'
  f'      segsOK{ROW} false row{ROW}.NS L hLf hL hfin) ?_\n'
  f'  · intro g hg\n    rw [row{ROW}_grams] at hg\n'
  f'    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg\n'
  f'    rcases hg with ' + ' | '.join('rfl' for _ in grams) + '\n'
  + ''.join(f'    · exact gramOK{ROW}_{gi}\n' for gi in range(len(grams))) +
  f'  · rw [row{ROW}_nu, row{ROW}_D]\n    have e := congrArg (Nat.cast (R := ℚ)) rpSum{ROW}\n'
  f'    rw [Nat.cast_list_sum, List.map_map] at e\n    simp only [Function.comp_def] at e\n    rw [e]\n    norm_num [sv]\n')
wr(f'Check{ROW}', imps, body, f'The orbit certificate of row {ROW}')
log('assembly written')

wr(f'Final{ROW}', [f'{MOD}.Rem.Check{ROW}', f'{MOD}.Rem.Fin{ROW}'],
   f'lemma wlLen{ROW} : (memAll.zip val{ROW}All).length ≤ wl{ROW}.length := by decide +kernel\n'
   f'lemma lLen{ROW} : ((memAll.zip val{ROW}All).zip wl{ROW}).length = {NO} := by decide +kernel\n\n'
   f'/-- **The orbit certificate of row {ROW}.** -/\n'
   f'theorem checkB{ROW} : CheckBOrbitY {T0s} {T1s} row{ROW}.OD (rhoOf row{ROW}.D rp{ROW})\n'
   f'    (((rp{ROW}.map fun t => t.2.2).sum : ℚ) / row{ROW}.D) :=\n'
   f'  checkB{ROW}_of memAll val{ROW}All reynS0{ROW} _ (List.map_fst_zip wlLen{ROW}) lLen{ROW} fin{ROW}\n',
   f'The orbit certificate of row {ROW}, assembled')
wr('All', [f'{MOD}.Rem.Final{r}' for r in ('B1', 'B2', 'B3')],
   '/-- **The captureB orbit data check**: the three class B rows from their orbit certificates. -/\n'
   'theorem capBOrbitYDataCheck : CapBOrbitYDataCheck :=\n'
   '  ⟨⟨_, _, _, checkBB1⟩, ⟨_, _, _, checkBB2⟩, ⟨_, _, _, checkBB3⟩⟩\n',
   'The captureB orbit data check')
