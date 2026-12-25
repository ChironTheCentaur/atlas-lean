"""Generate the captureB S0 kernel modules for OrbitS0.reyn_sqS_of (atlas-lean, Capture/S0/).

Inputs: the Lean source OrbitGroup.lean (the 1152 stored signed permutations) and qy_<row>.json
(the 17 generators of each row in the y coordinates, exact integers; made from the cert npz by
r7c s0.gen_y).  Output: Lean modules under MathlibExt/Geometry/SpherePackingDimensionFour/Capture/S0/.
Everything the modules claim is re-checked by the Lean kernel; this script is untrusted.

Pieces of consecutive orbits (<= MAXM members).  Member entry = code + 2^28 sign + 2^29 witness,
code = a + 128 b + 16384 c + 2097152 d of the sorted 4-tuple a<=b<=c<=d over 0..96 (96 = constant 1).
usage: gen_s0.py REPO_ROOT [--rows B1,B2,B3] [--only i,j] [--plant-route K] [--plant-val ROW:K]
"""
import sys, os, re, json, itertools, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
CAP = 'MathlibExt/Geometry/SpherePackingDimensionFour/Capture'
MAXM = int(os.environ.get('MAXM', '15000'))
out = sys.argv[1]; args = sys.argv[2:]
rows = ['B1', 'B2', 'B3']; plant_route = None; plant_val = None; only = None
for i, a in enumerate(args):
    if a == '--rows': rows = args[i+1].split(',')
    if a == '--plant-route': plant_route = int(args[i+1])
    if a == '--plant-val': r, k = args[i+1].split(':'); plant_val = (r, int(k))
    if a == '--only': only = [int(x) for x in args[i+1].split(',')]

def _nat(expr):
    tot = 0
    for t in expr.split('+'):
        t = t.strip()
        if '<<<' in t:
            a, b = t.split('<<<'); tot += int(a.strip(), 0) << int(b.strip())
        else: tot += int(t, 0)
    return tot
def famS():
    src = open(os.path.join(out, CAP, 'OrbitGroup.lean')).read(); codes = []
    for k in range(18):
        body = re.search(r"def codes%d : List \(ℕ × ℕ\) := \[(.*?)\]\n" % k, src, re.S).group(1)
        for P, S in re.findall(r"\(([^,]*),\s*([^)]*)\)", body):
            codes.append((_nat(P), _nat(S)))
    assert len(codes) == 1152, len(codes)
    p = np.zeros((1152, 96), np.int64); neg = np.zeros((1152, 96), bool)
    for k, (P, S) in enumerate(codes):
        for c in range(96):
            p[k, c] = ((P >> (7 * c)) % 128) % 96; neg[k, c] = (S >> c) & 1
    return p, neg
def build():
    p, neg = famS()
    PA = np.concatenate([p, np.full((1152, 1), 96)], 1)
    SA = np.concatenate([np.where(neg, -1, 1), np.ones((1152, 1), int)], 1)
    lex = np.array(list(itertools.combinations_with_replacement(range(97), 4)), dtype=np.int64)
    c128 = lex[:, 0] + (lex[:, 1] << 7) + (lex[:, 2] << 14) + (lex[:, 3] << 21)
    perm = np.argsort(c128); mons = lex[perm]; code = c128[perm]; assert (np.diff(code) > 0).all()
    def enc(M): return M[..., 0] + (M[..., 1] << 7) + (M[..., 2] << 14) + (M[..., 3] << 21)
    N = len(code); orb = np.full(N, -1, np.int32); wit = np.zeros(N, np.int16); sgn = np.zeros(N, np.int8)
    reps = []; ptr = 0
    while True:
        while ptr < N and orb[ptr] >= 0: ptr += 1
        if ptr == N: break
        r = mons[ptr]; img = np.sort(PA[:, r], 1); c = enc(img); s = np.prod(SA[:, r], 1)
        assert c.min() == code[ptr]
        pos = np.searchsorted(code, c); assert (code[pos] == c).all()
        up, first = np.unique(pos, return_index=True)
        o = len(reps); assert (orb[up] < 0).all(); orb[up] = o; wit[up] = first; sgn[up] = s[first]
        reps.append(ptr)
    return dict(mons=mons, code=code, orb=orb, wit=wit, sgn=sgn, reps=np.array(reps))
PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563]
def pidx_table():
    P = np.full((97, 97), -1, np.int64); k = 0
    for x in range(97):
        for y in range(x, 97): P[x, y] = P[y, x] = k; k += 1
    return P
def splits(T):
    P = pidx_table(); M = T['mons']; u = []
    for (x, y), (z, w) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        a = P[M[:, x], M[:, y]]; b = P[M[:, z], M[:, w]]; u.append((np.minimum(a, b), np.maximum(a, b)))
    use2 = ~((u[1][0] == u[0][0]) & (u[1][1] == u[0][1]))
    use3 = ~(((u[2][0] == u[0][0]) & (u[2][1] == u[0][1])) | ((u[2][0] == u[1][0]) & (u[2][1] == u[1][1])))
    return u, [np.ones(len(M), bool), use2, use3]
def gram_mod(Qy, p):
    Qm = np.array([[int(x) % p for x in row] for row in Qy], dtype=np.int64)
    Qs = np.where(Qm > p // 2, Qm - p, Qm); sg = np.sign(Qs); A = np.abs(Qs)
    L = [((A >> (15*l)) & 32767) * sg for l in range(2)]; G = np.zeros((4753, 4753), np.int64)
    for l in range(2):
        for l2 in range(2):
            Pr = (L[l].T.astype(np.float64) @ L[l2].astype(np.float64)); assert np.abs(Pr).max() < 2**52
            G = (G + (Pr.astype(np.int64) % p) * pow(2, 15*(l+l2), p)) % p
    return G
def orbit_sums_S0(Qy, T):
    """A_o = sum over members m of orbit o of sign(m) coef(m), exact by CRT (the kernel re-checks it)."""
    u, use = splits(T); NO = len(T['reps']); res = []
    for p in PRIMES:
        G = gram_mod(Qy, p); coef = np.zeros(len(T['mons']), np.int64)
        for (a, b), us in zip(u, use):
            w = np.where(a == b, 1, 2); coef = (coef + np.where(us, G[a, b] * w % p, 0)) % p
        v = (coef * T['sgn'].astype(np.int64)) % p
        acc = np.zeros(NO, dtype=object)
        for o, x in zip(T['orb'].tolist(), v.tolist()): acc[o] += x
        res.append([int(x) % p for x in acc])
    M = 1
    for p in PRIMES: M *= p
    outv = []
    for o in range(NO):
        x = 0
        for p, r in zip(PRIMES, res):
            Mi = M // p; x = (x + int(r[o]) * Mi * pow(Mi, -1, p)) % M
        outv.append(x - M if x > M // 2 else x)
    return outv, M
T = build()
mons = T['mons']; orb = T['orb']; sgn = T['sgn']; wit = T['wit']; reps = T['reps']; NO = len(reps)
code = T['code'].astype(np.int64)
ent = code + ((sgn < 0).astype(np.int64) << 28) + (wit.astype(np.int64) << 29)
order = np.argsort(orb, kind='stable'); starts = np.searchsorted(orb[order], np.arange(NO + 1))
repc = code[reps]; assert (np.diff(repc) > 0).all()
# pieces
pieces = []; cur = []; cm = 0
for o in range(NO):
    sz = starts[o+1] - starts[o]
    if cur and cm + sz > MAXM: pieces.append(cur); cur = []; cm = 0
    cur.append(o); cm += sz
pieces.append(cur)
NP = len(pieces); print('pieces', NP, 'max members', max(starts[p[-1]+1] - starts[p[0]] for p in pieces))
NS = 'D4Packing.Capture.Files'
HDR = '''/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

'''
MOD = 'MathlibExt.Geometry.SpherePackingDimensionFour.Capture'
def w(path, txt):
    os.makedirs(os.path.dirname(path), exist_ok=True); open(path, 'w', newline='\n').write(txt)
base = os.path.join(out, CAP, 'S0')
meta = dict(pieces=[])
for i, P in enumerate(pieces):
    lo = 0 if i == 0 else int(repc[P[0]]); hi = int(repc[pieces[i+1][0]]) if i + 1 < NP else 1 << 28
    n = int(starts[P[-1]+1] - starts[P[0]])
    meta['pieces'].append(dict(i=i, lo=lo, hi=hi, n=n, orbits=len(P)))
    if only is not None and i not in only: continue
    gs = []
    for o in P:
        e = ent[order[starts[o]:starts[o+1]]].tolist()
        if plant_route == i and o == P[len(P)//2]: e[len(e)//2] ^= 1 << 28   # flip one sign bit
        gs.append(f'({int(repc[o])}, [{",".join(map(str, e))}])')
    w(f'{base}/Mem{i:03d}.lean', HDR + f'public import {MOD}.OrbitS0\n\n@[expose] public section\n\n'
      f'/-! Orbit member lists, piece {i} of {NP} (generated by gen_s0.py; checked by `Route{i:03d}`). -/\n\n'
      f'namespace {NS}\n\nset_option maxRecDepth 200000 in\n/-- Orbit groups of piece {i}. -/\ndef mem{i:03d} : List (ℕ × List ℕ) := [\n' + ',\n'.join(gs) + f']\n\nend {NS}\n')
    w(f'{base}/Route{i:03d}.lean', HDR + f'public import {MOD}.S0.Mem{i:03d}\n\n@[expose] public section\n\n'
      f'/-! Routing check of piece {i}. -/\n\nnamespace {NS}\n\n/-- Piece {i} passes the routing check. -/\n'
      f'theorem route{i:03d} : pieceOK mem{i:03d} {lo} {hi} {n} = true := by decide +kernel\n\nend {NS}\n')
J = 17; C = 1 << 41; KO = 1 << 126
def pid(x, y): return x*97 - x*(x-1)//2 + (y-x)
for r in rows:
    Qy = np.array(json.load(open(os.path.join(HERE, f'qy_{r}.json')))['Qy'], dtype=object)
    Lx, Mcrt = orbit_sums_S0(Qy, T); assert max(abs(x) for x in Lx) * 4 < Mcrt
    meta.setdefault('vals', {})[r] = [str(x) for x in Lx]
    leaves = []
    for x in range(97):
        for y in range(x, 97):
            k = pid(x, y); q = [int(Qy[j, k]) for j in range(J)]
            assert all(abs(v) < C for v in q)
            X = sum((q[j]+C) << (128*j) for j in range(J)); Y = sum((q[j]+C) << (128*(J-1-j)) for j in range(J))
            kap = C*sum(q) + 17*C*C//2
            leaves.append((X, Y + ((kap+KO) << 2176)))
    assert len(leaves) == 4753
    leaves += [(0, 0)] * (8192 - 4753)
    def tr(ix, d):
        if d == 0: a, b = leaves[ix[0]]; return f'(.lf 0x{a:x} 0x{b:x})'
        return f'(.nd {tr(ix[0::2], d-1)} {tr(ix[1::2], d-1)})'
    w(f'{base}/QT{r}.lean', HDR + f'public import {MOD}.OrbitS0\n\n@[expose] public section\n\n'
      f'/-! The packed q table of row {r} (generated by gen_s0.py from s0_{r}.pkl). -/\n\nnamespace {NS}\n\n'
      f'set_option maxRecDepth 200000 in\n/-- The q table of row {r}. -/\ndef qT{r} : NT := {tr(list(range(8192)), 13)}\n\n'
      f'set_option maxRecDepth 200000 in\n/-- Every leaf of the q table of row {r} is well formed. -/\n'
      f'theorem leaves{r} : leavesK qT{r} 4753 = true := by decide +kernel\n\nend {NS}\n')
    for i, P in enumerate(pieces):
        if only is not None and i not in only: continue
        vs = []
        for o in P:
            v = int(Lx[o])
            if plant_val == (r, i) and o == P[len(P)//2]: v += 1
            vs.append(f'({max(v, 0)}, {max(-v, 0)})')
        w(f'{base}/Val{r}_{i:03d}.lean', HDR + f'public import {MOD}.S0.Mem{i:03d}\npublic import {MOD}.S0.QT{r}\n\n'
          f'@[expose] public section\n\n/-! Orbit values of row {r}, piece {i}, and their check. -/\n\nnamespace {NS}\n\n'
          f'set_option maxRecDepth 200000 in\n/-- Orbit values `(vp, vn)` (value `vp − vn`) of row {r}, piece {i}. -/\n'
          f'def val{r}_{i:03d} : List (ℕ × ℕ) := [' + ', '.join(vs) + ']\n\n'
          f'set_option maxRecDepth 200000 in\n/-- Row {r}, piece {i} passes the value check. -/\n'
          f'theorem gok{r}_{i:03d} : gokZ qT{r} mem{i:03d} val{r}_{i:03d} = true := by decide +kernel\n\nend {NS}\n')
json.dump(meta, open(os.path.join(base, 's0_pieces.json'), 'w'), indent=0)
# ---- assembly modules (one per row): the S0 orbit sum from all pieces
sel = list(range(NP)) if only is None or os.environ.get('ASM_SUBSET') is None else only
def nested(names):
    return names[0] if len(names) == 1 else f'({names[0]} ++ {nested(names[1:])})'
def nterm(lem, ths):
    return ths[0] if len(ths) == 1 else f'({lem} {ths[0]} {nterm(lem, ths[1:])})'
def nsum(ns):
    return str(ns[0]) if len(ns) == 1 else f'({ns[0]} + {nsum(ns[1:])})'
memAll = nested([f'mem{i:03d}' for i in sel])
lo0 = meta['pieces'][sel[0]]['lo']; hiL = meta['pieces'][sel[-1]]['hi']
ntot = sum(meta['pieces'][i]['n'] for i in sel)
imps = ''.join(f'public import {MOD}.S0.Route{i:03d}\n' for i in sel)
w(f'{base}/Route.lean', HDR + imps + '\n@[expose] public section\n\n/-! The routing check of all pieces. -/\n\n'
  f'namespace {NS}\n\nset_option maxRecDepth 200000\n\n/-- All orbit groups. -/\ndef memAll : List (ℕ × List ℕ) := {memAll}\n\n'
  f'/-- All pieces together pass the routing check. -/\ntheorem routeAll : pieceOK memAll {lo0} {hiL} {ntot} = true := by\n'
  f'  have h : pieceOK {memAll} {lo0} {hiL} {nsum([meta["pieces"][i]["n"] for i in sel])} = true :=\n'
  f'    {nterm("pieceOK_append", [f"route{i:03d}" for i in sel])}\n  exact h\n\nend {NS}\n')
for r in rows:
    imps = f'public import {MOD}.S0.Route\n' + ''.join(f'public import {MOD}.S0.Val{r}_{i:03d}\n' for i in sel)
    valAll = nested([f'val{r}_{i:03d}' for i in sel])
    body = (f'/-- All orbit values of row {r}. -/\ndef val{r}All : List (ℕ × ℕ) := {valAll}\n\n'
      f'/-- All pieces of row {r} pass the value check. -/\ntheorem gok{r}All : gokZ qT{r} memAll val{r}All = true :=\n'
      f'  {nterm("gokZ_append _", [f"gok{r}_{i:03d}" for i in sel])}\n')
    if ntot == 3921225:
        body += (f'\n/-- **The S0 orbit sum of row {r}.** -/\ntheorem reynS0{r} (z : Fin 96 → ℝ) :\n'
          f'    ∑ k : Fin 1152, sqS (qv qT{r}) (famW k z) =\n'
          f'      ((memAll.zip val{r}All).map fun gv => ((gv.2.1 : ℝ) - gv.2.2) * orbE (dec gv.1.1) z).sum :=\n'
          f'  reyn_sqS_of qT{r} leaves{r} memAll val{r}All routeAll gok{r}All z\n')
    w(f'{base}/Sum{r}.lean', HDR + imps + f'\n@[expose] public section\n\n/-! The S0 orbit sum of row {r}. -/\n\n'
      f'namespace {NS}\n\nset_option maxRecDepth 200000\n\n' + body + f'\nend {NS}\n')
json.dump(meta, open(os.path.join(base, 's0_pieces.json'), 'w'), indent=0)
