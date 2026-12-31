#!/usr/bin/env python3
"""[c2820 port of scripts/jaswal_ladder/base/gen_pairs_base.py @ e01ffe0a3d: data module RootB/Data/F28_20_m<k>,
namespaces and output path changed, every file takes the ROOTB path and the per-piece covers; the planner and the
emitted proofs are unchanged.]
Generate RootB/Bind/F28_20_m<k>Pairs.lean (was Ladder/Bind/F<N>_<m>Pairs.lean): the pair rows of a base-form ladder file on the statement's domain.

Usage (atlas-lean root, lake on PATH, Ladder/Data/<NAME> built): gen_pairs_base.py NAME [OUT.lean] [--plant k]
Adapted from BB7-T2d/p3/tools/gen_pairs_t2d.py (slice files), counts removed. Steps:
1. #eval in Lean: for each pair type p of `tab`, q = lcm of the denominators of rowA/B1/B2 and the integer lists rowZ
   (the planner works on Lean's own lists), and hF, bF, wF, upP;
2. Lz = q * upP[p]; charts with the file's integer h', b, w (E = 10^6): eight on the box if h_r + h_s <= 1, else ten
   on the box cut by a + b <= 1; dyadic covers with exact Bernstein pre-checks;
3. emits per pair rowZOK, the chart checks, the ubar bounds (all `decide +kernel`) and
   `pair_r_s : Charts.PairBound (S.h r) (S.h s) b w w' (boundOf tab.ps upP (r, s)) (rowP S tab.fd tab.md (r, s))`.
A file with forms of Lemma 4.4 (b) (ROOTB: F22_5) uses the lists rowAX/rowB1X/rowB2X of Ladder/RootBRows.lean (base row plus
the forms (b), scaled by lamS) and the row `rowPB S <tab.fd, rb> tab.md p`.
--plant k: Lz of pair k below -sum|coefficients| (so the row exceeds it everywhere): the kernel must reject it."""
import sys, os, subprocess, ast, re, tempfile
from fractions import Fraction
from math import comb
atlas = os.getcwd()
argv = sys.argv[1:]
plant = None
if '--plant' in argv:
    i_ = argv.index('--plant'); plant = int(argv[i_ + 1]); del argv[i_:i_ + 2]
name = argv[0]
PK = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs'
assert re.fullmatch(r'F28_20_m[678]', name), name
out = argv[1] if len(argv) > 1 else os.path.join(atlas, PK.replace('.', '/'), 'RootB/Bind/%sPairs.lean' % name)
E = 10 ** 6; d = E * E
PIECES = True           # long covers: one kernel check per piece (Ladder/CoverPieces.lean)
ROOTB = 'X_28_20_m' + name[-1]      # the module RootB/Data/<X> of the file's forms (b)
RB = ' rb' if ROOTB else ''; X = 'X' if ROOTB else ''
RBDEF = 'D4Packing.CasePairs.RootB.%s.tab.rb lamS' % ROOTB
probe = os.path.join(tempfile.mkdtemp(), 'probe_%s.lean' % name)
open(probe, 'w').write(('''import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Data.%s
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut
@IMP@
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.%s
@OPEN@
#eval (tab.ps.map fun p =>
  let D := tab.rowData ubar p
  let l := rowA@X@ tab.fd@RB@ D p.1 p.2 ++ rowB1@X@ tab.fd@RB@ D p.1 p.2 ++ rowB2@X@ tab.fd@RB@ D p.1 p.2
  let q := l.foldl (fun a x => Nat.lcm a x.den) 1
  ((p.1 : ℕ), (p.2 : ℕ), q, QPoly.toZ (rowA@X@ tab.fd@RB@ D p.1 p.2) q, QPoly.toZ (rowB1@X@ tab.fd@RB@ D p.1 p.2) q,
    QPoly.toZ (rowB2@X@ tab.fd@RB@ D p.1 p.2) q, upP))
#eval IO.println "SPLIT_MARK"
#eval (hF, bF, wF)
''' % (name, name)).replace('@X@', X).replace('@RB@', RB)
    .replace('@IMP@', 'import %s.Ladder.RootBRows\nimport %s.RootB.Data.%s' % (PK, PK, ROOTB) if ROOTB else '')
    .replace('@OPEN@', 'open D4Packing.CasePairs.Ladder.LRootB\ndef rb := %s' % RBDEF if ROOTB else ''))
r = subprocess.run(['lake', 'env', 'lean', probe], cwd=atlas, capture_output=True, text=True, timeout=3000)
os.remove(probe)
assert r.returncode == 0, r.stdout + r.stderr
outs = r.stdout.strip().split('SPLIT_MARK')
assert len(outs) == 2, r.stdout[:500]
data = ast.literal_eval(outs[0].replace('(', '[').replace(')', ']'))
hb = ast.literal_eval(outs[1].replace('(', '[').replace(')', ']'))
raw = {'h': hb[0], 'b': hb[1], 'w': hb[2]}

def pmul(p, q):
    if not p or not q: return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i + j] += a * b
    return r
def padd(*ps):
    n = max(len(p) for p in ps); return [sum(p[i] for p in ps if i < len(p)) for i in range(n)]
def hom(u, D, N, p):
    p = p + [0] * (N + 1 - len(p)); res = [0] * (N + 1); pw = [1]
    for j in range(N + 1):
        if p[j]:
            for k, c in enumerate(pw): res[k] += p[j] * c * D ** (N - j)
        pw = pmul(pw, u)
    return res
def bern_ok(c, N):
    c = c + [0] * (N + 1 - len(c))
    return all(sum(Fraction(comb(k, j), comb(N, j)) * c[j] for j in range(k + 1)) >= 0 for k in range(N + 1))
def cover(Q, M, lo, w, depth, D, maxdepth=18):
    if bern_ok(hom([lo, w], D, M, Q), M): return [(lo, w, depth)]
    if depth == maxdepth: return None
    l = cover(Q, M, 2 * lo, w, depth + 1, 2 * D)
    if l is None: return None
    rr = cover(Q, M, 2 * lo + w, w, depth + 1, 2 * D)
    return None if rr is None else l + rr
def vtx(H, i): return H if i else 0
def zlit(z):
    h = '%x' % abs(z); h = '0' * ((-len(h)) % 64) + h
    cs = [str(int(h[i:i + 64], 16)) for i in range(0, len(h), 64)]
    return 'zc %s [\n    %s]' % ('true' if z < 0 else 'false', ',\n    '.join(cs))

L = []
L.append('''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0).
-/
module

public import %s.RootB.Data.%s
public import %s.T2d.PairCut
public import %s.T2d.TabScalars%s

/-!
# 28-20 file `%s`: the pair rows with the forms (b) (generated)

Generated by `scripts/jaswal_c2820_cert/gen_pairs_2820.py` (port of `scripts/jaswal_ladder/base/gen_pairs_base.py`). For each pair type: the integer encoding (`rowZOK`),
the charts of the file's box (cut by `a + b ≤ 1` where the marks sum past 1) and `ū ≤ h'`, all checked by the
kernel, give the bound of the bridge's pair row on the statement's domain.
-/

@[expose] public section

set_option autoImplicit false
''' % (PK, name, PK, PK, ('\npublic import %s.Ladder.RootBRows\npublic import %s.RootB.Data.%s' % (PK, PK, ROOTB) if ROOTB else '') + ('\npublic import %s.Ladder.CoverPieces' % PK if PIECES else ''), name))
NS = 'D4Packing.CasePairs.RootB.Bind.%s.Pairs' % name
L.append('namespace %s\n' % NS)
L.append('open D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary\nopen D4Packing.CasePairs.Ordinary.%s D4Packing.CasePairs.Ladder\n' % name)
if PIECES: L.append('open D4Packing.Reduction\n')
if ROOTB:
    L.append('open D4Packing.CasePairs.Ladder.LRootB\n')
    L.append('/-- The forms (b) of the file on the scale of `tab`. -/\nabbrev rb : RootBData (Fin 2) := %s\n' % RBDEF)
    L.append('theorem hpos : ∀ r, 0 < ubar r := by\n  decide +kernel\n')
L.append('theorem keys : tab.flowKeysOK = true := by\n  decide +kernel\n')
for r_ in range(len(raw['h'])):
    L.append('theorem ubar_%d : 0 ≤ ubar %d ∧ ubar %d ≤ (%d : ℤ) / (%d : ℤ) := by\n  decide +kernel\n'
             % (r_, r_, r_, raw['h'][r_], E))
summary = []
for k, (r, s, q, A, B1, B2, upP) in enumerate(data):
    N = max(len(A), len(B1), len(B2)) - 1
    Lz = q * upP[k]
    if plant == k: Lz = -(sum(map(abs, A)) + sum(map(abs, B1)) + sum(map(abs, B2))) - 1
    H1, H2 = raw['h'][r], raw['h'][s]
    Bb, W1, W2 = raw['b'][r][s], raw['w'][r][s], raw['w'][s][r]
    def chartQ(u, ua, ub):
        inner = padd([E * c for c in hom(u, d, N, A)], pmul(ua, hom(u, d, N, B1)), pmul(ub, hom(u, d, N, B2)))
        return padd([Lz * E * d ** N], [-x for x in inner])
    env = {'Bb': Bb, 'W1': W1, 'W2': W2, 'E': E, 'H1': H1, 'H2': H2}
    def ev(x): return eval(x, {}, dict(env))
    def sub(t):
        return re.sub(r'\b(Bb|W1|W2|E|H1|H2)\b', lambda m: '(%d : ℤ)' % env[m.group(1)], t)
    def vT(a, b):
        return '[-(E ^ 2), Bb * E + W1 * %s + W2 * %s + E ^ 2] (E ^ 2) %d E [%s] [%s]' % (a, b, N, a, b)
    def eT(pa, pb, da, db):
        return ('[Bb * E + W1 * %s + W2 * %s, W1 * %s + W2 * %s] (E ^ 2) %d E [%s, %s] [%s, %s]'
                % (pa, pb, da, db, N, pa, da, pb, db))
    def vQ(a, b):
        a, b = ev(a), ev(b); assert Bb * E + W1 * a + W2 * b + d > 0
        return chartQ([-d, Bb * E + W1 * a + W2 * b + d], [a], [b])
    def eQ(pa, pb, da, db):
        pa, pb, da, db = ev(pa), ev(pb), ev(da), ev(db)
        return chartQ([Bb * E + W1 * pa + W2 * pb, W1 * da + W2 * db], [pa, da], [pb, db])
    assert 0 < H1 <= E and 0 <= H2 <= E
    if H2 == 0: regime = 'flat'
    elif H1 + H2 <= E: regime = 'box'
    else: regime = 'cut'
    covs = {}
    if regime == 'box':
        for i in (0, 1):
            for j in (0, 1):
                capV = Bb * E + W1 * vtx(H1, i) + W2 * vtx(H2, j)
                assert capV + d > 0
                covs['v', i, j] = (chartQ([-d, capV + d], [vtx(H1, i)], [vtx(H2, j)]), None)
        for j in (0, 1):
            covs['a', j] = (chartQ([Bb * E + W2 * vtx(H2, j), W1 * H1], [0, H1], [vtx(H2, j)]), None)
        for i in (0, 1):
            covs['b', i] = (chartQ([Bb * E + W1 * vtx(H1, i), W2 * H2], [vtx(H1, i)], [0, H2]), None)
    else:
        VS = [('00', '0', '0'), ('10', 'H1', '0')]
        ES = [('1', '0', '0', 'H1', '0')]
        if regime == 'cut':
            VS += [('01', '0', 'H2'), ('A', 'H1', '(E - H1)'), ('B', '(E - H2)', 'H2')]
            ES += [('2', '0', '0', '0', 'H2'), ('3', 'H1', '0', '0', '(E - H1)'),
                   ('4', '0', 'H2', '(E - H2)', '0'),
                   ('5', '(E - H2)', 'H2', '(H1 + H2 - E)', '-(H1 + H2 - E)')]
        for nm_, a, b in VS: covs['k' + nm_] = (vQ(a, b), vT(a, b))
        for nm_, pa, pb, da, db in ES: covs['k' + nm_] = (eQ(pa, pb, da, db), eT(pa, pb, da, db))
    cd = {}; pieces = 0
    for key, (Q, _) in covs.items():
        M = len(Q) - 1
        lv = cover(Q, M, 0, 1, 0, 1)
        if lv is None:
            if plant == k: cd[key] = (1, M, [1]); continue
            from fractions import Fraction as Fr_
            mn = min((sum(Fr_(cq) * Fr_(i, 400) ** j for j, cq in enumerate(Q)), i) for i in range(401))
            print('NO COVER', (r, s), key, 'min on grid t=i/400 negative:', mn[0] < 0, 'at i', mn[1], 'rel', float(mn[0] / max(abs(c_) for c_ in Q)))
            sys.exit('pair %s chart %s: no cover' % ((r, s), key))
        dep = max(dp for _, _, dp in lv); D = 2 ** dep
        cd[key] = (D, M, [w * 2 ** (dep - dp) for _, w, dp in lv]); pieces += len(lv)
    summary.append(((r, s), regime, N, q.bit_length(), pieces))
    def cdl(t): return '(%d, %d, %s)' % (t[0], t[1], '[' + ', '.join(map(str, t[2])) + ']')
    nm = '%d_%d' % (r, s)
    def pieces_thm(key, qtext, c):
        # one `oneOK` theorem per piece with literal ends, then the cover check from them
        D, M, ws = c; Qn = 'Q%s_%s' % (key, nm); u = 0; ends = []
        L.append('/-- The chart polynomial `%s` of the pair row `(%d, %d)`. -/\ndef %s : List ℤ :=\n  chartQ rz_%s %s\n' % (key, r, s, Qn, nm, qtext))
        for i, w in enumerate(ws):
            L.append('theorem %s_%s_p%d : oneOK %s ([%d, %d], %d, %d) = true := by\n  decide +kernel\n' % (key, nm, i, Qn, u, w, D, M))
            ends.append((u, w)); u += w
        assert u == D
        t = 'CoverPieces.last %s_%s_p%d (by norm_num)' % (key, nm, len(ws) - 1)
        for i in range(len(ws) - 2, -1, -1):
            t = 'CoverPieces.cons %s_%s_p%d (by norm_num) (by norm_num : ((%d : ℤ) + %d = %d)) <|\n    %s' % (key, nm, i, ends[i][0], ends[i][1], ends[i + 1][0], t)
        L.append('theorem %s_%s : coverChk %s\n    %s = true :=\n  CoverPieces.chk (\n    %s)\n    (by norm_num) (by norm_num)\n' % (key, nm, Qn, cdl(c), t))
    pr = '((%d : Fin %d), (%d : Fin %d))' % (r, len(raw['h']), s, len(raw['h']))
    L.append('theorem z_%s : rowZ%sOK tab.fd%s (tab.rowData ubar %s) %s.1 %s.2 %d %d := by\n  decide +kernel\n'
             % (nm, X, RB, pr, pr, pr, q, N))
    L.append('/-- The bound of the pair row `(%d, %d)` times `q`. -/\ndef lz_%s : ℤ :=\n  %s\n' % (r, s, nm, zlit(Lz)))
    def lst(l): return '[\n    ' + ',\n    '.join(zlit(x) if abs(x) >= 10 ** 60 else str(x) for x in l) + ']'
    L.append('/-- The pair row `(%d, %d)` in integers (literal). -/\ndef rz_%s : PairRowZ :=\n  ⟨%s,\n  %s,\n  %s,\n  %d, lz_%s⟩\n'
             % (r, s, nm, lst(A), lst(B1), lst(B2), q, nm))
    L.append('theorem e_%s : rowZ%s tab.fd%s (tab.rowData ubar %s) %s.1 %s.2 %d lz_%s = rz_%s := by\n  decide +kernel\n'
             % (nm, X, RB, pr, pr, pr, q, nm, nm))
    L.append('theorem bd_%s : (lz_%s : ℝ) / (%d : ℕ) = FileTab.boundOf tab.ps upP %s := by\n'
             '  have hZ : lz_%s = ((tab.ps.zip upP).lookup %s).getD 0 * (%d : ℤ) := by\n    decide +kernel\n'
             '  have hq : ((%d : ℕ) : ℝ) ≠ 0 := by positivity\n'
             '  unfold FileTab.boundOf\n  rw [hZ, div_eq_iff hq]\n  push_cast\n  rfl\n'
             % (nm, nm, q, pr, nm, pr, q, q))
    head = ('/-- **The bound of the pair row `(%d, %d)`** on its domain (%s charts). -/\n'
            'theorem pair_%s {ι : Type} [Fintype ι] (S : System (Fin %d) ι) (hh : ∀ r, S.h r = ubar r)\n'
            '    (hn : ∀ r, ncl S.cls r = tab.n.getD r 0) :\n'
            '    Charts.PairBound (S.h %d) (S.h %d)\n'
            '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
            '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
            '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
            '      (FileTab.boundOf tab.ps upP %s) (%s tab.md %s) := by\n'
            '  rw [← bd_%s]\n'
            % (r, s, regime, nm, len(raw['h']), r, s, Bb, E, W1, E, W2, E, pr, 'rowPB S ⟨tab.fd, rb⟩' if ROOTB else 'rowP S tab.fd', pr, nm))
    facts = ('rowFactsB tab rb S ubar hh (fun r => by rw [hh]; exact_mod_cast hpos r) hn keys' if ROOTB
             else 'tab.rowFacts S ubar hh hn keys')
    if regime == 'box':
        L.append('/-- The covers of the charts of the pair row `(%d, %d)`. -/\ndef cv_%s : ChartCovers where' % (r, s, nm))
        L.append('  v i j := if i then (if j then %s else %s) else (if j then %s else %s)'
                 % (cdl(cd['v', 1, 1]), cdl(cd['v', 1, 0]), cdl(cd['v', 0, 1]), cdl(cd['v', 0, 0])))
        L.append('  ea j := if j then %s else %s' % (cdl(cd['a', 1]), cdl(cd['a', 0])))
        L.append('  eb i := if i then %s else %s\n' % (cdl(cd['b', 1]), cdl(cd['b', 0])))
        if PIECES:
            bl = {0: 'false', 1: 'true'}; e2 = '((%d : ℤ) ^ 2)' % E; zz = lambda x: '(%d : ℤ)' % x
            cp = lambda i, j: 'capV %d %d %d %d %d %d %s %s' % (Bb, W1, W2, H1, H2, E, bl[i], bl[j])
            vz = lambda h, i: 'vtxZ %d %s' % (h, bl[i])
            for i in (0, 1):
                for j in (0, 1):
                    pieces_thm('v%d%d' % (i, j), '[-%s, %s + %s] %s %d %s [%s] [%s]' % (e2, cp(i, j), e2, e2, N, zz(E), vz(H1, i), vz(H2, j)), cd['v', i, j])
            for j in (0, 1):
                pieces_thm('a%d' % j, '[%s * %s + %s * %s, %s * %s] %s %d %s [0, %s] [%s]' % (zz(Bb), zz(E), zz(W2), vz(H2, j), zz(W1), zz(H1), e2, N, zz(E), zz(H1), vz(H2, j)), cd['a', j])
            for i in (0, 1):
                pieces_thm('b%d' % i, '[%s * %s + %s * %s, %s * %s] %s %d %s [%s] [0, %s]' % (zz(Bb), zz(E), zz(W1), vz(H1, i), zz(W2), zz(H2), e2, N, zz(E), vz(H1, i), zz(H2)), cd['b', i])
            L.append('theorem c_%s : chartsOK rz_%s %d %d %d %d %d %d %d cv_%s = true := by\n' % (nm, nm, N, Bb, W1, W2, H1, H2, E, nm) +
                     '  refine CoverPieces.charts ⟨by decide +kernel, by decide +kernel⟩ (fun i j => ?_) (fun j => ?_) (fun i => ?_)\n'
                     '  · cases i <;> cases j\n' + ''.join('    · exact v%d%d_%s\n' % (i, j, nm) for i in (0, 1) for j in (0, 1)) +
                     '  · cases j\n    · exact a0_%s\n    · exact a1_%s\n  · cases i\n    · exact b0_%s\n    · exact b1_%s\n' % (nm, nm, nm, nm))
        else: L.append('theorem c_%s : chartsOK rz_%s %d %d %d %d %d %d %d cv_%s = true := by\n  decide +kernel\n'
                 % (nm, nm, N, Bb, W1, W2, H1, H2, E, nm))
        if ROOTB:
            L.append(head +
                 '  obtain ⟨hE, hR⟩ := %s %s z_%s e_%s\n'
                 '  have H := Charts.pairBound_of_charts _ _ _ hR (pairCharts_of hE _ hR c_%s)\n'
                 '  exact H.mono (by rw [hh]; exact ubar_le ubar_%d) (by rw [hh]; exact ubar_le ubar_%d)\n'
                 % (facts, pr, nm, nm, nm, r, s))
        else: L.append(head +
                 '  obtain ⟨-, hR⟩ := tab.rowFacts S ubar hh hn keys %s z_%s e_%s\n'
                 '  exact Charts.pairBound_of_charts _ _ _ hR\n'
                 '    (tab.pairCharts S ubar hh hn keys %s z_%s (e_%s ▸ c_%s) ubar_%d ubar_%d)\n'
                 % (pr, nm, nm, pr, nm, nm, nm, r, s))
    else:
        ks = []
        for key, (Q, tmpl) in covs.items():
            if PIECES: pieces_thm(key, sub(tmpl), cd[key])
            else: L.append('-- A large dyadic cover: its kernel check outlasts the default heartbeat budget.\nset_option maxHeartbeats 0 in\ntheorem %s_%s : coverChk (chartQ rz_%s %s)\n    %s = true := by\n  decide +kernel\n'
                     % (key, nm, nm, sub(tmpl), cdl(cd[key])))
            ks.append('(%s := %s_%s)' % (key, key, nm))
        lem = 'pairBound_flatZ' if regime == 'flat' else 'pairBound_cutZ'
        named = '(Bb := %d) (W1 := %d) (W2 := %d) (E := %d) (H1 := %d)' % (Bb, W1, W2, E, H1)
        if regime == 'cut': named += ' (H2 := %d)' % H2
        nn_ = 'c00 c10' if regime == 'flat' else 'c00 c10 c01 cA cB'
        pos = ' '.join('(%s := by norm_num)' % c for c in nn_.split())
        hyp = '(hE := by norm_num) (p1 := by norm_num) (q1 := by norm_num)'
        if regime == 'cut': hyp += ' (p2 := by norm_num) (q2 := by norm_num) (q := by norm_num)'
        m2 = ('(by rw [hh]; simpa using ubar_le ubar_%d)' % s) if regime == 'flat' else \
             ('(by rw [hh]; exact ubar_le ubar_%d)' % s)
        L.append(head +
                 '  obtain ⟨hE, hR⟩ := %s %s z_%s e_%s\n'
                 '  have H := %s hE _ hR %s\n    %s\n    %s\n    %s\n'
                 '  exact H.mono (by rw [hh]; exact ubar_le ubar_%d) %s\n'
                 % (facts, pr, nm, nm, lem, named, hyp, pos, ' '.join(ks), r, m2))
L.append('end %s\n' % NS)
txt = '\n'.join(L)
outl = []
for line in txt.split('\n'):
    while len(line) > 100:
        cut = line.rfind(', ', 0, 99)
        if cut <= 6: cut = line.rfind(' ', 0, 99)
        assert cut > 6, line[:80]
        outl.append(line[:cut + 1].rstrip()); line = '      ' + line[cut + 1:].lstrip()
    outl.append(line)
open(out, 'w').write('\n'.join(outl))
for sm in summary: print('pair %s %s N %d q bits %d pieces %d' % sm)
