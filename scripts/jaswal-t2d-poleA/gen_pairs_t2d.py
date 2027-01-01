"""[T2d variant of BB7-T2e/tools/gen_pairs.py: data module under Cases/Pairs/T2d/Data, file h/b/w read
from the module (hF, bF, wF, 10^-6 units) instead of the deposit JSON.]
Pair-row chart module for one file (needs its data module from gen_data.py, built).
usage: gen_pairs_t2d.py ATLAS MODDATA MODNAME OUT.lean [PLANT]
1. #eval in Lean: for each pair type p of `tab`, q = lcm of the denominators of rowA/B1/B2 and the
   integer lists rowZ (so the planner works on Lean's own lists);
2. Lz = q * upP[p]; the eight charts of `chartsOK` with the file's integer h', b, w (E = 10^6);
   dyadic covers with exact Bernstein pre-checks;
3. emits per pair: rowZOK, chartsOK, the ubar bounds (all `decide +kernel`), and
   `pair_r_s : Charts.PairCharts (S.h r) (S.h s) ... (rowP S tab.fd tab.md (r, s))`.
PLANT=k: Lz of pair k below -sum|coefficients| (so R > L everywhere on |y|, a, b <= 1): the
kernel must reject that pair's chartsOK."""
import sys, json, os, subprocess, ast, re
from fractions import Fraction
from math import comb
atlas, moddata, modname, out = sys.argv[1:5]
plant = int(sys.argv[5]) if len(sys.argv) > 5 else None
E = 10 ** 6; d = E * E
probe = os.path.join(os.path.dirname(out) or '.', '_probe_%s.lean' % modname)
open(probe, 'w').write('''import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Data.%s
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.%s
open PackedBernstein D4Packing.MarkedBridge D4Packing.Marked
-- pA: linear-time copies of zq/zsum/g2*/row* for the probe only (Ulist is a doubly recursive
-- Chebyshev recursion: exponential in the interpreter, ~47x slower at K = 36 than at K = 28).
-- The module's rowZOK is still checked by the kernel against the real `rowA`, `rowB1`, `rowB2`.
def UlistP : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0, 2])
  | n + 1 => let ab := UlistP n; (ab.2, IPoly.add (IPoly.mul [0, 2] ab.2) (IPoly.smul (-1) ab.1))
def zqP (k : ℕ) : List ℚ := QPoly.smul (1 / ((k : ℚ) + 1)) (QPoly.ofZ (UlistP k).1)
def zsumP (K : ℕ) (c : ℕ → ℤ) : List ℚ := QPoly.sumR (fun k => QPoly.smul (c k) (zqP (k + 1))) K
def g2AP {C : Type} [DecidableEq C] (fd : FormData C) (r s : C) : List ℚ :=
  QPoly.add (zsumP fd.K fun k => fd.Q (k + 1) (r, false) (s, false)) (fsum fd 0 r s)
def g2BaP {C : Type} [DecidableEq C] (fd : FormData C) (hinv : ℚ) (r s : C) : List ℚ :=
  QPoly.add (zsumP fd.K fun k => fd.Q (k + 1) (r, true) (s, false) - fd.Q (k + 1) (r, false) (s, false))
    (QPoly.add (QPoly.smul (-hinv) (fsum fd 0 r s)) (fsum fd 1 r s))
def g2BbP {C : Type} [DecidableEq C] (fd : FormData C) (r s : C) : List ℚ :=
  zsumP fd.K fun k => fd.Q (k + 1) (r, false) (s, true) - fd.Q (k + 1) (r, false) (s, false)
def rowAP {C : Type} [DecidableEq C] (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2AP fd r s) (g2AP fd s r))) (QPoly.add D.E D.Φ0)
def rowB1P {C : Type} [DecidableEq C] (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2BaP fd D.h1 r s) (g2BbP fd s r)))
    (QPoly.add [D.σ1] (QPoly.add (QPoly.smul (-1) D.E) D.Φ1))
def rowB2P {C : Type} [DecidableEq C] (fd : FormData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (QPoly.smul D.c (QPoly.add (g2BbP fd r s) (g2BaP fd D.h2 s r)))
    (QPoly.add [D.σ2] (QPoly.add (QPoly.smul (-1) D.E) D.Φ2))
#eval (tab.ps.map fun p =>
  let D := tab.rowData ubar p
  let l := rowAP tab.fd D p.1 p.2 ++ rowB1P tab.fd D p.1 p.2 ++ rowB2P tab.fd D p.1 p.2
  let q := l.foldl (fun a x => Nat.lcm a x.den) 1
  ((p.1 : ℕ), (p.2 : ℕ), q, QPoly.toZ (rowAP tab.fd D p.1 p.2) q, QPoly.toZ (rowB1P tab.fd D p.1 p.2) q,
    QPoly.toZ (rowB2P tab.fd D p.1 p.2) q, upP))
#eval IO.println "SPLIT_MARK"
#eval (hF, bF, wF)
''' % (moddata, moddata))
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
L.append('/-\nCopyright (c) Meta Platforms, Inc. and affiliates.\nAll rights reserved.\n\n'
         'This source code is licensed under the license found in the\n'
         'LICENSE file in the root directory of this source tree.\n-/\n')
L.append('module\n')
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Data.%s\n' % moddata)
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut\n')
L.append('/-!\n# The pair rows of `%s` (generated by `gen_pairs_t2d.py`)\n\n'
         'For each pair type: the integer encoding (`rowZOK`), the eight charts (`chartsOK`, file box\n'
         '`[0, h\']`, caps `b + w a + w\' b\'` of the file) and `ū ≤ h\'`, all checked by the kernel, give\n'
         'the chart conditions of the bridge\'s pair row on the statement\'s box.\n-/\n' % moddata)
L.append('@[expose] public section\n\nset_option autoImplicit false\n')
L.append('namespace D4Packing.CasePairs.Ordinary.%s\n' % modname)
L.append('open D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary.%s\n' % moddata)
L.append('theorem keys : tab.flowKeysOK = true := by\n  decide +kernel\n')
for r_ in range(len(raw['h'])):
    L.append('theorem ubar_%d : 0 ≤ ubar %d ∧ ubar %d ≤ (%d : ℤ) / (%d : ℤ) := by\n  decide +kernel\n'
             % (r_, r_, r_, raw['h'][r_], E))
# Counts (Lemma C.4 (b), slice files): parsed from the data module's `counts`; the pair row (0, 1) gets two
# chart sets, `_q` (cap q, slopes 0, bound L: where the count is 0) and `_k` (file cap, bound L + k,
# k = N c, N = n_0 n_1 ordered pairs), for MarkedBridge.rowsBounded_count.
mtxt = open(os.path.join(atlas, 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Data/%s.lean' % moddata)).read()
mc_ = re.search(r'def counts : List \(ℕ × ℚ × ℚ × ℤ\) :=(.*?)\n\n', mtxt, re.S)
mc = mc_.group(1) if mc_ else '[]'
cl = re.findall(r'\((\d+), \(\((\d+) : ℤ\) / \((\d+) : ℤ\) : ℚ\), \(0 : ℚ\),\s*(-?\d+)\)', mc)
nall = len(re.findall(r'\(\d+, \(\(', mc))
COUNTSMODE = nall > 1 or nall != len(cl)
assert (mc.strip() == '[]') == (nall == 0), mc
KCOUNT = QE_ = None
if COUNTSMODE:
    print('counts mode:', nall, 'counts; pair (0, 1) gets only its integer row (cells: gen_counts_t2d.py)')
elif cl:
    m_, qn, qd, c_ = int(cl[0][0]), int(cl[0][1]), int(cl[0][2]), int(cl[0][3])
    assert (qn * E) % qd == 0 and c_ >= 0
    QE_ = qn * E // qd
    lam_ = int(re.search(r'def lamS : ℕ :=\s*(\d+)\n', mtxt).group(1))
    nn = re.search(r'n := \[(\d+), (\d+)\]', mtxt)
    KCOUNT = int(nn.group(1)) * int(nn.group(2)) * c_ * 1   # rows already carry lamS; c_ is the file's c
    assert lam_ == 1, 'lamS != 1: scale the count'
    print('count: m', m_, 'q', QE_, '/E, k =', KCOUNT)
def variants(r, s):
    if COUNTSMODE and (r, s) == (0, 1):
        return [('', 'cnt')]
    if KCOUNT is not None and (r, s) == (0, 1):
        return [('_q', 'q'), ('_k', 'k')]
    return [('', None)]
summary = []
for k, (r, s, q, A, B1, B2, upP) in enumerate(data):
    for suf, cnt in variants(r, s):
        N = max(len(A), len(B1), len(B2)) - 1
        Lz = q * upP[k]
        if cnt == 'cnt':
            nm = '%d_%d' % (r, s)
            pr = '((%d : Fin %d), (%d : Fin %d))' % (r, len(raw['h']), s, len(raw['h']))
            L.append('theorem z_%s : rowZOK tab.fd (tab.rowData ubar %s) %s.1 %s.2 %d %d := by\n  decide +kernel\n'
                     % (nm, pr, pr, pr, q, N))
            L.append('/-- The bound of the pair row `(%d, %d)` times `q`. -/\ndef lz_%s : ℤ :=\n  %s\n' % (r, s, nm, zlit(Lz)))
            def lst0(l): return '[\n    ' + ',\n    '.join(zlit(x) if abs(x) >= 10 ** 60 else str(x) for x in l) + ']'
            L.append('/-- The pair row `(%d, %d)` in integers (literal). -/\ndef rz_%s : PairRowZ :=\n  ⟨%s,\n  %s,\n  %s,\n  %d, lz_%s⟩\n'
                     % (r, s, nm, lst0(A), lst0(B1), lst0(B2), q, nm))
            L.append('theorem e_%s : rowZ tab.fd (tab.rowData ubar %s) %s.1 %s.2 %d lz_%s = rz_%s := by\n  decide +kernel\n'
                     % (nm, pr, pr, pr, q, nm, nm))
            json.dump({'A': A, 'B1': B1, 'B2': B2, 'q': q, 'Lz': Lz, 'N': N, 'h': raw['h'], 'b': raw['b'],
                       'w': raw['w'], 'E': E}, open(out + '.row01.json', 'w'))
            summary.append(((r, s), 'counts', N, q.bit_length(), 0))
            continue
        if cnt == 'k': Lz += q * KCOUNT
        if plant == k: Lz = -(sum(map(abs, A)) + sum(map(abs, B1)) + sum(map(abs, B2))) - 1
        H1, H2 = raw['h'][r], raw['h'][s]
        Bb, W1, W2 = raw['b'][r][s], raw['w'][r][s], raw['w'][s][r]
        if cnt == 'q': Bb, W1, W2 = QE_, 0, 0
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
        nm = '%d_%d%s' % (r, s, suf)
        pr = '((%d : Fin %d), (%d : Fin %d))' % (r, len(raw['h']), s, len(raw['h']))
        L.append('theorem z_%s : rowZOK tab.fd (tab.rowData ubar %s) %s.1 %s.2 %d %d := by\n  decide +kernel\n'
                 % (nm, pr, pr, pr, q, N))
        L.append('/-- The bound of the pair row `(%d, %d)` times `q`. -/\ndef lz_%s : ℤ :=\n  %s\n' % (r, s, nm, zlit(Lz)))
        def lst(l): return '[\n    ' + ',\n    '.join(zlit(x) if abs(x) >= 10 ** 60 else str(x) for x in l) + ']'
        L.append('/-- The pair row `(%d, %d)` in integers (literal). -/\ndef rz_%s : PairRowZ :=\n  ⟨%s,\n  %s,\n  %s,\n  %d, lz_%s⟩\n'
                 % (r, s, nm, lst(A), lst(B1), lst(B2), q, nm))
        L.append('theorem e_%s : rowZ tab.fd (tab.rowData ubar %s) %s.1 %s.2 %d lz_%s = rz_%s := by\n  decide +kernel\n'
                 % (nm, pr, pr, pr, q, nm, nm))
        head = ('/-- **The bound of the pair row `(%d, %d)`** on its domain (%s charts). -/\n'
                'theorem pair_%s {ι : Type} [Fintype ι] (S : System (Fin %d) ι) (hh : ∀ r, S.h r = ubar r)\n'
                '    (hn : ∀ r, ncl S.cls r = tab.n.getD r 0) :\n'
                '    Charts.PairBound (S.h %d) (S.h %d)\n'
                '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
                '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
                '      (((%d : ℤ) : ℝ) / ((%d : ℤ) : ℝ))\n'
                '      ((lz_%s : ℝ) / (%d : ℕ)) (rowP S tab.fd tab.md %s) := by\n'
                % (r, s, regime, nm, len(raw['h']), r, s, Bb, E, W1, E, W2, E, nm, q, pr))
        if regime == 'box':
            L.append('/-- The covers of the charts of the pair row `(%d, %d)`. -/\ndef cv_%s : ChartCovers where' % (r, s, nm))
            L.append('  v i j := if i then (if j then %s else %s) else (if j then %s else %s)'
                     % (cdl(cd['v', 1, 1]), cdl(cd['v', 1, 0]), cdl(cd['v', 0, 1]), cdl(cd['v', 0, 0])))
            L.append('  ea j := if j then %s else %s' % (cdl(cd['a', 1]), cdl(cd['a', 0])))
            L.append('  eb i := if i then %s else %s\n' % (cdl(cd['b', 1]), cdl(cd['b', 0])))
            L.append('theorem c_%s : chartsOK rz_%s %d %d %d %d %d %d %d cv_%s = true := by\n  decide +kernel\n'
                     % (nm, nm, N, Bb, W1, W2, H1, H2, E, nm))
            L.append(head +
                     '  obtain ⟨-, hR⟩ := tab.rowFacts S ubar hh hn keys %s z_%s e_%s\n'
                     '  exact Charts.pairBound_of_charts _ _ _ hR\n'
                     '    (tab.pairCharts S ubar hh hn keys %s z_%s (e_%s ▸ c_%s) ubar_%d ubar_%d)\n'
                     % (pr, nm, nm, pr, nm, nm, nm, r, s))
        else:
            ks = []
            for key, (Q, tmpl) in covs.items():
                L.append('-- A large dyadic cover: its kernel check outlasts the default heartbeat budget.\nset_option maxHeartbeats 0 in\ntheorem %s_%s : coverChk (chartQ rz_%s %s)\n    %s = true := by\n  decide +kernel\n'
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
                     '  obtain ⟨hE, hR⟩ := tab.rowFacts S ubar hh hn keys %s z_%s e_%s\n'
                     '  have H := %s hE _ hR %s\n    %s\n    %s\n    %s\n'
                     '  exact H.mono (by rw [hh]; exact ubar_le ubar_%d) %s\n'
                     % (pr, nm, nm, lem, named, hyp, pos, ' '.join(ks), r, m2))
L.append('end D4Packing.CasePairs.Ordinary.%s\n' % modname)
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
