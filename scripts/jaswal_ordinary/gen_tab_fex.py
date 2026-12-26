"""FastTab module (as PR 902's Triples/F27_25/Tab.lean) for one FileTab data module, by a Lean dump.
usage: gen_tab_fex.py ATLAS FILE.json DATA_IMPORT DATA_NS OUT.lean OUT_NS SYS_IMPORT SYS_NAME HN_PROOF
  SYS_NAME   the System (e.g. D4Packing.CasePairs.T2b.Certs.sys_F27_24A_1) with S.h r = ubar r by `hh_sys`
             proof `SYS_HH` (env, default: fun r => rfl) and ncl lemma proof HN_PROOF (Lean term text)
Every table is read from Lean (#eval of blockMats / edge / flowOf / marg), so `fastTab_matches` holds
by construction; the kernel re-checks it (`decide +kernel`)."""
import sys, os, re, subprocess, json, hashlib, ast
from fractions import Fraction
from math import lcm
atlas, path, dimp, dns, out, ons, simp_, sysn, hnp = sys.argv[1:10]
hhp = os.environ.get('SYS_HH', 'rfl')
raw = json.load(open(path)); c = len(raw['h'])
sha = hashlib.sha256(open(path, 'rb').read()).hexdigest(); rel = path.split('certificates/')[-1]
probe = os.path.join(atlas, '_probe_tab_%s.lean' % ons.replace('.', '_'))
open(probe, 'w').write('''import %s
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a.FExBridge %s
def qs (l : List ℚ) : String := toString (l.map fun q => (q.num, q.den))
#eval do
  let c := %d
  let fins := List.finRange c
  IO.println s!"n {tab.n}"
  IO.println s!"ts {tab.ts.map fun (t : Fin %d × Fin %d × Fin %d) => ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ))}"
  IO.println s!"upT {upT}"
  for a in List.finRange 2 do for r in fins do for s in fins do for t in fins do
    IO.println s!"blk {(a : ℕ)} {(r : ℕ)} {(s : ℕ)} {(t : ℕ)} {blockMats tab a r s t}"
  for i in fins do for j in fins do
    IO.println s!"edge {(i : ℕ)} {(j : ℕ)} {qs ((tab.edge.lookup (i, j)).getD [])}"
  for t in tab.ts do
    for p in FileTab.sidesL t do
      let f := tab.flowOf t p
      IO.println s!"flow {(t.1 : ℕ)} {(t.2.1 : ℕ)} {(t.2.2 : ℕ)} {(p.1 : ℕ)} {(p.2 : ℕ)} {qs f.1} {qs f.2.1} {qs f.2.2}"
    for r in fins do
      let m := (tab.marg.lookup (t, r)).getD 0
      IO.println s!"marg {(t.1 : ℕ)} {(t.2.1 : ℕ)} {(t.2.2 : ℕ)} {(r : ℕ)} {m.num} {m.den}"
''' % (dimp, dns, c, c, c, c))
r = subprocess.run(['lake', 'env', 'lean', probe], cwd=atlas, capture_output=True, text=True, timeout=3000)
os.remove(probe)
assert r.returncode == 0, r.stdout[-3000:] + r.stderr[-3000:]
open("/home/user/work/probe/last_tab.txt", "w").write(r.stdout)
blk, edge, flow, marg = {}, {}, {}, {}
for line in r.stdout.splitlines():
    w = line.split(' ', 1)
    if w[0] == 'n': n = ast.literal_eval(w[1])
    elif w[0] == 'ts': ts = ast.literal_eval(w[1].replace('(', '[').replace(')', ']'))
    elif w[0] == 'upT': upT = ast.literal_eval(w[1])
    elif w[0] == 'blk':
        a, r_, s, t, rest = w[1].split(' ', 4); blk[int(a), int(r_), int(s), int(t)] = ast.literal_eval(rest)
    elif w[0] == 'edge':
        i, j, rest = w[1].split(' ', 2); edge[int(i), int(j)] = ast.literal_eval(rest.replace('(', '[').replace(')', ']'))
    elif w[0] == 'flow':
        x = w[1].split(' ', 5); rest = x[5]
        # three lists separated by '] ['
        parts = ast.literal_eval('[' + rest.replace('(', '[').replace(')', ']').replace('] [', '], [') + ']')
        flow[tuple(int(v) for v in x[:3]), (int(x[3]), int(x[4]))] = parts
    elif w[0] == 'marg':
        x = w[1].split(' '); marg[tuple(int(v) for v in x[:3]), int(x[3])] = Fraction(int(x[4]), int(x[5]))
def flat(x): return [y for z in x for y in (flat(z) if isinstance(z, list) else [z])]
ts = [tuple(flat(t)) for t in ts]

def qint(l):
    """(den, ints) with ints/den == l exactly (qpolyEq)"""
    d = 1
    for nu, de in l: d = lcm(d, de)
    return d, [nu * (d // de) for nu, de in l]
dens = set()
for (i, j), l in edge.items(): dens.add(qint(l)[0])
for k, parts in flow.items():
    for l in parts: dens.add(qint(l)[0])
for k, v in marg.items(): dens.add(v.denominator)
E = 10 ** 6
for r_ in range(c):
    dens.add(Fraction(raw['h'][r_], E).denominator)
    for s in range(c):
        dens.add(Fraction(raw['b'][r_][s], E).denominator); dens.add(Fraction(raw['w'][r_][s], E).denominator)
def primes(m):
    import flint
    return set(int(q) for q, _ in flint.fmpz(m).factor())
PR = set([2, 3, 5])
# ordinary files: ubar is the statement's exact cap, not h/10^6 -> add its denominators (read from the Data module)
_dpath = os.path.join(atlas, dimp.replace('.', '/') + '.lean')
_dt = open(_dpath).read()
_ub = _dt[_dt.index('def ubar'):]
_ub = _ub[:_ub.index('.getD')]
for _nu, _de in re.findall(r'\(\(?(-?\d+)\)? : ℤ\) /\s*\((\d+) : ℤ\)', _ub):
    PR |= primes(int(_de))
for dd in dens: PR |= primes(dd)
P = sorted(PR)
assert P[0] == 2

def zl(z): return '(%d)' % z if z < 0 else '%d' % z
def ql(q):
    q = Fraction(q)
    return '((%d : ℤ) / (%d : ℤ) : ℚ)' % (q.numerator, q.denominator) if q.denominator != 1 else '(%s : ℚ)' % zl(q.numerator)
def em(obj, ind):
    if not isinstance(obj, list): return zl(obj)
    flat = '[' + ', '.join(em(o, ind) for o in obj) + ']'
    if len(flat) + ind <= 96: return flat
    pad = ' ' * (ind + 2)
    return '[\n' + ',\n'.join(pad + em(o, ind + 2) for o in obj) + ']'
def fn(v): return '(%d : Fin %d)' % (v, c)
L = []
L.append('''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge
public import %s
public import %s

/-!
# Pre-extracted `FastTab` and triple metadata of `%s`

Generated by `gen_tab_fex.py` (tables read from Lean by `#eval`).

sha256 of deposit file: `%s`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace %s

open D4Packing.CasePairs.Ordinary D4Packing.MarkedBridge
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FExBridge
open %s

/-- Smooth denominator basis used by all `FastFEx` evaluations. -/
def P : List ℕ := %s

theorem hP : ∀ p ∈ P, 0 < p := by decide
''' % (dimp, simp_, rel, sha, ons, dns, P))
for nm, key in (('bQ', 'b'), ('wQ', 'w')):
    L.append('/-- Rational `%s` of the file. -/\ndef %s (i j : Fin %d) : ℚ :=\n  match i, j with' % (key, nm, c))
    for i in range(c):
        for j in range(c):
            L.append('  | %d, %d => %s' % (i, j, ql(Fraction(raw[key][i][j], E))))
    L.append('')
    cast = os.environ.get('CAST_' + key.upper())
    if cast:
        L.append('theorem %s_cast (i j : Fin %d) : (%s i j : ℝ) = %s i j := by\n'
                 '  fin_cases i <;> fin_cases j <;> norm_num [%s, %s]\n' % (nm, c, nm, cast, nm, cast))
for (a, r_, s, t), M in sorted(blk.items()):
    L.append('def blk_%d_%d_%d_%d : List (List (List ℤ)) :=\n  %s\n' % (a, r_, s, t, em(M, 2)))
L.append('def fastTab : FastTab %d where' % c)
L.append('  n := %s' % n)
L.append('  ubar := ubar')
L.append('  bQ := bQ\n  wQ := wQ')
L.append('  blocks := fun α r s t =>\n    match α, r, s, t with')
for (a, r_, s, t) in sorted(blk):
    L.append('    | %d, %d, %d, %d => blk_%d_%d_%d_%d' % (a, r_, s, t, a, r_, s, t))
L.append('  edgeInt := fun p =>\n    match p with')
for (i, j), l in sorted(edge.items()):
    d, ints = qint(l)
    L.append('    | (%d, %d) =>\n      (%d,\n        %s)' % (i, j, d, em(ints, 8)))
L.append('    | _ => (1, [])')
L.append('  flowInt := fun t p =>\n    match t, p with')
for (t, p), parts in sorted(flow.items()):
    q3 = [qint(l) for l in parts]
    L.append('    | (%d, %d, %d), (%d, %d) =>\n      (%s)' % (t + p + (',\n       '.join('(%d,\n        %s)' % (d, em(ints, 8)) for d, ints in q3),)))
L.append('    | _, _ => ((1, []), (1, []), (1, []))')
L.append('  margQ := fun t r =>\n    match (t, r) with')
for (t, r_), v in sorted(marg.items()):
    if v: L.append('    | ((%d, %d, %d), %d) =>\n      %s' % (t + (r_, ql(v))))
L.append('    | _ => 0\n')
L.append('theorem fastTab_matches :\n    fastTab.matches tab ubar bQ wQ = true := by\n  decide +kernel\n')
L.append('theorem hh_sys (r : Fin %d) : %s.h r = (ubar r : ℝ) :=\n  %s\n' % (c, sysn, hhp))
L.append('theorem hn_sys (r : Fin %d) :\n    ncl %s.cls r = (tab.n.getD r 0 : ℝ) :=\n  %s\n' % (c, sysn, hnp))
tn = {}
for t in ts:
    nm = 't%d%d%d' % t; tn[t] = nm
    L.append('def %s : Fin %d × Fin %d × Fin %d := (%d, %d, %d)' % ((nm, c, c, c) + t))
L.append('')
for t in ts:
    L.append('theorem %s_mem : %s ∈ tab.ts := by decide' % (tn[t], tn[t]))
L.append('')
for k_, t in enumerate(ts):
    nm = 'L%d%d%d' % t
    L.append('def %s_int : ℤ := %s\ndef %s : ℚ := (%s_int : ℚ)' % (nm, zl(upT[k_]), nm, nm))
L.append('')
for t in ts:
    nm = 'L%d%d%d' % t
    L.append('''theorem %s_eq : FileTab.boundOf tab.ts upT %s =
    (%s : ℝ) := by
  have h : ((tab.ts.zip upT).lookup %s).getD 0 = %s_int := by
    decide +kernel
  simp only [FileTab.boundOf, h, %s, Rat.cast_intCast]''' % (nm, tn[t], nm, tn[t], nm, nm))
L.append('')
# flow symmetry lemmas used by rowT_swap01 / rowT_swap12
for t in ts:
    if t[0] == t[1]:
        L.append('theorem flow_sym_%d%d%d_01 :\n    (tab.flowOf %s (%d, %d)).2.1 =\n      (tab.flowOf %s (%d, %d)).2.2 := by decide +kernel'
                 % (t + (tn[t], t[0], t[1], tn[t], t[0], t[1])))
    if t[1] == t[2]:
        L.append('theorem flow_sym_%d%d%d_12 :\n    (tab.flowOf %s (%d, %d)).2.1 =\n      (tab.flowOf %s (%d, %d)).2.2 := by decide +kernel'
                 % (t + (tn[t], t[1], t[2], tn[t], t[1], t[2])))
L.append('')
L.append('theorem t_mem {t : Fin %d × Fin %d × Fin %d} (ht : t ∈ tab.md.ts) :\n    t ∈ [%s] := by\n  change t ∈ [%s] at ht\n  simpa [%s] using ht\n'
         % (c, c, c, ', '.join(tn[t] for t in ts), ', '.join('(%d, %d, %d)' % t for t in ts), ', '.join(tn[t] for t in ts)))
L.append('end %s\n' % ons)
txt = '\n'.join(L)
open(out, 'w').write(txt)
json.dump(dict(P=P, ts=ts, n=n), open(out + '.json', 'w'))
print('wrote', out, len(txt), 'P', P, 'ts', ts, 'long lines', sum(len(l) > 100 for l in txt.split('\n')))
