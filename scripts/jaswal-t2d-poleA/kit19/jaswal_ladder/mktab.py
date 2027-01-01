"""mktab.py DUMP.txt DATA.lean NAME OUT.lean [Data|DataM] [DEPOSIT.json]: FastTab module (pre-extracted literals) for a ladder file."""
import sys, re, ast, json, hashlib
dump, data, name, out = sys.argv[1:5]
datadir = sys.argv[5] if len(sys.argv) > 5 else 'Data'
src = open(data).read()
raw = open(sys.argv[6], 'rb').read() if len(sys.argv) > 6 else b'{}'      # for the cosine ceilings upper_cos
kap = json.loads(raw).get('upper_cos')
def lst(nm):
    m = re.search(r'def %s : [^\n]*:=\s*(\[.*?\])\n\n' % nm, src, re.S)
    return ast.literal_eval(m.group(1).replace('(', '').replace(')', ''))
bF, wF, upT = lst('bF'), lst('wF'), lst('upT')
sha = re.search(r'sha256 of the file: `([0-9a-f]+)`', src).group(1)
assert len(sys.argv) < 7 or hashlib.sha256(raw).hexdigest() == sha, 'deposit file is not the one of the data module'
D = {'BLK': {}, 'EDGE': {}, 'FLOW': {}, 'MARG': {}}
for l in open(dump):
    t = l.split(' ', 1)
    if t[0] == 'TS': ts = ast.literal_eval(t[1])
    elif t[0] == 'N': n = ast.literal_eval(t[1])
    elif t[0] == 'BLK':
        a = t[1].split(' ', 4); D['BLK'][tuple(map(int, a[:4]))] = a[4].strip()
    elif t[0] == 'EDGE':
        a = t[1].split(' ', 2); D['EDGE'][(int(a[0]), int(a[1]))] = a[2].strip()
    elif t[0] == 'FLOW':
        a = t[1].split(' ', 5); rest = a[5].strip()
        D['FLOW'][tuple(map(int, a[:5]))] = rest
    elif t[0] == 'MARG':
        a = t[1].split(); D['MARG'][tuple(map(int, a[:4]))] = (int(a[4]), int(a[5]))
def q(v): return '((%d : ℤ) / (%d : ℤ) : ℚ)' % (v, 10 ** 6)
def neg(s): return re.sub(r'(?<=[\[, ])(-\d+)', r'(\1)', s)
L = ['''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0). Generator: mktab.py (ladder thread).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.%(dd)s.%(nm)s
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FExBridge
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

/-!
# Pre-extracted `FastTab` for `%(nm)s` (sha256 `%(sha)s`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.Ladder.%(nm)s.Tab

open D4Packing.CasePairs.Ordinary D4Packing.MarkedBridge
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.W19.FExBridge

def P : List ℕ := [2, 3, 5, 7, 11, 13]

theorem hP : ∀ p ∈ P, 0 < p := by decide
''' % dict(nm=name, sha=sha, dd=datadir)]
for nmq, M in (('bQ', bF), ('wQ', wF)) + ((('kapQ', kap),) if kap else ()):
    if nmq == 'kapQ': L.append('/-- The cosine ceilings `upper_cos` of the deposit file. -/')
    L.append('def %s (i j : Fin 2) : ℚ :=\n  match i, j with\n' % nmq + '\n'.join(
        '  | %d, %d => %s' % (i, j, q(M[i][j])) for i in range(2) for j in range(2)) + '\n')
for k, v in sorted(D['BLK'].items()):
    L.append('def blk_%d_%d_%d_%d : List (List (List ℤ)) :=\n  %s\n' % (*k, neg(v)))
L.append('def fastTab : FastTab 2 where\n  n := %s\n  ubar := %s.ubar\n  bQ := bQ\n  wQ := wQ' % (n, name))
L.append('  blocks := fun α r s t =>\n    match α, r, s, t with\n' + '\n'.join(
    '    | %d, %d, %d, %d => blk_%d_%d_%d_%d' % (k + k) for k in sorted(D['BLK'])))
L.append('  edgeInt := fun p =>\n    match p with\n' + '\n'.join(
    '    | (%d, %d) => %s' % (k[0], k[1], neg(v)) for k, v in sorted(D['EDGE'].items())) + '\n    | _ => (1, [])')
L.append('  flowInt := fun t p =>\n    match (t, p) with\n' + '\n'.join(
    '    | ((%d, %d, %d), (%d, %d)) =>\n      (%s)' % (*k, neg(v).replace(') (', '), (')) for k, v in sorted(D['FLOW'].items()))
    + '\n    | _ => ((1, []), (1, []), (1, []))')
L.append('  margQ := fun t r =>\n    match (t, r) with\n' + '\n'.join(
    '    | ((%d, %d, %d), %d) => ((%d : ℤ) / (%d : ℤ) : ℚ)' % (*k, *v) for k, v in sorted(D['MARG'].items()))
    + '\n    | _ => 0\n')
L.append('theorem fastTab_matches :\n    fastTab.matches %s.tab %s.ubar bQ wQ = true := by\n  decide +kernel\n' % (name, name))
for i, t in enumerate(ts):
    tn = 't%d%d%d' % t
    L.append('def %s : Fin 2 × Fin 2 × Fin 2 := (%d, %d, %d)' % ((tn,) + t))
    L.append('theorem %s_mem : %s ∈ %s.tab.ts := by decide' % (tn, tn, name))
    L.append('def L%s : ℚ := ((%d : ℤ) : ℚ)\n' % (tn[1:], upT[i]))
    # for the file's dispatch: the bound as the file's own, and the flow symmetry of each equal class pair
    L.append('theorem L%s_eq : FileTab.boundOf %s.tab.ts %s.upT %s = (L%s : ℝ) := by\n'
             '  have h : ((%s.tab.ts.zip %s.upT).lookup %s).getD 0 = %d := by decide +kernel\n'
             '  simp only [FileTab.boundOf, h, L%s, Rat.cast_intCast]\n' % (tn[1:], name, name, tn, tn[1:], name, name, tn, upT[i], tn[1:]))
    for sw, same, c in (('01', t[0] == t[1], t[0]), ('12', t[1] == t[2], t[1])):
        if same:
            L.append('theorem flow_sym_%s_%s :\n    (%s.tab.flowOf %s (%d, %d)).2.1 = (%s.tab.flowOf %s (%d, %d)).2.2 := by decide +kernel\n'
                     % (tn[1:], sw, name, tn, c, c, name, tn, c, c))
L.append('end D4Packing.CasePairs.Ladder.%s.Tab\n' % name)
open(out, 'w').write('\n'.join(L))
print('wrote', out, 'types', ts)
