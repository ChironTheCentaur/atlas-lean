#!/usr/bin/env python3
"""Check that `Open` of Slices/<S>/Assembly.lean is what the cell sweep proves.

  check_dep.py SLICE GEN_PIECE.py CELLTAB.lean OUT.lean [--plant drop-piece|wrong-branch] [--join]
  (with --join, CELLTAB.lean is not read: pass -)

Writes a Lean file that takes, for every type, floor branch and choice of cap parts, the statement of the sweep's
theorem `dep` as a hypothesis and proves `Open`, then `cert`. The statements (and the cap parts P01, P02, P12) are cut
from the sweep's own generator gen_piece.py and the bound `L` from one of its cell tables, so a change of the sweep's
form shows here as an error. Nothing is assumed beyond the listed hypotheses. Plants: one piece missing (no other hypothesis
may stand in for it), one piece stated for the other branch; both must fail.

--join: write the slice's join module instead (Slices/<S>/Join.lean). It imports the sweep's piece modules
Slices/<S>/Pieces/T<rst>_b<i>_k<jkm>, proves each hypothesis above (same statement, cut the same way) by that
piece's `dep`, then `Open` by the same proof, and `row`, the statement of `Assembly.cert`, from it. `CellTab.L` is then
the slice's own cell table (no local copy). The plants apply here too and must fail."""
import sys, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_assembly as A
a = [x for x in sys.argv[1:] if x != '--join']; JOIN = '--join' in sys.argv; plant = a[a.index('--plant') + 1] if '--plant' in a else ''
sl, gp, ct, out = a[:4]
g = open(gp).read(); tm = g[g.index("TMPL = r'''"):]
pdef = {k: re.search(r'noncomputable def %s : .*? := (.*)' % k, tm).group(1) for k in ('P01', 'P02', 'P12')}
dep = re.search(r'theorem dep : (.*?) := by', tm, re.S).group(1)
Ldef = None if JOIN else re.search(r'\ndef L (\(t : .*?\) : ℚ := .*)\n', open(ct).read()).group(1)  # unused by --join (pass -)
data = open(os.path.join(A.PAIRS, 'T2f', 'Slices', sl, 'Data.lean')).read()
flat = bool(re.search(r'abbrev G : .*:= !\[!\[\(0 : ℝ\), \(0 : ℝ\)\], !\[\(0 : ℝ\), \(0 : ℝ\)\]\]', data))
TY = [('t000', '000', 1), ('t001', '001', 2), ('t011', '011', 2)]
nc = 1 if flat else 2
def stmt(t, br, c):
    R, S, T = t[1]; d = dep; ps = dict(pdef)
    for k in ps: d = re.sub(r'\b%s\b' % k, lambda m, k=k: '(%s)' % ps[k], d)
    for k, v in dict(R=R, S=S, T3=T, BR=str(br), K0=str(c[0]), K1=str(c[1]), K2=str(c[2]), T='((%s, %s, %s) : Fin 2 × Fin 2 × Fin 2)' % (R, S, T)).items():
        d = d.replace('{%s}' % k, v)
    assert '{' not in d, d
    return d
ns = 'D4Packing.CasePairs.T2f.%s' % sl
piece = lambda t, c: 'T%s_b%d_k%d%d%d' % ((t[1],) + c)
if JOIN:
    o = ['module', 'public import %s.Slices.%s.Assembly' % (A.BASE, sl)]
    o += ['public import %s.Slices.%s.Pieces.%s' % (A.BASE, sl, piece(t, (i, j, k, m))) for t in TY
          for i in range(t[2]) for j in range(nc) for k in range(nc) for m in range(nc)]
    asm = open(os.path.join(A.PAIRS, 'T2f', 'Slices', sl, 'Assembly.lean')).read()
    opens = re.findall(r'^open .*$', asm.split('namespace ', 1)[1], re.M)   # the Assembly's own opens, so `row` reads as `cert`
    o += ['@[expose] public section', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'namespace %s.Join' % ns,
     'open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Kappa',
     'open D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.Ordinary D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds %s' % ns] + opens
else:
  o = ['import %s.Slices.%s.Assembly' % (A.BASE, sl), 'set_option autoImplicit false', 'namespace %s.DepCheck' % ns,
     'open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Kappa',
     'open D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.Ordinary D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds %s' % ns,
     'def CellTab.L ' + Ldef]
hyps, prf = [], []; n = 0
for t in TY:
    cs = [(i, j, k, m) for i in range(t[2]) for j in range(nc) for k in range(nc) for m in range(nc)]
    for i, j, k, m in cs:
        nm = 'h%s_%d%d%d%d' % (t[1], i, j, k, m); n += 1
        if plant == 'drop-piece' and nm == 'h011_1000': continue
        st = stmt(t, 0 if plant == 'wrong-branch' and nm == 'h011_1000' else i, (j, k, m))
        if JOIN: hyps.append('theorem %s : %s :=\n  Pieces.%s.dep' % (nm, st, piece(t, (i, j, k, m))))
        else: hyps.append('  (%s : %s)' % (nm, st))
    len_ = lambda r, s: 'length_capParts_flat H B W %s.G %s %s _ _ (by norm_num [%s.G])' % (sl, r, s, sl) if flat else 'length_capParts_le H B W %s.G %s %s _ _' % (sl, r, s)
    R, S, Q = t[1]; rel = 'hx.trans_eq' if flat else 'hx.trans_le'
    prf.append('''  · intro i hi j hj k hk m hm
    replace hi : i < %d := hi
    replace hj : j < %d := %s (%s)
    replace hk : k < %d := %s (%s)
    replace hm : m < %d := %s (%s)
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases m
    exacts [%s]''' % (t[2], nc, rel.replace('hx', 'hj'), len_(R, S), nc, rel.replace('hx', 'hk'), len_(R, Q), nc, rel.replace('hx', 'hm'), len_(S, Q),
                      ', '.join('(by assumption)' if plant == 'drop-piece' and (t[1],) + c == ('011', 1, 0, 0, 0) else 'h%s_%d%d%d%d' % ((t[1],) + c) for c in cs)))
if JOIN:
    cty = re.search(r'theorem cert \(O : Open\) :\n(.*?) :=', asm, re.S).group(1).strip()
    o += hyps
    o.append('/-- `Open` of the slice from the sweep\'s pieces. -/\ntheorem open_of_pieces : Assembly.Open := by\n  constructor\n%s' % '\n'.join(prf))
    o.append('/-- **The row of `Cert2624F2` for the slice**, with nothing left open. -/\ntheorem row :\n    %s :=\n  Assembly.cert open_of_pieces' % cty)
    o.append('end %s.Join' % ns)
else:
  o.append('theorem open_of_dep\n%s :\n    Assembly.Open := by\n  constructor\n%s' % ('\n'.join(hyps), '\n'.join(prf)))
  o.append('#print axioms open_of_dep\nend %s.DepCheck' % ns)
open(out, 'w').write('\n'.join(o) + '\n')
print('%s: %d pieces' % (sl, n))
