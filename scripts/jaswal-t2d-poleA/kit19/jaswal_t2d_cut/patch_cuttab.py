"""patch_cuttab.py CutTab.lean LAYOUT : replace the ladder kit's `hn_sys` proof (layout_cls2_full needs m >= 3) by the
T2d file's own layout lemma. LAYOUT = m2 (c2302: T2d.layout_m2, cls2 23 on Fin 25) or pole (c241: T2d.layout_pole,
poleCls 24 on Fin 25). Everything else of gen_cuttab.py's output is kept byte for byte."""
import sys, re
p, lay = sys.argv[1], sys.argv[2]
lay, _, dtab = lay.partition(':')   # pole:T2dP2_<slice> names the T2d data module whose tab.n the class counts are
s = open(p).read()
i = s.index('theorem hn_sys'); j = s.index('\nend ', i)
proof = {'m2': '  rw [(D4Packing.CasePairs.T2d.layout_m2 sysC rfl).2.2.2.2.2.2 r]; fin_cases r <;> rfl',
         'pole': '  rw [(D4Packing.CasePairs.T2d.layout_pole sysC rfl).2.2.2.2.2.2 r]\n'
                 '  fin_cases r <;> simp [tab, D4Packing.CasePairs.Ordinary.%s.tab]' % dtab}[lay]
new = 'theorem hn_sys (r : Fin 2) : ncl sysC.cls r = (tab.n.getD r 0 : ℝ) := by\n' + proof + '\n'
s = s[:i] + new + s[j:]
if 'T2d.Layout' not in s:
    s = s.replace('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout\n',
                  'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout\n'
                  'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Layout\n', 1)
open(p, 'w').write(s)
print('patched', p, lay)
