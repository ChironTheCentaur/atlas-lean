#!/usr/bin/env python3
"""rename_tabA.py OUT.lean K : turn gen_glue_pole.py's c241-slice-24 names into tabA slice K names."""
import sys, re
p, k = sys.argv[1], sys.argv[2]; s = open(p).read()
s = s.replace('s241_24', 'sA_%s' % k).replace('P24_caps', 'A%s_caps' % k)
s = s.replace('P24_count.1', 'A%s_cnt1' % k).replace('P24_count.2', 'A%s_below' % k)
s = re.sub(r'\bbP24\b', 'bA%s' % k, s); s = re.sub(r'\bwP24\b', 'wA%s' % k, s)
P = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.'
s = s.replace(P + 'T2d.Scalars\n', P + 'T2d.ScalarsA\n').replace(P + 'T2dScalars\n', P + 'T2dScalarsA\n')
s = s.replace('D4Packing.CasePairsData.T2dScalars\n', 'D4Packing.CasePairsData.T2dScalarsA\n')
s = s.replace('slice 24 of `c241`', 'slice %s of `tabA` (`c2624` field `pA`)' % k)
assert 'P24' not in s and 's241' not in s
open(p, 'w').write(s)
