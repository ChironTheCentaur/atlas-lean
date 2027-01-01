#!/usr/bin/env python3
"""pin_row.py SLICE OUT.lean [--plant] : write a Lean file that checks the statement of Slices/<SLICE>/Join.lean's
`row` against its field of Cert2624F2 (gen_assembly.row_type; S2300 is r4): `example : <field type> := Join.row`,
elaborated in the namespace context of Pair2624Explicit (same opens as gate_assembly's pin). Compile OUT with
`lake env lean`; it must be error-free. --plant uses the type of the next row instead (another field), which must
fail to elaborate."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_assembly as A
ROWS = dict(A.SLICES, S2300='r4'); ROWS.pop('S2250')
sl, out = sys.argv[1:3]; r = ROWS[sl]
if '--plant' in sys.argv: r = 'r%d' % (int(r[1:]) + 1 if r != 'r13' else 12)
ty = A.row_type(r)['ty']
open(out, 'w').write('import %s.Slices.%s.Join\nopen D4Packing.CasePairsData D4Packing.CasePairs D4Packing.PackingBounds\n'
                     '/-- Join.row of %s is the field Cert2624F2.%s -/\nexample : %s :=\n  D4Packing.CasePairs.T2f.%s.Join.row\n'
                     % (A.BASE, sl, sl, r, ty, sl))
print('%s -> Cert2624F2.%s%s' % (sl, r, ' (PLANT: wrong row)' if '--plant' in sys.argv else ''))
