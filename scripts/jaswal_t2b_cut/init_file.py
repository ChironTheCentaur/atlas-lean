#!/usr/bin/env python3
"""Set up the cut route of type 000 for a T2b chord file whose three marks of class 0 can add up to more than 1.

usage: init_file.py FILE CERTIFICATES_DIR      (FILE as in scripts/jaswal_t2b/files.tsv, e.g. F27_24B_2)

Writes Cut/FILE/{CutTab,SideTab,Side,C000}.lean. The first three are the F27_24A_5 modules with the names of FILE and its
number of classes; C000 comes from gen_cells.py with the mark cap read from the certificate. The Lean modules read every
other number from FILE's tables. Refuses a file with 3 h <= 1 (box charts do). With 2 h > 1 (charts with a mark at 0 then
need the cut too): there it writes only CutTab, and gen_dispatch_cutg.py does the rest."""
import sys, os, re, json, subprocess
from fractions import Fraction as Q
F, CERTS = sys.argv[1:]
GEN = os.path.dirname(os.path.abspath(__file__))
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
T = ATL + '/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2b/'
rel = {l.split()[0]: l.split()[1] for l in open(GEN + '/../jaswal_t2b/files.tsv') if l.strip()}
cert = json.load(open(CERTS + '/' + rel[F])); h = Q(cert['h'][0], 10**6); n = len(cert['h'])
assert 3 * h > 1, 'h = %s: not a file for this route' % h
big = 2 * h > 1
tabs = open(T + 'Triples/%s/Tab.lean' % F).read()
assert 'def P : List ℕ := [2, 3, 5]' in tabs, 'other primes: add them to P in CutTab'
S, D = T + 'Cut/F27_24A_5/', T + 'Cut/%s/' % F
os.makedirs(D, exist_ok=True)
for m in ('CutTab',) if big else ('CutTab', 'SideTab', 'Side'):
    s = open(S + m + '.lean').read().replace('F27_24A_5', F).replace(rel['F27_24A_5'], rel[F])
    s = s.replace('Fin 2 × Fin 2 × Fin 2', 'Fin %d × Fin %d × Fin %d' % (n, n, n))
    if m == 'CutTab' and n == 3 and 2 * h + Q(cert['h'][2], 10**6) > 1 and F != 'F27_24B_2':   # type 002 needs the cut too
        a = '(ubar 1).num.natAbs, 2, 3, 5]'
        assert a in s; s = s.replace(a, '(ubar 1).num.natAbs, 2, 3, 5, (ubar 2).num.natAbs]')
        s = s.replace('then the primes\n`2, 3, 5` of the file\'s constants', 'the primes\n`2, 3, 5` of the file\'s constants (`2` at index `2`), and the third class')
    open(D + m + '.lean', 'w').write(s)
if big: print(F, 'classes', n, 'h', h, '2h > 1: CutTab only, go on with gen_dispatch_cutg.py'); sys.exit()
only = re.findall(r'^def cells_(\w+) ', open(S + 'C000.lean').read(), re.M)
assert len(only) == 9
r = subprocess.run([sys.executable, '-I', GEN + '/gen_cells.py', str(h), str(h), str(h),
                    'D4Packing.CasePairs.T2b.Cut.%s.C000' % F, D + 'C000.lean', '--only', ','.join(only)], capture_output=True, text=True)
print(r.stdout, r.stderr); assert r.returncode == 0
assert re.findall(r'^def cells_(\w+) ', open(D + 'C000.lean').read(), re.M) == only
print(F, 'classes', n, 'h', h, '3h', float(3 * h), 'cells', len(re.findall(r'^def \w+_\d+ : Cell', open(D + 'C000.lean').read(), re.M)))
