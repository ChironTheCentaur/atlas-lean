"""verify_pA.py --tree ROOT --ship DIR : VERIFY ONLY (opens nothing for writing) the pole-slice outputs in a checkout whose
sources and .lake/build come from read-only mounts (squash images as overlay lowers). DIR is what final_pB.sh shipped:
done/, tables/, records/A_<slice>/<T>/<cid>.done, shipped_sha256.txt.
 1 census by SET: census_pA.py on DIR (the 30 tables against the done lists): 1,575 cells, 0 open.
 2 the tables in the tree are the shipped tables (byte for byte): Ladder/Cut/A_<s>/C000.lean, C001.lean, CutTab.lean.
 3 every cell: each module its .done record names has the recorded sha256 in the tree, and its .olean exists.
 4 the 58 generated files (rows, ACut, FA4-15, CertAFinal) match shipped_sha256.txt, and each has its .olean.
Exit 0 and `VERIFY_PA PASS` iff all hold. Prints the first 10 failures of each kind and their counts."""
import sys, os, json, hashlib, subprocess, argparse, glob
ap = argparse.ArgumentParser(); ap.add_argument('--tree', required=True); ap.add_argument('--ship', required=True)
a = ap.parse_args()
H = os.path.dirname(os.path.abspath(__file__))
PD = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/'
LIB = os.path.join(a.tree, '.lake/build/lib/lean')
def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()
fails = {}
def bad(kind, msg): fails.setdefault(kind, []).append(msg)
# 1
r = subprocess.run([sys.executable, '-I', os.path.join(H, 'census_pA.py'), a.ship + '/tables', a.ship + '/done'],
                   capture_output=True, text=True)
print(r.stdout.strip().split('\n')[-2]); cen = r.returncode == 0
if not cen: bad('census', r.stdout.strip().split('\n')[-1])
# 2
for t in sorted(glob.glob(a.ship + '/tables/A_*_C*.lean')):
    b = os.path.basename(t); s, f = b[2:b.rindex('_')], b[b.rindex('_') + 1:]
    p = os.path.join(a.tree, PD, 'Ladder/Cut/A_%s/%s' % (s, f))
    if not os.path.exists(p): bad('table', 'missing ' + p)
    elif sha(p) != sha(t): bad('table', 'differs ' + p)
# 3
ncell = nmod = 0
for rec in sorted(glob.glob(a.ship + '/records/A_*/*/*.done')):
    F = rec.split('/')[-3]; d = json.load(open(rec)); ncell += 1
    for name, h in d['sha'].items():
        nmod += 1
        p = os.path.join(a.tree, PD, 'Ladder/Cut', F, name)
        o = os.path.join(LIB, PD, 'Ladder/Cut', F, name[:-5] + '.olean')
        if not os.path.exists(p): bad('cell-src', 'missing %s (%s)' % (p, d['cid']))
        elif sha(p) != h: bad('cell-src', 'sha differs %s (%s)' % (p, d['cid']))
        if not os.path.exists(o): bad('cell-olean', 'missing ' + o)
# 4
ngen = 0
for l in open(a.ship + '/shipped_sha256.txt'):
    h, f = l.split(); ngen += 1
    p = os.path.join(a.tree, f); o = os.path.join(LIB, f[:-5] + '.olean')
    if not os.path.exists(p): bad('generated', 'missing ' + f)
    elif sha(p) != h: bad('generated', 'sha differs ' + f)
    if not os.path.exists(o): bad('generated-olean', 'missing ' + o)
if ngen != 58: bad('generated', 'shipped_sha256.txt lists %d files, not 58' % ngen)
print('cells %d, cell modules %d, generated %d' % (ncell, nmod, ngen))
for k, v in fails.items():
    print('FAIL %s: %d' % (k, len(v))); [print('  ' + x) for x in v[:10]]
ok = not fails
print('VERIFY_PA', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
