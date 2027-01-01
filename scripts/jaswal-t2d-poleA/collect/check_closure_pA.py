"""check_closure_pA.py OTHER [PIN] : run in an atlas-lean checkout (any branch; reads git objects only, writes nothing).
Import closure, at PIN (default the pB run pin), of every module the pole-slice run builds or imports: the tabA Data, Psd,
pairs, count rows, glue and CertA, the W19 engine, the cut assembly, and the tracked modules the VM-generated files import
(roots_generated.txt: read off the generated files of slice 1, 2027-01-01). Compares each closure file between PIN and
OTHER (e.g. #1731's head). Exit 0 iff no shared file differs and none is missing in OTHER: then the VM's oleans replay on OTHER."""
import re, subprocess, sys, os
O = sys.argv[1]; P = sys.argv[2] if len(sys.argv) > 2 else '8256dad6f47a7d5dd950a422dc830d613583e0df'
H = os.path.dirname(os.path.abspath(__file__))
def git(*a): return subprocess.run(['git'] + list(a), capture_output=True)
def show(rev, f):
    r = git('show', '%s:%s' % (rev, f)); return r.stdout if r.returncode == 0 else None
B = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/'
files = git('ls-tree', '-r', '--name-only', P, B).stdout.decode().split('\n')
pat = re.compile(B + r'(T2d/(Data/T2dA|Psd/T2dA|Pairs/PA|CountA/|Files/FA|CertA\.|ScalarsA\.|AssemblyCounts\.|CountCut\.|PoleCut\.)'
                 r'|T2a/W19/|Ladder/(CutAssembly|PoleCutAssembly)\.)')
roots = [f[:-5].replace('/', '.') for f in files if f.endswith('.lean') and pat.match(f)]
roots += [l.strip() for l in open(os.path.join(H, 'roots_generated.txt')) if l.strip()]
seen, st, missing_pin = {}, list(roots), []
while st:
    m = st.pop()
    if m in seen or not m.startswith('MathlibExt'): continue
    b = show(P, m.replace('.', '/') + '.lean')
    if b is None: missing_pin.append(m); seen[m] = None; continue
    seen[m] = b
    st += [x.decode() for x in re.findall(rb'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', b, re.M)]
same, diff, gone = 0, [], []
for m, b in sorted(seen.items()):
    if b is None: continue
    o = show(O, m.replace('.', '/') + '.lean')
    if o is None: gone.append(m)
    elif o != b: diff.append(m)
    else: same += 1
print('PIN', P, 'OTHER', O); print('roots', len(roots), 'closure', len(seen) - len(missing_pin), 'identical', same,
      'differ', len(diff), 'missing in OTHER', len(gone), 'root missing at PIN', len(missing_pin))
for m in diff: print('DIFFER', m)
for m in gone: print('MISSING', m)
for m in missing_pin: print('NOT AT PIN', m)
sys.exit(1 if diff or gone or missing_pin else 0)
