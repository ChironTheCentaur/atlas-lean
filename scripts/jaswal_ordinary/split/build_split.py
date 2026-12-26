#!/usr/bin/env python3
"""build_split.py CHART.lean OUTDIR   (python3 -I, run from anywhere; ATLAS = this checkout)

Build a chart that split_chart_ord.py split: every sub-module <C>_D, <C>_P<j>, <C>_K_<n>, then <C>, one
`lake env lean -o` at a time (never `lake build`: no lake trace for charts). Restart-proof: a module whose
OUTDIR/<C>.mods.json entry has the sha256 of its current source and whose olean still hashes to the recorded
value is not rebuilt (unless a module it imports was), so a restart loses at most one module. Each lean child gets oom_score_adj 1000.
On success writes, like ord_driver.py, OUTDIR/<C>.tgz (all modules' .olean/.olean.private/.olean.server/.ilean/.ir)
OUTDIR/<C>.lean (the assembly, which ord_driver.py compares with .done's src) and OUTDIR/<C>.done, one JSON line {"src", "olean", "engine", "mods": {module: [src sha, olean sha]}}, where
src/olean are the assembly module's. Requires the checkout to be engine B (same check as ord_driver.py).
Prints SPLIT_BUILD_OK <C> with per-module seconds, or SPLIT_BUILD_FAIL <module> (exit 1)."""
import hashlib, json, os, re, subprocess, sys, time
chart, OUT = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
HERE = os.path.dirname(os.path.abspath(__file__))
ATLAS = os.environ.get('ATLAS', os.path.abspath(os.path.join(HERE, '../../..')))
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
EB = '62beb2639fcabe597fd0ee5aa8d59650c0cdeeaa44225ef03962f715da21bf4d'
P2 = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/'
EF = ['T2a/FastFEx.lean', 'T2a/FastFExPieces.lean', 'T2a/FExBridge.lean', 'T2a/FExCut.lean', 'T2a/FastCut.lean',
      'T2a/FastHom.lean', 'T2a/Layout.lean', 'T2a/PairBox.lean', 'T2a/Certs.lean', 'T2a/Scalars.lean',
      'T2a/Side.lean', 'T2a/TripleSym.lean', 'RootB/Cells/FExDecEq.lean']
eng = hashlib.sha256(''.join(sha(os.path.join(ATLAS, P2 + f)) for f in sorted(EF)).encode()).hexdigest()
if eng != EB and os.environ.get('ALLOW_OTHER_ENGINE') != '1': sys.exit('ENGINE_NOT_B %s' % eng)
d0, base = os.path.dirname(chart), os.path.basename(chart)[:-5]
rel = os.path.relpath(d0, ATLAS)
assert os.path.exists(os.path.join(d0, base + '_D.lean')), 'not split: run split_chart_ord.py first'
txt = open(chart).read()
subs = re.findall(r'public import \S+\.(%s_(?:P\d+|K_\w+))\n' % re.escape(base), txt)
mods = [base + '_D'] + subs + [base]
assert len(subs) >= 9, subs
os.makedirs(OUT, exist_ok=True)
MJ = os.path.join(OUT, base + '.mods.json')
rec = json.load(open(MJ)) if os.path.exists(MJ) else {}
LIB = os.path.join(ATLAS, '.lake/build/lib/lean')
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
def _oom():
    try: open('/proc/self/oom_score_adj', 'w').write('1000')
    except OSError: pass
times, rebuilt = [], []
for m in mods:
    srcp = os.path.join(d0, m + '.lean'); ol = os.path.join(LIB, rel, m + '.olean')
    # an importer is rebuilt when anything it imports was: <C>_D feeds every module, every module feeds <C>
    stale_dep = (base + '_D' in rebuilt) or (m == base and rebuilt)
    if not stale_dep and m in rec and rec[m][0] == sha(srcp) and os.path.exists(ol) and rec[m][1] == sha(ol):
        times.append('%s=kept' % m); continue
    # forget this module and everything that imports it BEFORE building, so a restart mid-way cannot keep them
    for x in (mods if m == base + '_D' else [m, base]): rec.pop(x, None)
    json.dump(rec, open(MJ, 'w'))
    os.makedirs(os.path.dirname(ol), exist_ok=True)
    t0 = time.time()
    r = subprocess.run(['lake', 'env', 'lean', '-o', ol, os.path.relpath(srcp, ATLAS)], cwd=ATLAS, env=ENV,
                       capture_output=True, text=True, preexec_fn=_oom)
    open(os.path.join(OUT, m + '.build.log'), 'w').write(r.stdout + r.stderr)
    if r.returncode != 0 or 'error' in r.stdout:
        print('SPLIT_BUILD_FAIL %s rc=%d %ds' % (m, r.returncode, time.time() - t0)); print(r.stdout[-3000:]); sys.exit(1)
    rec[m] = [sha(srcp), sha(ol)]; json.dump(rec, open(MJ, 'w')); rebuilt.append(m)
    times.append('%s=%ds' % (m, time.time() - t0))
files = [os.path.join(rel, m + e) for m in mods for e in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir')
         if os.path.exists(os.path.join(LIB, rel, m + e))]
subprocess.run(['tar', 'czf', os.path.join(OUT, base + '.tgz'), '-C', LIB] + files, check=True)
open(os.path.join(OUT, base + '.done'), 'w').write(json.dumps(dict(
    src=rec[base][0], olean=rec[base][1], engine=EB, mods={m: rec[m] for m in mods})) + '\n')
# ord_driver.py treats a chart as done when .done's src equals the saved copy OUTDIR/<C>.lean: save the assembly
open(os.path.join(OUT, base + '.lean'), 'w').write(txt)
print('SPLIT_BUILD_OK %s %s' % (base, ' '.join(times)))
