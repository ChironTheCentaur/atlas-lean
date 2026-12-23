"""c2624 PC job, one step: job.py RUN FILE_TAG [BUDGET_S]

Runs the deposit checker on one of the 28 files of `cases.c2624` (pair (26,24)) and, for every chart it
meets that is not yet finished: rebuilds the checker's own subdivision tree (`tree_of`, mirror of
`sign.test_chart`), writes the chart JSON, runs `gen2624b.py` (B = 56, C = 48; the kill-test generator,
unchanged apart from paths) and checks every generated piece with the Lean kernel (`lake env lean -o`).

Restart-proof:
- per chart, after all its pieces pass, one line goes to RUN/res/<file>.charts.tsv (index, boxes, depth,
  pieces, status) and is fsync'd; a later step fast-forwards the checker past every recorded chart
  (test_chart returns the recorded boxes/depth without recomputing), so at most one chart is redone;
- per piece, one line goes to RUN/res/<file>.pieces.tsv (sha256 of the module, rc, wall, peak RSS);
  a piece whose module (same sha256) already passed is not re-run;
- the step stops at the first chart boundary after BUDGET_S (default 2700 s) with exit code 3; exit 0
  means the file is finished (checker reached its end, END line written); exit 1 is an error.
Environment: C2624_DEP (deposit dir sphere-packing-dimension-4-data), C2624_A (atlas-lean checkout,
built), optional C2624_MEM_MB (piece kernel budget, default 5000), C2624_PIECE_TIMEOUT (s, default 1800).
"""
import sys, os, json, time, hashlib, subprocess, importlib.util, runpy, signal, math
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
RUN, FT = os.path.abspath(sys.argv[1]), sys.argv[2]
BUDGET = float(sys.argv[3]) if len(sys.argv) > 3 else 2700.0
DEP = os.environ['C2624_DEP']; A = os.environ['C2624_A']
MEMB = float(os.environ.get('C2624_MEM_MB', '5000')); PTO = float(os.environ.get('C2624_PIECE_TIMEOUT', '1800'))
B, C = 56, 48
KEEP = os.environ.get('C2624_KEEP', 'none')   # none | lean | all (all keeps the .olean files, ~35 GB in all)
PLANT = os.environ.get('C2624_PLANT', '')   # planted control: 'leaf' flips one leaf of the last piece
T0 = time.time()

# --- which deposit file, and its MANIFEST md5
man = {}
for l in open(os.path.join(DEP, 'MANIFEST.tsv')):
    f = l.rstrip('\n').split('\t')
    if len(f) >= 4 and f[1] in ('pole-26-24-counts', 'pair-26-24-slice'):
        man[os.path.basename(f[0])[:-5]] = (f[0], f[1], f[3])
assert len(man) == 28, len(man)
rel, kind, md5 = man[FT]
src = os.path.join(DEP, rel)
assert hashlib.md5(open(src, 'rb').read()).hexdigest() == md5, 'deposit file md5 mismatch: ' + rel


def ident(ft):
    """slice_2.30-2.31 -> S230_231, pole_2.484-2.493552 -> P2484_2493552 (a Lean identifier)"""
    k, r = ft.split('_', 1)
    lo, hi = r.split('-')
    return k[0].upper() + lo.replace('.', '') + '_' + hi.replace('.', '')


FID = ident(FT)
RES = os.path.join(RUN, 'res'); os.makedirs(RES, exist_ok=True)
CH = os.path.join(RES, FT + '.charts.tsv'); PI = os.path.join(RES, FT + '.pieces.tsv')
TMP = os.path.join(RUN, 'tmp', FT); os.makedirs(TMP, exist_ok=True)
GEN = os.path.join(A, 'MathlibExtTest', 'RingTheory', 'MvPolynomial',
                   'PackedBernsteinJaswal2624Plant' if PLANT else 'PackedBernsteinJaswal2624Gen', FID)
os.makedirs(GEN, exist_ok=True)


def rows(path):
    if not os.path.exists(path): return []
    out = []
    for l in open(path):
        if l.endswith('\n'): out.append(l.rstrip('\n').split('\t'))   # a torn last line is ignored
    return out


def append(path, fields):
    with open(path, 'a') as f:
        f.write('\t'.join(str(v) for v in fields) + '\n'); f.flush(); os.fsync(f.fileno())


done = {}
for r in rows(CH):
    if r[0] == 'END':
        print('already finished'); sys.exit(0)
    done[int(r[0])] = r
passed = {(r[0], r[1]) for r in rows(PI) if len(r) >= 4 and r[3] == '0'}   # (module name, sha) that passed

spec = importlib.util.spec_from_file_location('sign', os.path.join(DEP, 'checker', 'marked', 'sign.py'))
S = importlib.util.module_from_spec(spec); sys.modules['sign'] = S; spec.loader.exec_module(S)
from fractions import Fraction


def mult(p, g):
    lo = Fraction(0)
    for pj, gj in zip(p, g):
        if pj < 0 and gj < 0: lo = max(lo, Fraction(int(-pj), int(-gj)))
    assert all(Fraction(int(pj)) - lo * int(gj) >= 0 for pj, gj in zip(p, g))
    return lo


def tree_of(nv, P, G):
    """dump2624.py's tree_of: the subdivision tree of sign.test_chart, recorded"""
    shape = [int(d) + 1 for d in P.degrees()]
    gshape = None
    if G is not None:
        gshape = [int(d) + 1 for d in G.degrees()]
        shape = [max(a, b) for a, b in zip(shape, gshape)]
    p = [-c for c in S.bernstein(P, shape)]
    g = S.bernstein(G, gshape) if G is not None else None
    axes = [a for a in range(nv) if shape[a] > 1]
    st = dict(boxes=0, depth=0)

    def go(p, g, dep):
        st['boxes'] += 1; st['depth'] = max(st['depth'], dep)
        if min(p) >= 0: return 'P'
        if g is not None:
            if max(g) < 0: return 'G'
            raised, now = g, list(gshape)
            for a in range(nv):
                if shape[a] > now[a]:
                    raised = S.along(raised, now, a, S.elevation(now[a] - 1, shape[a] - 1)); now[a] = shape[a]
            if S.multiplier_exists(p, raised):
                m = mult(p, raised); return ['M', m.numerator, m.denominator]
        assert axes and dep < 90, 'chart not decided'
        axis = S.split_axis(p, shape, axes)
        L, R = S.halves(shape[axis] - 1)
        kids = []
        for side, M in ((0, L), (1, R)):
            gh = None
            if g is not None:
                gh = S.along(g, gshape, axis, S.halves(gshape[axis] - 1)[side]) if gshape[axis] > 1 else g
            kids.append(go(S.along(p, shape, axis, M), gh, dep + 1))
        return [axis] + kids
    return shape, gshape, go(p, g, 0), st['boxes'], st['depth']


def piece_size(shape):
    """most boxes per piece under the kernel budget (REPORT.md section 3 constants, calib.json)"""
    K = json.load(open(os.path.join(HERE, 'calib.json')))
    W = B + max(max(shape) - 1 + 4, C + 5) + 1
    mb = math.prod(shape) * W / 1e6
    return max(1, min(K['S_max'], int(MEMB / max(K['mem_MB_per_box_per_Mbit'] * mb, 1e-9))))


def lean(path):
    """kernel-check one module; returns (rc, wall s, peak RSS MB of lake + lean)"""
    t = time.time()
    out = open(path[:-5] + '.out', 'w')
    p = subprocess.Popen(['lake', 'env', 'lean', '-o', path[:-5] + '.olean', path], cwd=A, stdout=out,
                         stderr=subprocess.STDOUT, start_new_session=True)
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            break
        if time.time() - t > PTO:
            os.killpg(p.pid, signal.SIGKILL)
            pid, status, ru = os.wait4(p.pid, 0); break
        time.sleep(0.5)
    rc = os.waitstatus_to_exitcode(status)
    out.close()
    txt = open(path[:-5] + '.out').read()
    if rc == 0 and ('error' in txt or 'warning' in txt or 'sorry' in txt):
        rc = 99   # a module that elaborates with diagnostics is not accepted
    return rc, time.time() - t, ru.ru_maxrss // 1024


idx = [0]
stats = dict(new=0, ff=0)


def tc(nv, P, G, md, mb):
    i = idx[0]; idx[0] += 1
    if i in done:
        stats['ff'] += 1
        return int(done[i][1]), int(done[i][2])
    if time.time() - T0 > BUDGET:
        raise SystemExit(3)
    tag = '%sC%04d' % (FID, i)
    t1 = time.time()
    shape, gshape, tree, boxes, depth = tree_of(nv, P, G)
    cj = os.path.join(TMP, 'chart_%04d.json' % i)
    # the engine is 3-variate: a chart in nv < 3 variables gets degree-0 extra variables (same coefficients,
    # same order, same tree: its axes are < nv)
    pad = [1] * (3 - nv); z = (0,) * (3 - nv)
    key = lambda e: ','.join(map(str, tuple(e) + z))
    json.dump({'file_tag': FT, 'index': i, 'nv': 3, 'nv_chart': nv, 'shape': shape + pad,
               'gshape': gshape + pad if gshape is not None else None, 'boxes': boxes,
               'depth': depth, 'poly': {key(e): str(c) for e, c in P.to_dict().items()},
               'gram': {key(e): str(c) for e, c in G.to_dict().items()} if G is not None else None,
               'tree': tree}, open(cj, 'w'))
    env = dict(os.environ, T2F_SRC=rel, T2F_MD5=md5, T2F_CACHE=TMP)
    sz = piece_size(shape)
    g = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'gen2624b.py'), cj, tag, str(B), str(C),
                        str(sz), GEN] + ([PLANT] if PLANT else []), env=env, capture_output=True, text=True)
    t2 = time.time()
    if g.returncode != 0:
        append(CH, [i, boxes, depth, 0, 'GENFAIL', 'x'.join(map(str, shape)), int(t2 - t1), 0,
                    g.stderr.strip().splitlines()[-1][:200] if g.stderr.strip() else ''])
        return boxes, depth
    info = json.loads(g.stdout.strip().splitlines()[-1])
    bad = 0
    for j in range(info['pieces']):
        m = os.path.join(GEN, '%s_%d.lean' % (tag, j))
        name = os.path.basename(m)
        sha = hashlib.sha256(open(m, 'rb').read()).hexdigest()
        if (name, sha) in passed:
            continue
        rc, wall, peak = lean(m)
        append(PI, [name, sha, info['sizes'][j], rc, '%.1f' % wall, peak])
        bad += rc != 0
        if rc == 0:   # what to keep of a passed piece (a failed one keeps everything)
            stem = m[:-5]
            drop = ['.out'] + ([] if KEEP == 'all' else ['.olean', '.ilean', '.ir', '.ir.sig', '.olean.private',
                                                         '.olean.server']) + ([] if KEEP in ('all', 'lean') else ['.lean'])
            for ext in drop:
                if os.path.exists(stem + ext): os.remove(stem + ext)
    t3 = time.time()
    append(CH, [i, boxes, depth, info['pieces'], 'OK' if bad == 0 else 'FAIL%d' % bad, 'x'.join(map(str, shape)),
                int(t2 - t1), int(t3 - t2), 'refined=%d top=%d' % (info['refined'], info['top'])])
    for f in os.listdir(TMP): os.remove(os.path.join(TMP, f))   # chart JSON + generator cache
    stats['new'] += 1
    return boxes, depth


S.test_chart = tc
script = os.path.join(DEP, 'checker', 'marked', 'two_class', 'pole.py' if kind.startswith('pole') else 'products.py')
args = ['pole-26-24-counts', rel] if kind.startswith('pole') else [rel]
sys.argv = [script] + args
sys.path.insert(0, os.path.dirname(script))
os.chdir(DEP)
rc = 0
try:
    runpy.run_path(script, run_name='__main__')
except SystemExit as e:
    rc = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
    if rc == 3:
        print('BUDGET %s: %d new charts, %d fast-forwarded, %.0f s' % (FT, stats['new'], stats['ff'], time.time() - T0))
        sys.exit(3)
if rc == 0:
    append(CH, ['END', idx[0], int(time.time() - T0)])
print('END %s rc=%s: %d charts in file, %d new, %.0f s' % (FT, rc, idx[0], stats['new'], time.time() - T0))
sys.exit(0 if rc == 0 else 1)
