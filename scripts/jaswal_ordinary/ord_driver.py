#!/usr/bin/env python3
"""Restart-proof driver for the Jaswal `cases.ordinary` triple charts (2,204 canonical FastFEx charts).

usage: ord_driver.py MANIFEST.tsv OUTDIR [--workers K] [--only 26-25,...] [--gen-only] [--build-only]

MANIFEST rows: file  t  F  J  grid  boxes  cid   (canonical_charts.tsv from make_manifest.py: census +\ngen_dispatch.py's canonical charts and numbering)
One piece of work = one chart (gen <= ~8 min, build <= ~4 min on a 4-core cloud box). A piece is done
when OUTDIR/<file>/<T>_<cid>.done exists, names the sha256 of the module it built and the engine-B
digest (JASWAL-FINISH/engine/ENGINE_B.json) it was built on; a restart
re-runs only pieces without that marker (at most one chart per worker is lost).
Each finished piece leaves, in OUTDIR/<file>/: the module (.lean), its olean tarball (.tgz), the
generator stats (.json) and the build log. OUTDIR must survive a restart (not the container/WSL tmp).
Builds take 7.5-12 GB each: K workers need about 13*K GB of free RAM. Stops between pieces when
OUTDIR/PAUSE exists.
"""
STRONG = {'29-24'}
import argparse, hashlib, json, os, subprocess, sys, threading, time, queue
ap = argparse.ArgumentParser()
ap.add_argument('manifest'); ap.add_argument('out')
ap.add_argument('--workers', type=int, default=1)
ap.add_argument('--only', default='')
ap.add_argument('--gen-only', action='store_true'); ap.add_argument('--build-only', action='store_true')
a = ap.parse_args()
ATLAS = os.environ.get('ATLAS', os.path.expanduser('~/atlas-lean'))
GEN = os.environ.get('GEN', os.path.dirname(os.path.abspath(__file__)) + '/gen_chart_fex.py')
PY = os.environ.get('PY', sys.executable)
DEP = os.environ.get('DEP', os.path.expanduser('~/dep/dl/sphere-packing-dimension-4-data'))
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
PK = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples'
NS = 'D4Packing.CasePairs.Ordinary'
lock = threading.RLock()   # piece() logs while holding it (Tab build)
# Engine digest of the checkout: same file list and formula as JASWAL-FINISH/engine/check_engine.py.
# Every .done records it, a marker from another engine counts as not done, and the driver refuses to
# start unless the checkout is engine B (ALLOW_OTHER_ENGINE=1 overrides, for tests only).
ENGINE_B = '62beb2639fcabe597fd0ee5aa8d59650c0cdeeaa44225ef03962f715da21bf4d'
_EF = ['T2a/FastFEx.lean', 'T2a/FastFExPieces.lean', 'T2a/FExBridge.lean', 'T2a/FExCut.lean', 'T2a/FastCut.lean',
       'T2a/FastHom.lean', 'T2a/Layout.lean', 'T2a/PairBox.lean', 'T2a/Certs.lean', 'T2a/Scalars.lean',
       'T2a/Side.lean', 'T2a/TripleSym.lean', 'RootB/Cells/FExDecEq.lean']
def _eh(rel):
    p = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/%s' % (ATLAS, rel)
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
ENGINE = hashlib.sha256(''.join(_eh(k) for k in sorted(_EF)).encode()).hexdigest()
if ENGINE != ENGINE_B and os.environ.get('ALLOW_OTHER_ENGINE') != '1':
    print('ENGINE_NOT_B', ENGINE, '(checkout %s is not engine B; pull the pinned branch)' % ATLAS); sys.exit(2)
print('engine', ENGINE, flush=True)


def read_done(p):
    # .done = one JSON line {"src": sha256 of the module, "olean": sha256 of its olean, "engine": digest}.
    # Older plain-text markers ("<src> <olean>") have no engine and read as not done.
    try: return json.loads(open(p).read().splitlines()[0])
    except Exception: return {}


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


def log(d, **kw):
    kw['ts'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    with lock:
        open(os.path.join(d, 'state.jsonl'), 'a').write(json.dumps(kw) + '\n')
        print(json.dumps(kw), flush=True)


def piece(row):
    f, t, F, J, grid, boxes = row[:6]
    n, N = f.split('-'); m = 'F%s_%s' % (n, N)
    cid = row[6]                        # gen_dispatch.py's chart number cNN (stable, = proof enumeration)
    TT = t.upper(); od = os.path.join(a.out, f); os.makedirs(od, exist_ok=True)
    rel_dir = '%s/%s' % (PK.replace('.', '/'), m)
    mod = os.path.join(ATLAS, rel_dir, '%s_%s.lean' % (TT, cid))
    done = os.path.join(od, '%s_%s.done' % (TT, cid))
    saved = os.path.join(od, '%s_%s.lean' % (TT, cid))
    if not os.path.exists(saved) and os.path.exists(mod):
        subprocess.run(['cp', mod, saved])      # charts generated elsewhere (cloud): keep the saved copy too
    if os.path.exists(done):
        dm = read_done(done)
        if dm.get('engine') == ENGINE and dm.get('src') == sha(saved):
            return
    if os.path.exists(os.path.join(a.out, 'PAUSE')):
        return
    tabo = os.path.join(ATLAS, '.lake/build/lib/lean', rel_dir, 'Tab.olean')
    if not os.path.exists(os.path.join(ATLAS, rel_dir, 'Tab.lean')):
        return                          # this file's Tab module is not on the branch yet: rerun after a pull
    stamp = os.path.join(od, 'Tab.engine')   # the Tab olean was last built by lake on this engine
    if not os.path.exists(tabo) or (open(stamp).read().strip() if os.path.exists(stamp) else '') != ENGINE:
        with lock:                      # one lake build at a time (pulls Data/Files/Pairs/Psd of the file)
            if not os.path.exists(tabo) or (open(stamp).read().strip() if os.path.exists(stamp) else '') != ENGINE:
                r = subprocess.run(['lake', 'build', '%s.%s.Tab' % (PK, m),
                                    'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut',
                                    'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge',
                                    'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.OrdinarySide'],
                                    # (charts import only Tab, FastCut, Files.C<n>_<N> and OrdinarySide; Ordinary.Ordinary
                                    # pulls all 23 Pairs files and is needed only by build_closed.sh)
                                   cwd=ATLAS, env=ENV,
                                   capture_output=True, text=True)
                log(a.out, step='tab', f=f, rc=r.returncode, engine=ENGINE)
                if r.returncode != 0: return
                open(stamp, 'w').write(ENGINE + '\n')
    if not os.path.exists(mod) and os.path.exists(saved):
        subprocess.run(['cp', saved, mod])
    if not os.path.exists(mod):
        if a.build_only: return
        rel = 'pairs/%s/%s' % (f, sorted(x for x in os.listdir(os.path.join(DEP, 'certificates', 'pairs', f)) if x.endswith('.json'))[0])
        dsha = sha(os.path.join(DEP, 'certificates', rel))
        t0 = time.time()
        base = [PY, '-I', GEN, '--atlas', ATLAS, '--tab-import', '%s.%s.Tab' % (PK, m),
            '--tab-pkg', '%s.Triples.%s' % (NS, m), '--data-ns', '%s.%s' % (NS, m),
            '--sys', '(%s.stdSys %s %s)' % (NS, n, N), '--deposit', rel, '--sha', dsha, '--t', t,
            '--F', F, '--J', J, '--cid', cid, '--out', mod, '--ns', '%s.Triples.%s.%s_%s' % (NS, m, TT, cid),
            '--stats', os.path.join(od, '%s_%s.json' % (TT, cid)),
            '--max-boxes', str(max(20000, 40 * int(boxes)))]   # give up early; the retry settings come next
        # Fast settings first; if the box tree does not close, retry with the deposit's gradient split,
        # depth 40 and 40 more guard bits (29-24's degree-14 charts need depth 29; they start there).
        tries = [['--B', '40', '--split', 'rr', '--depth', '30'],
                 ['--B', '60', '--wextra', '40', '--split', 'grad', '--depth', '40']]
        if f in STRONG: tries = tries[1:]
        for k, extra in enumerate(tries):
            r = subprocess.run(base + extra, cwd=ATLAS, env=ENV, capture_output=True, text=True)
            if r.returncode == 0: break
            log(a.out, step='gen-retry', f=f, cid='%s_%s' % (TT, cid), rc=r.returncode, attempt=k)
        log(a.out, step='gen', f=f, cid='%s_%s' % (TT, cid), rc=r.returncode, s=round(time.time() - t0))
        if r.returncode != 0:
            open(os.path.join(od, '%s_%s.genfail' % (TT, cid)), 'w').write(r.stdout[-4000:] + r.stderr[-4000:])
            return
        w = subprocess.run([sys.executable, '-I', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'wrap100.py'),
                            mod], capture_output=True, text=True)
        if w.returncode != 0:
            open(os.path.join(od, '%s_%s.genfail' % (TT, cid)), 'w').write('wrap100: ' + w.stdout + w.stderr)
            os.remove(mod); return
        subprocess.run(['cp', mod, saved])
    if a.gen_only: return
    olean = os.path.join(ATLAS, '.lake/build/lib/lean', rel_dir, '%s_%s.olean' % (TT, cid))
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    # Out-of-memory guard: count attempts in <cid>.attempts before the build. A chart whose build twice left no
    # record (the OOM killer took the driver, not lean) or failed is skipped and logged step=skip, for a bigger
    # machine. The lean child gets oom_score_adj 1000, so the kernel kills it rather than the driver.
    att = os.path.join(od, '%s_%s.attempts' % (TT, cid))
    k = int(open(att).read() or 0) if os.path.exists(att) else 0
    if k >= int(os.environ.get('MAX_ATTEMPTS', '2')):
        log(a.out, step='skip', f=f, cid='%s_%s' % (TT, cid), attempts=k, why='failed or killed %d times' % k)
        return
    open(att, 'w').write(str(k + 1))
    def _oom():
        try: open('/proc/self/oom_score_adj', 'w').write('1000')
        except OSError: pass
    t0 = time.time()
    r = subprocess.run(['lake', 'env', 'lean', '-o', olean, os.path.relpath(mod, ATLAS)], cwd=ATLAS, env=ENV,
                       capture_output=True, text=True, preexec_fn=_oom)
    open(os.path.join(od, '%s_%s.build.log' % (TT, cid)), 'w').write(r.stdout + r.stderr)
    log(a.out, step='build', f=f, cid='%s_%s' % (TT, cid), rc=r.returncode, s=round(time.time() - t0), engine=ENGINE)
    if r.returncode == 0 and 'error' not in r.stdout:
        base = os.path.join(ATLAS, '.lake/build/lib/lean')
        stem = os.path.join(rel_dir, '%s_%s' % (TT, cid))
        subprocess.run(['tar', 'czf', os.path.join(od, '%s_%s.tgz' % (TT, cid)), '-C', base] +
                       [stem + e for e in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir')
                        if os.path.exists(os.path.join(base, stem + e))])
        open(done, 'w').write(json.dumps(dict(src=sha(saved), olean=sha(olean), engine=ENGINE)) + '\n')
        if os.path.exists(att): os.remove(att)


rows = [l.rstrip('\n').split('\t') for l in open(a.manifest) if l.strip()]
if a.only: rows = [r for r in rows if r[0] in a.only.split(',')]
q = queue.Queue()
for r in rows: q.put(r)


def worker():
    while True:
        try: r = q.get_nowait()
        except queue.Empty: return
        try: piece(r)
        except Exception as e: log(a.out, step='error', f=r[0], err=str(e)[:300])


ths = [threading.Thread(target=worker) for _ in range(a.workers)]
for th in ths: th.start()
for th in ths: th.join()
def _ok(r):
    TT, cid = r[1].upper(), r[6]
    d = read_done(os.path.join(a.out, r[0], '%s_%s.done' % (TT, cid)))
    return d.get('engine') == ENGINE and d.get('src') == sha(os.path.join(a.out, r[0], '%s_%s.lean' % (TT, cid)))
print('ENGINE_B_DONE %d of %d pieces (engine %s)' % (sum(1 for r in rows if _ok(r)), len(rows), ENGINE))
print('pass complete; rerun to retry any piece without a valid .done marker')
