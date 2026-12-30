#!/usr/bin/env python3
"""Restart-proof driver for the Jaswal ladder box files (N21 m8, m9): every canonical triple chart.

usage: driver_ladder.py N m [--types t000,t001,t011,t111] [--only t000_c00,...] [--limit K] [--retry-oom]
                           [--selftest | --selftest-split]
paths: env.sh (ATLAS, DEP, GEN, RUNS).  Source env.sh's values are read from the environment.

Pieces (each well under an hour; measured 2026-12-23 in a 4-core/15 GB cloud container):
  prep    Data + FastTab modules for the file                      ~1 min
  chart   one canonical chart: generate (Lean probe + tree search), ~0.5-3 min
          then `lake build` of the module                          ~0.5-2.5 min, peak RSS <= 10.4 GB
State is append-only JSONL in $RUNS/F<N>_<m>/state.jsonl. A chart is skipped when a build record
says ok on the same module bytes (sha256) AND the deposit file has the sha the module names, so a
restart (container, WSL, reboot) loses at most the chart in flight. Every 10 built charts, and at
the end, the chart sources + state are tarred to $RUNS/F<N>_<m>/charts.tgz (atomic rename).
Generation tries B = 32, then 48, then 64 (the tight vertex charts, where the file's margin is exactly 0,
need B >= 48; on N21/m9 t000 c00 the generator's model and Lean's check disagree at B = 64 and agree at 48,
so a chart whose build is red moves on to the next B). A chart red at every B is left for a person.
The chart's last theorem (ChartOK) is stated for every system S with the file's mark bounds and class sizes
(hypotheses hh, hn), so a chart needs no statement system; the file's dispatch passes S, hh, hn on.
t111 has the same S3 symmetry as t000, so it uses t000's canonical list.
Heavy charts are split by the generator into chained part modules <chart>_p<j>, <chart>_q<j> (from
scripts/jaswal_t2b @ 123a4288ace); the recorded sha then covers the chart and all its parts.
Several drivers of the same file and types share its charts: each chart is locked by the driver that works on it.
A build killed for memory (exit 137) is recorded with oom=true: the chart is left alone until a run with
--retry-oom (run that one alone in the container); it does not count as a red build. There, a second memory kill makes
the driver write the box search as small part modules and the checks before the last one as a module <chart>_b0, and
the last one as modules <chart>_d<i>, and build once more.
If SAVE is set (a folder that outlives the container), state.jsonl is copied to $SAVE/F<N>_<m>/ after every
chart, and new chart sources go there as charts_*.tgz every 10 charts or 25 min; a fresh container restores from it.
--selftest: planted defects must each FAIL to build: leaf, field, gram on chart t000 c25; for a file with cosine ceilings
(upper_cos: charts under the ceilings, T2a.CeilChart) also ceil (ceilings 1e-6 too high) and con (a leaf given the wrong
constraint), all five on chart t111 c06. --plants a,b runs only those, so they can run in parallel.
--selftest-split: t011 c00 forced into parts must build, and planted leaves in a part, in a stub piece and in the
top stub must each FAIL to build.
"""
import fcntl, glob, hashlib, json, os, re, signal, subprocess, sys, time

A = sys.argv[1:]
N, m = A[0], A[1]
TYPES = 't000,t001,t011,t111'
LIMIT = None
if '--types' in A: TYPES = A[A.index('--types') + 1]
if '--limit' in A: LIMIT = int(A[A.index('--limit') + 1])
SELF = '--selftest' in A
SELFSPLIT = '--selftest-split' in A
SPLITP, SELFP = ('', 'leaf', 'pcleaf', 'topleaf'), None
if '--plants' in A: SPLITP = SELFP = A[A.index('--plants') + 1].split(',')     # e.g. topleaf, to rerun one, or run them in parallel
RETRY_OOM = '--retry-oom' in A
ONLY = set(A[A.index('--only') + 1].split(',')) if '--only' in A else None
E = os.environ
ATLAS, DEP, GEN, RUNS, KIT = E['ATLAS'], E['DEP'], E['GEN'], E['RUNS'], E['KIT']
NAME = 'F%s_%s' % (N, m)
REL = 'ladders/N%s/m%s.json' % (N, m)
LPKG = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder'
LDIR = ATLAS + '/' + LPKG.replace('.', '/')
CDIR = '%s/%s' % (LDIR, NAME)
RUN = '%s/%s' % (RUNS, NAME)
DNSN = 'D4Packing.CasePairs.Ladder.' + NAME
os.makedirs(RUN, exist_ok=True); os.makedirs(CDIR, exist_ok=True)
STATE = RUN + '/state.jsonl'
BS = (32, 48, 64)
MAXB = E.get('LADDER_MAXBOX', '20000')   # box cap of the tree search


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


def parts(p):
    # the part modules of chart file p, in a fixed order
    rx = re.compile(re.escape(os.path.basename(p)[:-len('.lean')]) + r'_([pqbd])(\d+)\.lean$')
    f = [(m.group(1), int(m.group(2)), q) for q in glob.glob(p[:-len('.lean')] + '_[pqbd]*.lean')
         for m in [rx.match(os.path.basename(q))] if m]
    return [q for _, _, q in sorted(f)]


def csha(p):
    # sha of a chart: the file's own sha if it has no parts, else the sha of all the shas
    ps = parts(p)
    if not os.path.exists(p) or not ps: return sha(p)
    return hashlib.sha256('\n'.join([sha(p)] + [os.path.basename(q) + ' ' + sha(q) for q in ps]).encode()).hexdigest()


def clear(p):
    for q in parts(p) + [p]:
        if os.path.exists(q): os.remove(q)


DSHA = sha('%s/certificates/%s' % (DEP, REL))
# Files with fields beyond the base form whose extras change only the pair rows (N22 m6-9: squares,
# upper_cos, discount; N23 m5-8: also mass, spread) use the committed DataM module (gen_data.py --formdatam;
# check_triple_rows.py shows their triple rows are the base form's). Any other extra field is refused.
BASE = {'b', 'deg', 'edge', 'flow', 'h', 'marg', 'mean', 'n', 'pair', 'root', 'units', 'upper', 'w'}
PAIRONLY = {'squares', 'upper_cos', 'discount', 'mass', 'spread'}
_keys = set(json.load(open('%s/certificates/%s' % (DEP, REL))))
assert BASE <= _keys and _keys <= BASE | PAIRONLY, 'fields %s: not base form + pair-only extras' % sorted(_keys - BASE)
if _keys - BASE: assert os.path.exists('%s/DataM/%s.lean' % (LDIR, NAME)), 'no DataM module for ' + NAME
CEIL = 'upper_cos' in _keys        # the triple rows hold only under these cosine ceilings: charts state ChartK
FORM = 'K' if CEIL else 'L'        # statement form of the charts; a record of the other form (or, for K, of none) is never counted
# the Lean modules a chart is checked by: a build made with other versions of them does not count, and the chart is built again
T2A = os.path.dirname(LDIR) + '/T2a/'
ESHA = hashlib.sha256(''.join(sha(T2A + f + '.lean') for f in ('FastFEx', 'FastFExPieces', 'FExBridge', 'FastCut', 'CeilChart', 'CeilSplit'))
                      .encode()).hexdigest()[:16]
GSHA = hashlib.sha256((sha(GEN + '/gen_chart_fex.py') + sha(GEN + '/treesearch.c')).encode()).hexdigest()


def log(**kw):
    kw['form'] = FORM; kw['ts'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    with open(STATE, 'a') as f:
        f.write(json.dumps(kw) + '\n'); f.flush(); os.fsync(f.fileno())
    print(json.dumps(kw), flush=True)


def state():
    st = {}
    if os.path.exists(STATE):
        for l in open(STATE):
            try: r = json.loads(l)
            except Exception: continue          # a line torn by a restart is ignored
            if r.get('form', 'L') != FORM: continue     # e.g. the charts without ceilings of before 2026-12-24
            st.setdefault((r.get('step'), r.get('cid')), []).append(r)
    return st


CUR = []


def stop(*_):
    # SIGTERM: stop the build in flight too (it runs in its own session)
    for p in CUR:
        try: os.killpg(p.pid, signal.SIGKILL)
        except Exception: pass
    try: save(force=True)              # charts built since the last archive
    except Exception as e: print('not saved: %s' % e, flush=True)
    sys.exit(143)


signal.signal(signal.SIGTERM, stop)


def measured(cmd, cwd):
    """run cmd; return (rc, wall s, peak RSS MB of the lean processes this command started, tail of output)"""
    s = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    CUR[:] = [p]
    peak = 0
    import threading
    out = []
    th = threading.Thread(target=lambda: out.append(p.stdout.read())); th.start()
    while p.poll() is None:
        tot = 0
        for pid in os.listdir('/proc'):
            if not pid.isdigit(): continue
            try:
                # field 6 of stat is the session: another worker's lean is not counted here
                if int(open('/proc/%s/stat' % pid).read().rsplit(')', 1)[1].split()[3]) != p.pid: continue
                if 'lean' in open('/proc/%s/comm' % pid).read():
                    tot += int(open('/proc/%s/statm' % pid).read().split()[1]) * 4096 // 2 ** 20
            except Exception: pass
        peak = max(peak, tot); time.sleep(1)
    th.join(); CUR.clear()
    return p.returncode, round(time.time() - s), peak, '\n'.join(l[:300] for l in (out[0] if out else '').split('\n') if 'error' in l or 'code 137' in l)[:3000] + '\n' + (out[0] if out else '')[-3000:]


def lean_err(out):
    return 'code 137' not in out and any('.lean:' in l for l in out.split('\n') if 'error' in l)


def any_system(path):
    """ChartOK for every system S with S.h = ubar and the file's class sizes, instead of one named system"""
    s = open(path).read(); i = s.rindex('\ntheorem ')
    if CEIL:                   # the generator already writes it so
        assert 'S.h r' in s[i:] and 'SYS_NONE' not in s; return
    h, g = s[:i], s[i:]
    def one(a, b, x):
        assert x.count(a) == 1, 'glue: %r occurs %d times' % (a, x.count(a))
        return x.replace(a, b)
    g = re.sub(r'^\ntheorem (c\d+) :', lambda m: '\ntheorem %s {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin 2) ι)\n'
               '    (hh : ∀ r, S.h r = (%s.ubar r : ℝ)) (hn : ∀ r, ncl S.cls r = (%s.tab.n.getD r 0 : ℝ)) :'
               % (m.group(1), DNSN, DNSN), g)
    g = one('rowT SYS_NONE', 'rowT S', g); g = one('Tab.bQ Tab.wQ SYS_NONE', 'Tab.bQ Tab.wQ S', g)
    g = one('Tab.hh_sys Tab.hn_sys', 'hh hn', g)
    assert 'S.h r' in g and 'SYS_NONE' not in h + g
    open(path, 'w').write(h + g)


def gen(t, F, J, cid, plant='', B=32, tag='', more=()):
    T = t.upper(); suf = '_' + (tag or plant) if tag or plant else ''
    out = '%s/%s_%s%s.lean' % (CDIR, T, cid, suf)
    stats = '%s/gen_%s_%s%s.json' % (RUN, t, cid, suf)
    tt = t
    cmd = ['python3', '-I', GEN + '/gen_chart_fex.py', '--atlas', ATLAS,
           '--tab-import', '%s.%sTab' % (LPKG, NAME), '--tab-pkg', 'D4Packing.CasePairs.Ladder.' + NAME,
           '--data-ns', 'D4Packing.CasePairs.Ladder.' + NAME, '--open', 'D4Packing.CasePairs.Ladder',
           '--sys', 'SYS_NONE', '--deposit', REL, '--sha', DSHA, '--t', tt, '--F', F, '--J', J, '--cid', cid,
           '--out', out, '--ns', 'D4Packing.CasePairs.Ladder.%s.%s_%s%s' % (NAME, T, cid, suf),
           '--stats', stats, '--mode', 'auto', '--B', str(B), '--max-boxes', MAXB, '--ceil', str(int(CEIL)),
           '--probe-cache', '%s/probe_%s_%s' % (RUN, t, cid)] + (['--plant', plant] if plant else [])
    cmd += list(more)
    clear(out)                 # parts of an earlier generation must not stay behind
    if os.path.exists(stats): os.remove(stats)      # nor its record, which would hide a generator crash
    s = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=RUN)
    try: info = json.load(open(stats))
    except Exception: info = dict(status='ERROR', err=(r.stdout + r.stderr)[-1500:])
    if info.get('status') == 'OK': any_system(out)
    info['wall'] = round(time.time() - s)
    return out, info


def canon(t):
    tl = 't000' if t == 't111' else t
    o = subprocess.run(['python3', '-I', GEN + '/gen_dispatch.py', 'list', tl], capture_output=True, text=True, cwd=RUN).stdout
    return [(l.split(' ') + [''])[:3] for l in o.strip().split('\n') if l.strip()]


def modname(path):
    return path[len(ATLAS) + 1:-len('.lean')].replace('/', '.')


def checkpoint():
    rel = CDIR[len(ATLAS) + 1:]
    with open(RUN + '/ckpt.lock', 'w') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        subprocess.run('cd %s && tar czf %s/charts.tgz.tmp %s -C %s state.jsonl && mv %s/charts.tgz.tmp %s/charts.tgz'
                       % (ATLAS, RUN, rel, RUN, RUN, RUN), shell=True)


SAVE = E.get('SAVE', '')
SDIR = '%s/%s' % (SAVE, NAME)
NEW, LAST = [], [time.time()]


def save(force=False):
    """copy state (and, now and then, new chart sources) to $SAVE"""
    if not SAVE: return
    os.makedirs(SDIR, exist_ok=True)
    if NEW and (force or len(NEW) >= 10 or time.time() - LAST[0] > 1500):
        tgz = 'charts_%s_%s_%d.tgz' % (time.strftime('%m%dT%H%M%S', time.gmtime()), TYPES.replace(',', '-'), os.getpid())
        files = [os.path.relpath(q, ATLAS) for p in NEW for q in [p] + parts(p)]
        subprocess.run(['tar', 'czf', '%s/%s' % (RUN, tgz), '-C', ATLAS] + files, check=True)
        subprocess.run('cp %s/%s %s/.%s.tmp && mv %s/.%s.tmp %s/%s && rm %s/%s'
                       % (RUN, tgz, SDIR, tgz, SDIR, tgz, SDIR, tgz, RUN, tgz), shell=True, check=True)
        NEW.clear(); LAST[0] = time.time()
    with open(RUN + '/save.lock', 'w') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        subprocess.run('cp %s %s/.state.tmp && mv %s/.state.tmp %s/state.jsonl' % (STATE, SDIR, SDIR, SDIR), shell=True, check=True)


def restore():
    """a fresh container: take state and chart sources from $SAVE (batches in time order)"""
    with open(RUN + '/save.lock', 'w') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        if not SAVE or os.path.exists(STATE) or not os.path.exists(SDIR + '/state.jsonl'): return
        for g in sorted(glob.glob(SDIR + '/charts_*.tgz')):
            subprocess.run(['tar', 'xzf', g, '-C', ATLAS], check=True)
        subprocess.run(['cp', SDIR + '/state.jsonl', STATE], check=True)


restore()
st = state()
# piece 0: prep
tab = '%s/%sTab.lean' % (LDIR, NAME)
if not [r for r in st.get(('prep', NAME), []) if r.get('ok') and r.get('dsha') == DSHA and r.get('tab_sha') == sha(tab)]:
    rc, wall, peak, out = measured(['bash', KIT + '/prep_file.sh', N, m], KIT)
    log(step='prep', cid=NAME, ok=rc == 0, dsha=DSHA, tab_sha=sha(tab), wall=wall, peakMB=peak, out=out[-300:])
    if rc: sys.exit('prep failed')

if SELFSPLIT:
    bad = []
    for p in SPLITP:
        # topleaf needs a leaf left in the top stub, so its stub pieces are small
        more = ['--cut', '40', '--part-bytes', '60000', '--cut2', '1' if p == 'topleaf' else '20', '--cut2-min', '20']
        path, info = gen('t011', '0,0,0', '', 'c00', plant=p, tag=p or 'clean', more=more)
        if p.endswith('topleaf') and info.get('plant_at') != 'top' or p == 'pcleaf' and not info.get('plant_at'):
            sys.exit('SELFTEST-SPLIT FAIL: plant %s was not placed (%s)' % (p, info.get('plant_at')))
        np = len(parts(path))
        rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
        log(step='plant-split', cid='t011_c00_' + (p or 'clean'), red=rc != 0, gen=info.get('status'), parts=np, wall=wall,
            peakMB=peak, plant_at=info.get('plant_at'), err=[l for l in out.split('\n') if 'error' in l][:2])
        if info.get('status') != 'OK' or np < 3 or (rc == 0) != (p == '') or p and not lean_err(out): bad.append(p or 'clean')
        clear(path)
    if bad: sys.exit('SELFTEST-SPLIT FAIL: %s' % bad)
    print('SELFTEST-SPLIT OK: %s' % ', '.join(p + ' red' if p else 'clean builds' for p in SPLITP))
    sys.exit(0)

if SELF:
    bad = []
    # a file with ceilings: two more plants, and a chart whose tree uses the ceilings
    sel = ('t111', '0,1,1', '', 'c06') if CEIL else ('t000', '1,1,1', '', 'c25')
    PL = SELFP or ('leaf', 'field', 'gram') + (('ceil', 'con') if CEIL else ())
    for p in PL:
        path, info = gen(*sel, plant=p)
        rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
        log(step='plant', cid='%s_%s_%s' % (sel[0], sel[3], p), red=rc != 0, gen=info.get('status'), wall=wall, peakMB=peak,
            err=[l for l in out.split('\n') if 'error' in l][:1])
        # a plant that was not generated, or whose build was killed for memory or failed without a Lean error, tests nothing
        if rc == 0 or info.get('status') != 'OK' or not lean_err(out): bad.append(p)
        clear(path)
    sys.exit('SELFTEST FAIL: plants green or not generated: %s' % bad) if bad else print('SELFTEST OK: %d/%d plants red (%s)' % (len(PL), len(PL), ', '.join(PL)))
    sys.exit(0)

nb = 0
for t in TYPES.split(','):
    for cid, F, J in canon(t):
        key = '%s_%s' % (t, cid); path = '%s/%s_%s.lean' % (CDIR, t.upper(), cid)
        if ONLY and key not in ONLY: continue
        # workers of one file share its charts: one lock per chart (freed when its worker dies), state read afresh under it
        lk = open('%s/lock_%s' % (RUN, key), 'w')
        try: fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError: continue
        st = state()
        if [r for r in st.get(('build', key), []) if r.get('ok') and r.get('sha') == csha(path) and r.get('dsha') == DSHA
                and r.get('esha') == ESHA]:
            continue
        if LIMIT is not None and nb >= LIMIT:
            break
        ooms = [r for r in st.get(('build', key), []) if r.get('oom') and r.get('gsha') == GSHA[:16]]
        if ooms and not RETRY_OOM: continue
        # B ladder 32 -> 48 -> 64: a B is skipped once its gen FAILed or its build was red (recorded in state)
        # a gen that ended in an error (killed, or its Lean probe timed out: PROBE_TIMEOUT, seconds) is tried again by the next run
        # a FAILed gen counts only at the same box cap (LADDER_MAXBOX raised -> the B is tried again)
        # a search that stops at depth 40 with boxes left closed at 60 once (N22 m9 t001_c32): after all B, all B again at 60
        tried = {(r.get('B'), r.get('depth', 40)) for r in st.get(('gen', key), []) if r.get('status') not in ('OK', 'ERROR')
                 and r.get('maxbox', '20000') == MAXB and r.get('gsha') == GSHA[:16]} | \
                {(r.get('B'), r.get('depth', 40)) for r in st.get(('build', key), []) if not r.get('ok') and not r.get('oom')
                  and r.get('gsha') == GSHA[:16]}
        pend = [r for r in st.get(('gen', key), []) if r.get('sha') and r.get('sha') == csha(path)]
        # killed at 11 GB or more before: as one module it needs about the whole container, so go to the split at once
        big = RETRY_OOM and any((r.get('peakMB') or 0) >= 11000 for r in ooms)
        for DP, B in [(d, b) for d in (40, 60) for b in BS]:
            if (B, DP) in tried: continue
            if big: info = dict(status='OK')
            elif pend and (pend[-1].get('B'), pend[-1].get('depth', 40)) == (B, DP) and pend[-1].get('gsha') == GSHA[:16]:
                info = dict(status='OK')                       # generated before a restart, not yet built
            else:
                path, info = gen(t, F, J, cid, B=B, more=['--depth', str(DP)])
                log(step='gen', cid=key, B=B, depth=DP, maxbox=MAXB, gsha=GSHA[:16], status=info.get('status'), wall=info['wall'], mode=info.get('mode'),
                    shape=info.get('shape'), tree=info.get('tree'), parts=info.get('parts', 0), sha=csha(path) if info.get('status') == 'OK' else None,
                    err=info.get('err'))
            if 'probe failed rc=124' in (info.get('err') or ''): break       # the probe is the same at every B
            if info.get('status') != 'OK': continue
            if big: rc, oom = 1, True
            else:
                rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
                oom = rc != 0 and ('code 137' in out or not lean_err(out))      # no Lean error: lake itself was killed
                log(step='build', cid=key, B=B, depth=DP, ok=rc == 0, oom=oom, gsha=GSHA[:16], sha=csha(path), dsha=DSHA, esha=ESHA, wall=wall, peakMB=peak,
                    err=[l for l in out.split('\n') if 'error' in l][:2])
            if oom and RETRY_OOM:
                # out of memory with nothing beside it: the box search goes to small part modules, and the checks before the
                # last one to a base module <chart>_b0, and the last one to modules <chart>_d<i>, one per subtree; one more try
                # nodes per _d module: 40 suits the big grids (a small tree of heavy boxes); a big one has light boxes, so at most about 25-50 modules
                gens = [r for r in state().get(('gen', key), []) if (r.get('tree') or {}).get('top')]
                sn = max(40, gens[-1]['tree']['top'] // 25) if gens else 40
                # (only the pieces layout can be split so; small grids are otherwise written in the mono layout)
                path, info = gen(t, F, J, cid, B=B, more=['--depth', str(DP), '--mode', 'pieces', '--cut', '100', '--part-bytes', '300000', '--split-base', '1',
                                                                   '--split-nodes', str(sn)])
                log(step='gen', cid=key, B=B, depth=DP, maxbox=MAXB, gsha=GSHA[:16], status=info.get('status'), wall=info['wall'], mode=info.get('mode'),
                    shape=info.get('shape'), tree=info.get('tree'), parts=info.get('parts', 0), sha=csha(path) if info.get('status') == 'OK' else None,
                    err=info.get('err'), split_base=True)
                if info.get('status') != 'OK': continue
                rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
                oom = rc != 0 and ('code 137' in out or not lean_err(out))
                log(step='build', cid=key, B=B, depth=DP, ok=rc == 0, oom=oom, gsha=GSHA[:16], sha=csha(path), dsha=DSHA, esha=ESHA, wall=wall, peakMB=peak,
                    err=[l for l in out.split('\n') if 'error' in l][:2], split_base=True)
            if rc == 0: NEW.append(path)
            if rc == 0 or oom: break
        nb += 1
        save()
save(force=True)
checkpoint()
st = state()
allc = ['%s_%s' % (t, c) for t in TYPES.split(',') for c, _, _ in canon(t)]
okc = [k for k in allc if [r for r in st.get(('build', k), []) if r.get('ok') and r.get('dsha') == DSHA and r.get('esha') == ESHA
                           and r.get('sha') == csha('%s/%s_%s.lean' % (CDIR, k[:4].upper(), k[5:]))]]
log(step='summary', cid=NAME, charts=len(allc), built_ok=len(okc), missing=[k for k in allc if k not in okc])
save()
