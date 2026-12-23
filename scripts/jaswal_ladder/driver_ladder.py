#!/usr/bin/env python3
"""Restart-proof driver for the Jaswal ladder box files (N21 m8, m9): every canonical triple chart.

usage: driver_ladder.py N m [--types t000,t001,t011,t111] [--limit K] [--selftest]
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
The chart's last theorem (the ChartOK glue, which needs the ladder statement System) is stripped:
every decide +kernel check of the chart stays; the glue is a term with no decide.
t111 has the same S3 symmetry as t000, so it uses t000's canonical list.
--selftest: three planted defects (leaf, field, gram) on chart t000 c25 must each FAIL to build.
"""
import hashlib, json, os, subprocess, sys, time

A = sys.argv[1:]
N, m = A[0], A[1]
TYPES = 't000,t001,t011,t111'
LIMIT = None
if '--types' in A: TYPES = A[A.index('--types') + 1]
if '--limit' in A: LIMIT = int(A[A.index('--limit') + 1])
SELF = '--selftest' in A
E = os.environ
ATLAS, DEP, GEN, RUNS, KIT = E['ATLAS'], E['DEP'], E['GEN'], E['RUNS'], E['KIT']
NAME = 'F%s_%s' % (N, m)
REL = 'ladders/N%s/m%s.json' % (N, m)
LPKG = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder'
LDIR = ATLAS + '/' + LPKG.replace('.', '/')
CDIR = '%s/%s' % (LDIR, NAME)
RUN = '%s/%s' % (RUNS, NAME)
os.makedirs(RUN, exist_ok=True); os.makedirs(CDIR, exist_ok=True)
STATE = RUN + '/state.jsonl'
BS = (32, 48, 64)
MAXB = E.get('LADDER_MAXBOX', '20000')   # box cap of the tree search for B > 32


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


DSHA = sha('%s/certificates/%s' % (DEP, REL))
# Files with fields beyond the base form whose extras change only the pair rows (N22 m6-9: squares,
# upper_cos, discount; N23 m5-8: also mass, spread) get triples-only Data (gen_data.py --triples-only;
# check_triple_rows.py shows their triple rows are the base form's). Any other extra field is refused.
BASE = {'b', 'deg', 'edge', 'flow', 'h', 'marg', 'mean', 'n', 'pair', 'root', 'units', 'upper', 'w'}
PAIRONLY = {'squares', 'upper_cos', 'discount', 'mass', 'spread'}
_keys = set(json.load(open('%s/certificates/%s' % (DEP, REL))))
assert BASE <= _keys and _keys <= BASE | PAIRONLY, 'fields %s: not base form + pair-only extras' % sorted(_keys - BASE)
PREPX = ['--triples-only'] if _keys - BASE else []
GSHA = sha(GEN + '/gen_chart_fex.py')


def log(**kw):
    kw['ts'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    with open(STATE, 'a') as f:
        f.write(json.dumps(kw) + '\n'); f.flush(); os.fsync(f.fileno())
    print(json.dumps(kw), flush=True)


def state():
    st = {}
    if os.path.exists(STATE):
        for l in open(STATE):
            try: r = json.loads(l)
            except Exception: continue          # a line torn by a restart is ignored
            st.setdefault((r.get('step'), r.get('cid')), []).append(r)
    return st


def measured(cmd, cwd):
    """run cmd; return (rc, wall s, peak RSS MB of the process tree, tail of output)"""
    s = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    peak = 0
    import threading
    out = []
    th = threading.Thread(target=lambda: out.append(p.stdout.read())); th.start()
    while p.poll() is None:
        tot = 0
        for pid in os.listdir('/proc'):
            if not pid.isdigit(): continue
            try:
                st = open('/proc/%s/stat' % pid).read().split()
                if 'lean' in open('/proc/%s/comm' % pid).read():
                    tot += int(open('/proc/%s/statm' % pid).read().split()[1]) * 4096 // 2 ** 20
            except Exception: pass
        peak = max(peak, tot); time.sleep(1)
    th.join()
    return p.returncode, round(time.time() - s), peak, (out[0] if out else '')[-3000:]


def strip_glue(path):
    s = open(path).read(); i = s.rfind('\ntheorem ')
    if i > 0:
        j = s.find('\nend ', i); s = s[:i] + '\n' + s[j:]
        open(path, 'w').write(s)


def gen(t, F, J, cid, plant='', B=32):
    T = t.upper(); suf = '_' + plant if plant else ''
    out = '%s/%s_%s%s.lean' % (CDIR, T, cid, suf)
    stats = '%s/gen_%s_%s%s.json' % (RUN, t, cid, suf)
    tt = t
    cmd = ['python3', '-I', GEN + '/gen_chart_fex.py', '--atlas', ATLAS,
           '--tab-import', '%s.%sTab' % (LPKG, NAME), '--tab-pkg', 'D4Packing.CasePairs.Ladder.' + NAME,
           '--data-ns', 'D4Packing.CasePairs.Ladder.' + NAME, '--open', 'D4Packing.CasePairs.Ladder',
           '--sys', 'SYS_NONE', '--deposit', REL, '--sha', DSHA, '--t', tt, '--F', F, '--J', J, '--cid', cid,
           '--out', out, '--ns', 'D4Packing.CasePairs.Ladder.%s.%s_%s%s' % (NAME, T, cid, suf),
           '--stats', stats, '--mode', 'auto', '--B', str(B), '--max-boxes', '4000' if B == 32 else MAXB,
           '--probe-cache', '%s/probe_%s_%s' % (RUN, t, cid)] + (['--plant', plant] if plant else [])
    s = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=RUN)
    try: info = json.load(open(stats))
    except Exception: info = dict(status='ERROR', err=(r.stdout + r.stderr)[-1500:])
    if info.get('status') == 'OK': strip_glue(out)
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
    subprocess.run('cd %s && tar czf %s/charts.tgz.tmp %s/*.lean -C %s state.jsonl && mv %s/charts.tgz.tmp %s/charts.tgz'
                   % (ATLAS, RUN, rel, RUN, RUN, RUN), shell=True)


st = state()
# piece 0: prep
tab = '%s/%sTab.lean' % (LDIR, NAME)
if not [r for r in st.get(('prep', NAME), []) if r.get('ok') and r.get('dsha') == DSHA and r.get('tab_sha') == sha(tab)]:
    rc, wall, peak, out = measured(['bash', KIT + '/prep_file.sh', N, m] + PREPX, KIT)
    log(step='prep', cid=NAME, ok=rc == 0, dsha=DSHA, tab_sha=sha(tab), wall=wall, peakMB=peak, out=out[-300:])
    if rc: sys.exit('prep failed')

if SELF:
    bad = []
    for p in ('leaf', 'field', 'gram'):
        path, info = gen('t000', '1,1,1', '', 'c25', plant=p)
        rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
        log(step='plant', cid='t000_c25_' + p, red=rc != 0, gen=info.get('status'), wall=wall, peakMB=peak,
            err=[l for l in out.split('\n') if 'error' in l][:1])
        if rc == 0: bad.append(p)
        os.remove(path)
    sys.exit('SELFTEST FAIL: plants built green: %s' % bad if bad else 0) if bad else print('SELFTEST OK: 3/3 plants red')
    sys.exit(0)

nb = 0
for t in TYPES.split(','):
    for cid, F, J in canon(t):
        key = '%s_%s' % (t, cid); path = '%s/%s_%s.lean' % (CDIR, t.upper(), cid)
        if [r for r in st.get(('build', key), []) if r.get('ok') and r.get('sha') == sha(path) and r.get('dsha') == DSHA]:
            continue
        if LIMIT is not None and nb >= LIMIT:
            break
        # B ladder 32 -> 48 -> 64: a B is skipped once its gen FAILed or its build was red (recorded in state)
        # a FAILed gen counts only at the same box cap (LADDER_MAXBOX raised -> the B is tried again)
        tried = {r.get('B') for r in st.get(('gen', key), []) if r.get('status') != 'OK'
                 and (r.get('B') == 32 or r.get('maxbox', '20000') == MAXB)} | \
                {r.get('B') for r in st.get(('build', key), []) if not r.get('ok')}
        pend = [r for r in st.get(('gen', key), []) if r.get('sha') and r.get('sha') == sha(path)]
        for B in BS:
            if B in tried: continue
            if pend and pend[-1].get('B') == B and pend[-1].get('gsha') == GSHA[:16]:
                info = dict(status='OK')                       # generated before a restart, not yet built
            else:
                path, info = gen(t, F, J, cid, B=B)
                log(step='gen', cid=key, B=B, maxbox=MAXB, gsha=GSHA[:16], status=info.get('status'), wall=info['wall'], mode=info.get('mode'),
                    shape=info.get('shape'), tree=info.get('tree'), sha=sha(path) if info.get('status') == 'OK' else None,
                    err=info.get('err'))
            if info.get('status') != 'OK': continue
            rc, wall, peak, out = measured(['lake', 'build', modname(path)], ATLAS)
            log(step='build', cid=key, B=B, ok=rc == 0, sha=sha(path), dsha=DSHA, wall=wall, peakMB=peak,
                err=[l for l in out.split('\n') if 'error' in l][:2])
            if rc == 0: break
        nb += 1
        if nb % 10 == 0: checkpoint()
checkpoint()
st = state()
allc = ['%s_%s' % (t, c) for t in TYPES.split(',') for c, _, _ in canon(t)]
okc = [k for k in allc if [r for r in st.get(('build', k), []) if r.get('ok') and r.get('dsha') == DSHA]]
log(step='summary', cid=NAME, charts=len(allc), built_ok=len(okc), missing=[k for k in allc if k not in okc])
