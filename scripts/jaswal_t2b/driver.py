#!/usr/bin/env python3
"""Restart-proof driver: all canonical charts + dispatch of one T2b file.

usage: driver.py MOD [types...]     (types default t000 t001 t011)

State (append-only JSONL) lives in the project folder, so a restart skips charts that were already
generated and built *on the same bytes* (sha256 of the module). One generator and one build run
concurrently. Each chart is one piece of work well under an hour.
Built modules are checkpointed to a per-file tarball in the project folder after every 10 charts.
"""
import hashlib, json, os, queue, subprocess, sys, threading, time

M = sys.argv[1]
def file_types(m):
    import re
    src = open('%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2b/Data/%s.lean' % (
        os.environ.get('ATLAS', '/home/user/atlas-lean'), m)).read()
    blk = src[src.index('  ts := ['):]
    blk = blk[:blk.index(']')]
    return ['t' + ''.join(x) for x in re.findall(r'\(\((\d) : Fin \d\), \((\d) : Fin \d\), \((\d) : Fin \d\)\)', blk)]


TYPES = sys.argv[2:] or file_types(sys.argv[1])
ATLAS = os.environ.get('ATLAS', '/home/user/atlas-lean')
WORK = os.environ.get('WORK', '/home/user/work')
GEN = '/mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators'
RUN = os.environ.get('RUNS', '/mnt/project-files/board-1215-sidework/JASWAL-FINISH/runs') + '/' + M
os.makedirs(RUN, exist_ok=True)
STATE = RUN + '/state.jsonl'
PKG = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.%s' % M
DIR = ATLAS + '/' + PKG.replace('.', '/')
lock = threading.Lock()


def log(**kw):
    kw['ts'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    with lock:
        with open(STATE, 'a') as f:
            f.write(json.dumps(kw) + '\n')
    print(json.dumps(kw), flush=True)


def state():
    st = {}
    if os.path.exists(STATE):
        for l in open(STATE):
            try:
                r = json.loads(l)
            except Exception:
                continue
            st.setdefault((r.get('step'), r.get('cid')), []).append(r)
    return st


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


def canon(t):
    out = subprocess.run(['python3', GEN + '/gen_dispatch.py', 'list', t], capture_output=True, text=True).stdout
    return [l.split(' ') for l in out.strip().split('\n')]


def build(mod):
    s = time.time()
    p = subprocess.Popen(['bash', WORK + '/bmod.sh', mod], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = p.communicate()[0]
    rc = p.returncode
    # bmod.sh prints "<mod> rc=R Ns peakMB=P"
    last = out.strip().split('\n')[-1]
    ok = ' rc=0 ' in last
    return ok, last, round(time.time() - s)


bq = queue.Queue()
n_built = [0]


def builder():
    while True:
        item = bq.get()
        if item is None:
            return
        key, mod, path = item
        h = sha(path)
        ok, last, wall = build(mod)
        log(step='build', cid=key, ok=ok, sha=h, wall=wall, out=last)
        n_built[0] += 1
        if n_built[0] % 10 == 0:
            checkpoint()


def checkpoint():
    with lock:
        subprocess.run('cd %s && tar czf %s/modules.tgz.tmp %s && mv %s/modules.tgz.tmp %s/modules.tgz' % (
            ATLAS, RUN, PKG.replace('.', '/'), RUN, RUN), shell=True)


th = threading.Thread(target=builder, daemon=True)
th.start()
st = state()
for t in TYPES:
    T = t.upper()
    for cid, F, J in canon(t):
        key = '%s_%s' % (t, cid)
        path = '%s/%s_%s.lean' % (DIR, T, cid)
        done = [r for r in st.get(('build', key), []) if r.get('ok') and r.get('sha') == sha(path)]
        if done:
            continue
        gfail = [r for r in st.get(('gen', key), []) if r.get('status') == 'FAIL']
        if gfail:
            continue
        if not os.path.exists(path) or not [r for r in st.get(('gen', key), []) if r.get('sha') == sha(path)]:
            s0 = time.time()
            for B, mb in ((32, 10000), (40, 30000), (48, 60000)):
                env = dict(os.environ, GENARGS='--B %d --max-boxes %d' % (B, mb))
                r = subprocess.run(['bash', WORK + '/gen_chart.sh', M, t, F, J or '', cid],
                                   capture_output=True, text=True, env=env)
                last = (r.stdout.strip().split('\n') or [''])[-1]
                try:
                    info = json.loads(last)
                except Exception:
                    info = dict(status='ERROR', err=(r.stdout + r.stderr)[-1500:])
                if info.get('status') != 'FAIL':
                    break
                # a box that is clearly negative (not a near-zero rounding miss) fails at every B: stop
                fl = (info.get('tree') or {}).get('fails') or []
                deep = [f for f in fl if f.get('depth', 0) >= 40]   # boxes the search split to full depth
                if deep and min(f.get('minx', 0) for f in deep) < -1000:
                    info['note'] = 'negative box (min x %d at depth 40, B=%d): not retried' % (min(f.get('minx', 0) for f in deep), B)
                    break
            info['wall'] = round(time.time() - s0)
            info['sha'] = sha(path) if info.get('status') == 'OK' else None
            log(step='gen', cid=key, **{k: v for k, v in info.items() if k not in ('cid',)})
            if info.get('status') != 'OK':
                continue
        bq.put((key, '%s.%s_%s' % (PKG, T, cid), path))
bq.put(None)
th.join()
checkpoint()
log(step='done', cid='all')
