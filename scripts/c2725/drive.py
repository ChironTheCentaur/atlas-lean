"""Restart-proof driver for the c2725 triple charts.

usage: drive.py ROOT [--only CID,...] [--gen-args '...']
ROOT = /mnt/project-files/board-1215-sidework/BB7-T2a/triples/c2725 (survives container restarts).
For each of the 189 charts (triple types of 27-25 with 3 marks; F in {0,h,free}^3; J with |J| = #free):
  skip if ROOT/done/<Cid> exists;
  dump the chart's pieces from Lean (Dump2725.lean, DUMP_ONLY) into /home/user/w/dumps/ (cheap, local);
  generate into ROOT/gen/<Cid>/ unless its plan.json is there (status OK) -- the NEXT chart is
  generated in the background while the current one builds;
  build its modules one at a time (build_chart.sh; one heavy Lean process; < 1 h per chart);
  on success write ROOT/done/<Cid> (build.tsv + sha256 of every module); on failure ROOT/fail/<Cid>.
A file ROOT/PAUSE stops the loop between charts. Restart = run drive.sh again; finished charts skip,
the chart in flight is redone (at most one chart of work lost, < 1 h).
Needs (container-local, rebuilt by setup.sh after a restart): atlas-lean checkout of this branch with
Data.F27_25 + TripleEx + Triples.C2725.Common built, the deposit under /home/user/src/data, venv d4env."""
import sys, os, json, subprocess, hashlib, argparse, shutil
from itertools import product, combinations

ap = argparse.ArgumentParser()
ap.add_argument('root')
ap.add_argument('--only', default='')
ap.add_argument('--gen-args', default='--bind direct')
ap.add_argument('--types', default='0,0,0;0,0,1;0,1,1')
a = ap.parse_args()
R = a.root
T = os.path.join(R, 'tools')
H = os.environ.get('C2725_HOME', '/home/user')
PY = H + '/d4env/bin/python'
MK = H + '/src/data/sphere-packing-dimension-4-data/checker/marked'
FILE = H + '/src/data/sphere-packing-dimension-4-data/certificates/pairs/27-25/two_class.json'
A = os.environ.get('C2725_A', H + '/atlas-lean')
DD = H + '/w/dumps'
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
for d in ('gen', 'done', 'fail', 'logs'):
    os.makedirs(os.path.join(R, d), exist_ok=True)
os.makedirs(DD, exist_ok=True)


def charts():
    for ts in a.types.split(';'):
        for F in product('0h-', repeat=3):
            k = F.count('-')
            for J in combinations(range(3), k):
                fs = ''.join(F)
                cid = 'T%s_%s_j%s' % (ts.replace(',', ''), fs.replace('-', 'm'), ''.join(map(str, J)) or 'n')
                yield ts, fs + ':' + ','.join(map(str, J)), cid


def log(msg):
    with open(os.path.join(R, 'logs', 'driver.log'), 'a') as f:
        f.write(msg + '\n')
    print(msg, flush=True)


def gen_cmd(ts, fj, CID):
    dump = os.path.join(DD, CID + '.tsv')
    if not os.path.exists(dump):
        r = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join(T, 'Dump2725.lean')], cwd=A,
                           env=dict(ENV, DUMP_OUT=dump + '.part', DUMP_ONLY=CID), capture_output=True, text=True)
        if r.returncode != 0:
            return None, r.stdout + r.stderr
        os.rename(dump + '.part', dump)
    return [PY, os.path.join(T, 'gen_c2725.py'), MK, FILE, ts, '--dump', dump] + a.gen_args.split() + \
        ['--', fj, os.path.join(R, 'gen')], None


def generated(CID):
    pj = os.path.join(R, 'gen', CID, 'plan.json')
    return os.path.exists(pj) and json.load(open(pj)).get('status') == 'OK'


def start_gen(c):
    ts, fj, CID = c
    if generated(CID):
        return None
    cmd, err = gen_cmd(ts, fj, CID)
    if cmd is None:
        log('DUMPFAIL %s' % CID); open(os.path.join(R, 'fail', CID), 'w').write(err[-4000:]); return None
    lf = open(os.path.join(R, 'logs', 'gen_%s.log' % CID), 'w')
    return subprocess.Popen(cmd, stdout=lf, stderr=subprocess.STDOUT)


only = set(a.only.split(',')) if a.only else None
todo = [c for c in charts() if (only is None or c[2] in only) and not os.path.exists(os.path.join(R, 'done', c[2]))]
log('driver start: %d charts to do' % len(todo))
pending = {}
for i, (ts, fj, CID) in enumerate(todo):
    if os.path.exists(os.path.join(R, 'PAUSE')):
        log('PAUSE found, stopping'); break
    p = pending.pop(CID, None) or start_gen((ts, fj, CID))
    if p is not None:
        p.wait()
    if not generated(CID):
        log('GENFAIL %s' % CID)
        open(os.path.join(R, 'fail', CID), 'w').write(open(os.path.join(R, 'logs', 'gen_%s.log' % CID)).read()[-4000:])
        continue
    if i + 1 < len(todo):                       # generate the next chart while this one builds
        nxt = todo[i + 1]
        q = start_gen(nxt)
        if q is not None:
            pending[nxt[2]] = q
    G = os.path.join(R, 'gen', CID)
    r = subprocess.run(['bash', os.path.join(T, 'build_chart.sh'), G], capture_output=True, text=True)
    open(os.path.join(R, 'logs', 'build_%s.log' % CID), 'w').write(r.stdout + r.stderr)
    if r.returncode != 0:
        log('BUILDFAIL %s' % CID)
        open(os.path.join(R, 'fail', CID), 'w').write(r.stdout[-4000:] + r.stderr[-4000:]); continue
    shas = ['%s  %s' % (hashlib.sha256(open(os.path.join(G, f), 'rb').read()).hexdigest(), f)
            for f in sorted(os.listdir(G)) if f.endswith('.lean')]
    open(os.path.join(R, 'done', CID), 'w').write(open(os.path.join(G, 'build.tsv')).read() + '\n'.join(shas) + '\n')
    # keep the project folder small (file-count cap): one tarball per finished chart, then drop gen/<Cid>
    subprocess.run(['tar', 'czf', os.path.join(R, 'done', CID + '.tgz'), '-C', os.path.join(R, 'gen'), CID], check=True)
    shutil.rmtree(G)
    log('DONE %s' % CID)
    GIT = os.environ.get('C2725_GIT')        # optional: publish each finished chart to a results branch
    if GIT:
        dst = os.path.join(GIT, 'c2725-results')
        os.makedirs(dst, exist_ok=True)
        for f in (CID, CID + '.tgz'):
            shutil.copy(os.path.join(R, 'done', f), dst)
        subprocess.run('git add c2725-results && git commit -qm "c2725: chart %s done" && '
                       '(for i in 1 2 3 4; do git push -q origin HEAD && break; sleep $((i*15)); done)' % CID,
                       shell=True, cwd=GIT)
for q in pending.values():
    q.wait()
log('driver end')
