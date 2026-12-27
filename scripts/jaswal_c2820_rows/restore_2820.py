#!/usr/bin/env python3
"""Restore (and optionally rebuild) the 28-20 root(b) cut cells of the ledger into an atlas-lean checkout.

usage: restore_2820.py LEDGER_DIR BATCH_DIR [--build] [--shard K/N] [--only FILE] [--type TYPE] [--out DIR] [--pack DIR] [--skip FILE] [--list FILE]
  LEDGER_DIR/*.jsonl : one JSON record per finished cell (file, type, cid, build, sha, batch), as ledger.py writes them.
  BATCH_DIR/<batch>  : the batch tars the records name (fetched from the jaswal-sp4-data branches by MOVED.txt blob id).
Per cell, in (file, type, cid) order: take mods/<cid>.tgz (legacy batches) or <file>__<type>__<cid>.tgz (ledger.py
batches) out of its batch tar, check that its file names equal the
record's sha keys and every sha256 matches, write the sources under RootB/Cells/<file>/. Then the top module
K<cid[1:]> must be up to date for `lake build --no-build`; with --build a cell that is not is built first, its recorded
modules in recorded order, in groups whose recorded peaks sum to at most BUDGET_MB (default 10500; retry one module
at a time after an exit-137 kill). --shard K/N takes every N-th record from the K-th (helpers split the work).
Prints one line per cell (OK / STALE / SHA / NOBATCH / FAIL <module>), a census line, and exits 1 unless all OK.
--out DIR: before the up-to-date check, extract DIR/<file>/<type>/<cid>.tgz (build outputs a helper packed) if present.
--pack DIR: for every OK cell write DIR/<file>/<type>/<cid>.tgz, the lib/lean and ir files (never setup.json) of
exactly the record's modules; its member count is checked, and a cell with an output missing is a FAIL.
--list FILE: only the cells listed, lines '<file> <type> <cid>' (a helper's share, from plan_2820.py).
--skip FILE: lines '<file> <type> <cid>' left to another machine (reported SKIP, not counted as a failure).
A duplicate (file, type, cid) in the ledger is an error. Env ATL (checkout, default cwd).
"""
import glob, hashlib, io, json, os, re, subprocess, sys, tarfile, time
LED, BAT = sys.argv[1], sys.argv[2]
args = sys.argv[3:]
BUILD = '--build' in args
K, N = map(int, args[args.index('--shard') + 1].split('/')) if '--shard' in args else (0, 1)
ONLY = args[args.index('--only') + 1] if '--only' in args else None
TYP = args[args.index('--type') + 1] if '--type' in args else None
OUT = args[args.index('--out') + 1] if '--out' in args else None
PACK = args[args.index('--pack') + 1] if '--pack' in args else None
SKIP = set(tuple(l.split()[:3]) for l in open(args[args.index('--skip') + 1]) if l.strip()) if '--skip' in args else set()
A = os.environ.get('ATL', os.getcwd())
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells'
BUDGET = int(os.environ.get('BUDGET_MB', '10500'))
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
lake = lambda *a: subprocess.run(['lake', 'build', *a], cwd=A, env=env, capture_output=True, text=True)
recs = {}
for fn in sorted(glob.glob(LED + '/*.jsonl')):
    for line in open(fn):
        if not line.strip(): continue
        r = json.loads(line); key = (r['file'], r['type'], r['cid'])
        assert key not in recs, 'duplicate ledger record %s' % (key,)
        assert re.fullmatch(r'F28_20_m[678]', r['file']) and re.fullmatch(r'T\d{3}_[0hm]{3}_j(n|\d+)_c\d+', r['cid'])
        recs[key] = r
LIST = [tuple(l.split()[:3]) for l in open(args[args.index('--list') + 1]) if l.strip()] if '--list' in args else None
assert LIST is None or (len(set(LIST)) == len(LIST) and set(LIST) <= set(recs)), 'list names cells not in the ledger'
keys = [k for k in (LIST if LIST is not None else sorted(recs)) if (not ONLY or k[0] == ONLY) and (not TYP or k[1] == TYP)][K::N]
res = {}
tars = {}
def member(batch, name):
    p = os.path.join(BAT, batch)
    if not os.path.exists(p): return None
    if batch not in tars: tars[batch] = tarfile.open(p)
    try: return tars[batch].extractfile(name).read()
    except KeyError: return None
for key in keys:
    if key in SKIP: res[key] = 'SKIP'; print(key[0], key[2], 'SKIP', flush=True); continue
    F, T, cid = key; r = recs[key]; base = 'K' + cid[1:]; top = '%s.%s.%s' % (B, F, base)
    # two batch layouts exist: legacy tars hold mods/<cid>.tgz, ledger.py batches hold <file>__<type>__<cid>.tgz
    blob = member(r['batch'], 'mods/%s.tgz' % cid)
    if blob is None: blob = member(r['batch'], '%s__%s__%s.tgz' % (F, T, cid))
    if blob is None: res[key] = 'NOBATCH'; print(F, cid, 'NOBATCH', flush=True); continue
    with tarfile.open(fileobj=io.BytesIO(blob)) as tf:
        data = {}
        for m in tf.getmembers():
            if not m.isfile(): continue
            n = os.path.basename(m.name)
            assert n.endswith('.lean') and '/' not in n and n.startswith(base), (cid, m.name)
            data[n] = tf.extractfile(m).read()
    if set(data) != set(r['sha']) or any(hashlib.sha256(v).hexdigest() != r['sha'][n] for n, v in data.items()):
        res[key] = 'SHA'; print(F, cid, 'SHA', flush=True); continue
    D = '%s/%s/%s' % (A, B.replace('.', '/'), F)
    for n, v in data.items():
        p = '%s/%s' % (D, n)
        if not (os.path.exists(p) and open(p, 'rb').read() == v): open(p, 'wb').write(v)
    if OUT and os.path.exists('%s/%s/%s/%s.tgz' % (OUT, F, T, cid)):
        with tarfile.open('%s/%s/%s/%s.tgz' % (OUT, F, T, cid)) as tf:
            for m in tf.getmembers():
                assert m.isfile() and not m.name.startswith('/') and '..' not in m.name.split('/') \
                    and m.name.startswith(('.lake/build/lib/lean/', '.lake/build/ir/')) \
                    and os.path.basename(m.name).startswith(base) and not m.name.endswith('.setup.json'), m.name
            tf.extractall(A)
    rr = lake(top, '--no-build')
    if rr.returncode != 0 and BUILD:
        groups, cur, cs, ck = [], [], 0, None
        # kind = first letter of the part after the cell's base name (D, P.., T.., Q..; '' = the top module); lake
        # orders dependencies inside a group itself, the grouping only bounds memory
        kind = lambda m: (m.split('.')[-1][len(base):].lstrip('_') or ' ')[0]
        for line in r['build']:
            mod = line.split()[0]
            if not mod.startswith(B + '.' + F + '.' + base): continue
            pk = int(re.search(r'peak=(\d+)', line).group(1)) if 'peak=' in line else BUDGET
            k = kind(mod)
            if cur and (k != ck or cs + pk > BUDGET): groups.append(cur); cur, cs = [], 0
            if mod not in cur: cur.append(mod); cs += pk; ck = k
        if cur: groups.append(cur)
        for grp in groups:
            for tr in range(4):
                rr = lake(*grp)
                if rr.returncode == 0 or 'code 137' not in rr.stdout + rr.stderr: break
                print(F, cid, 'RETRY 137', grp[0], len(grp), flush=True); time.sleep(60 * (tr + 1))
                if len(grp) > 1:
                    for m1 in grp:
                        rr = lake(m1)
                        if rr.returncode != 0: break
                    if rr.returncode == 0: break
            if rr.returncode != 0:
                res[key] = 'FAIL ' + grp[0]; print(F, cid, 'FAIL', grp[0], rr.stdout[-600:], flush=True); break
        else:
            rr = lake(top, '--no-build')
    if key not in res:
        res[key] = 'OK' if rr.returncode == 0 else 'STALE'
        if res[key] == 'OK' and PACK:
            mods = [n[:-5] for n in r['sha']]; rel = []
            for sub in ('lib/lean', 'ir'):
                d = '.lake/build/%s/%s/%s' % (sub, B.replace('.', '/'), F)
                for m in mods:
                    rel += sorted(d + '/' + x for x in os.listdir(A + '/' + d)
                                  if x.split('.')[0] == m and not x.endswith('.setup.json'))
            no = sum(x.endswith('.olean') for x in rel); nc = sum(x.endswith('.c') for x in rel)
            if no != len(mods) or nc != len(mods):
                res[key] = 'FAIL pack olean=%d c=%d mods=%d' % (no, nc, len(mods))
            else:
                os.makedirs('%s/%s/%s' % (PACK, F, T), exist_ok=True); tp = '%s/%s/%s/%s.tgz' % (PACK, F, T, cid)
                with tarfile.open(tp + '.part', 'w:gz') as tf:
                    for x in rel: tf.add(A + '/' + x, arcname=x)
                with tarfile.open(tp + '.part') as tf: assert len(tf.getmembers()) == len(rel)
                os.replace(tp + '.part', tp)
        print(F, cid, res[key], flush=True)
from collections import Counter
c = Counter(v.split()[0] for v in res.values())
print('CENSUS records', len(recs), 'this shard', len(keys), dict(c))
sys.exit(0 if c.get('OK', 0) + c.get('SKIP', 0) == len(keys) else 1)
