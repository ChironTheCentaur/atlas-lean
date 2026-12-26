#!/usr/bin/env python3
"""Rebuild finished cells from their recorded sources only (no box search), when their build outputs are lost.

usage: rebuild_cells.py FILE(le|ge) STATE_DIR      STATE_DIR holds <T>/<cid>.done and <T>/mods/<cid>.tgz
Per cell (skipped if its top module is already up to date): write the sources after checking every sha256 against the
record (name sets equal), build the recorded modules one at a time in the recorded order, then the top module must be
up to date for `lake build --no-build`. Copies .done + mods into /home/user/w/state/cells-v2/<F>/<T>/ for OK cells.
Prints OK / FAIL <module> / SHA per cell and a summary; exit 1 unless all OK. Restart-safe (finished cells skip).
"""
import glob, hashlib, json, os, re, shutil, subprocess, sys, tarfile, time
F, ST = sys.argv[1:3]
A = os.environ.get('ATL', '/home/user/atlas-lean')
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_' + F
DIR = A + '/' + B.replace('.', '/')
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
lake = lambda *a: subprocess.run(['lake', 'build', *a], cwd=A, env=env, capture_output=True, text=True)
res = {}
for d in sorted(glob.glob(ST + '/*/*.done')):
    T = os.path.basename(os.path.dirname(d)); cid = os.path.basename(d)[:-5]; base = 'K' + cid[1:]
    rec = json.load(open(d)); top = '%s.%s' % (B, base)
    with tarfile.open('%s/%s/mods/%s.tgz' % (ST, T, cid)) as tf:
        data = {os.path.basename(m.name): tf.extractfile(m).read() for m in tf.getmembers() if m.isfile()}
    if set(data) != set(rec['sha']) or any(hashlib.sha256(v).hexdigest() != rec['sha'][n] for n, v in data.items()):
        res[cid] = 'SHA'; print(cid, 'SHA', flush=True); continue
    for n, v in data.items():
        p = '%s/%s' % (DIR, n)
        if not (os.path.exists(p) and open(p, 'rb').read() == v): open(p, 'wb').write(v)
    ip = '/home/user/w/irpack/%s_%s.tgz' % (F, base)  # pack_ir.sh moved the .c of finished cells here
    if os.path.exists(ip): subprocess.run(['tar', 'xzf', ip, '-C', '/'], check=True)
    r = lake(top, '--no-build')
    if r.returncode != 0:
        # modules of one kind (D / P / T / Q / top) are independent: build them in groups whose RECORDED peaks sum to
        # <= BUDGET MB in one lake call (lake runs a group in parallel); fewer lake calls, same order of kinds
        BUDGET = int(os.environ.get('BUDGET_MB', '10500'))
        kind = lambda m: (re.match(r'([A-Z])', m.split('_')[-1]).group(1) if m.split('.')[-1].count('_') > 3 else 'top')
        groups, cur, cs, ck = [], [], 0, None
        for line in rec['build']:
            mod = line.split()[0]; pk = int(re.search(r'peak=(\d+)', line).group(1)) if 'peak=' in line else BUDGET
            k = kind(mod)
            if cur and (k != ck or cs + pk > BUDGET): groups.append(cur); cur, cs = [], 0
            cur.append(mod); cs += pk; ck = k
        if cur: groups.append(cur)
        for grp in groups:
            for tr in range(4):  # exit 137 = the kernel killed it for memory: wait, then retry the group one module at a time
                r = lake(*grp)
                if r.returncode == 0 or 'code 137' not in r.stdout + r.stderr: break
                print(cid, 'RETRY 137', grp[0], len(grp), flush=True); time.sleep(60 * (tr + 1))
                if len(grp) > 1:
                    for m1 in grp:
                        r = lake(m1)
                        if r.returncode != 0: break
                    if r.returncode == 0: break
            if r.returncode != 0:
                res[cid] = 'FAIL ' + grp[0]; print(cid, 'FAIL', grp, r.stdout[-800:], flush=True); break
        else:
            r = lake(top, '--no-build')
    if cid not in res:
        res[cid] = 'OK' if r.returncode == 0 else 'STALE'; print(cid, res[cid], flush=True)
    if res[cid] == 'OK':
        dst = '/home/user/w/state/cells-v2/%s/%s' % (F, T); os.makedirs(dst + '/mods', exist_ok=True)
        shutil.copy(d, dst); shutil.copy('%s/%s/mods/%s.tgz' % (ST, T, cid), dst + '/mods')
from collections import Counter
print('SUMMARY', dict(Counter(v.split()[0] for v in res.values())))
sys.exit(0 if res and all(v == 'OK' for v in res.values()) else 1)
