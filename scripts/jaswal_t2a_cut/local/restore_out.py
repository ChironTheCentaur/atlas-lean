#!/usr/bin/env python3
"""Restore finished cells built elsewhere: sources from mods/<cid>.tgz (sha256 checked against the .done record,
name sets must be equal) into the atlas-lean F27_20_<F> dir, build outputs from <out>/<T>/<cid>.tgz (or .pNN parts),
then `lake build <top module> --no-build` must succeed (no rebuild needed) for the cell to count.

usage: restore_out.py FILE(le|ge) STATE_DIR OUT_DIR      STATE_DIR holds <T>/<cid>.done and <T>/mods/<cid>.tgz
prints one line per cell (OK / STALE / SHA / NOOUT) and a summary; exit 1 unless every cell with a .done is OK.
Copies the .done into /home/user/w/state/cells-v2/<F>/<T>/ for OK cells that are not there yet.
"""
import glob, hashlib, io, json, os, shutil, subprocess, sys, tarfile
F, ST, OUT = sys.argv[1:4]
A = os.environ.get('ATL', '/home/user/atlas-lean')
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_' + F
DIR = A + '/' + B.replace('.', '/')
env = dict(os.environ, PATH=os.environ.get('ELAN_BIN', os.path.expanduser('~/.elan/bin')) + ':' + os.environ['PATH'])
res = {}
for d in sorted(glob.glob(ST + '/*/*.done')):
    T = os.path.basename(os.path.dirname(d)); cid = os.path.basename(d)[:-5]; base = 'K' + cid[1:]
    rec = json.load(open(d))
    if not rec.get('engine', '').startswith('62beb2639fca'): res[cid] = 'NOTB'; print(cid, 'NOTB'); continue
    parts = sorted(glob.glob('%s/%s/%s.tgz.p*' % (OUT, T, cid))) or glob.glob('%s/%s/%s.tgz' % (OUT, T, cid))
    if not parts: res[cid] = 'NOOUT'; print(cid, 'NOOUT'); continue
    with tarfile.open('%s/%s/mods/%s.tgz' % (ST, T, cid)) as tf:
        mem = [m for m in tf.getmembers() if m.isfile()]
        names = [os.path.basename(m.name) for m in mem]
        data = {os.path.basename(m.name): tf.extractfile(m).read() for m in mem}
    if set(names) != set(rec['sha']) or any(hashlib.sha256(data[n]).hexdigest() != rec['sha'][n] for n in names):
        res[cid] = 'SHA'; print(cid, 'SHA'); continue
    for n in names: open('%s/%s' % (DIR, n), 'wb').write(data[n])
    blob = b''.join(open(p, 'rb').read() for p in parts)
    with tarfile.open(fileobj=io.BytesIO(blob), mode='r:gz') as tf:
        for m in tf.getmembers():
            assert m.isfile() and not m.name.startswith('/') and '..' not in m.name and m.name.startswith('.lake/build/'), m.name
        tf.extractall(A)
    r = subprocess.run(['lake', 'build', '%s.%s' % (B, base), '--no-build'], cwd=A, env=env, capture_output=True, text=True)
    ok = r.returncode == 0 and 'All targets up-to-date' in r.stdout
    res[cid] = 'OK' if ok else 'STALE'; print(cid, res[cid], flush=True)
    if ok and not os.environ.get('NO_STATE_COPY'):
        dst = '/home/user/w/state/cells-v2/%s/%s' % (F, T); os.makedirs(dst + '/mods', exist_ok=True)
        if not os.path.exists('%s/%s.done' % (dst, cid)) or not json.load(open('%s/%s.done' % (dst, cid))).get('engine', '').startswith('62beb'):
            shutil.copy(d, dst)
            src = '%s/%s/mods/%s.tgz' % (ST, T, cid); tgt = '%s/mods/%s.tgz' % (dst, cid)
            if not (os.path.exists(tgt) and os.path.samefile(src, tgt)): shutil.copy(src, tgt)
from collections import Counter
print('SUMMARY', dict(Counter(res.values())))
sys.exit(0 if res and all(v == 'OK' for v in res.values()) else 1)
