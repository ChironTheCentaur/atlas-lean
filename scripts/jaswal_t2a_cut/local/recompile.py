#!/usr/bin/env python3
"""recompile.py TYPE [TYPE..] -- rebuild finished c2720 le cells on the checkout's engine (no search).
For each STATE/<T>/<tag>.done whose `engine` differs from the checkout's: unpack mods/<tag>.tgz into the
F27_20_le dir, check every source's sha256 against the record, build the modules in their recorded order
(build_seq.sh), and on success rewrite the .done with engine=<digest>, build=<new lines>, and the old build
lines kept as build_prev. Failures go to <tag>.rfail (the .done is left as it was). Per-cell O_EXCL claim
in /home/user/w/locks/re_<tag>.lock, so several runners can share the work; restart-safe (finished cells
carry the new engine and are skipped)."""
import sys, os, re, json, glob, hashlib, subprocess, tarfile
ATL = '/home/user/atlas-lean'
ROOT = '/home/user/w/state/cells-v2/le'
LOCK = '/home/user/w/locks'; os.makedirs(LOCK, exist_ok=True)
GEN = os.path.dirname(os.path.abspath(__file__))
DIR = ATL + '/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/F27_20_le'
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a'
_EF = ['T2a/FastFEx.lean', 'T2a/FastFExPieces.lean', 'T2a/FExBridge.lean', 'T2a/FExCut.lean', 'T2a/FastCut.lean',
       'T2a/FastHom.lean', 'T2a/Layout.lean', 'T2a/PairBox.lean', 'T2a/Certs.lean', 'T2a/Scalars.lean',
       'T2a/Side.lean', 'T2a/TripleSym.lean', 'RootB/Cells/FExDecEq.lean']
def _eh(rel):
    p = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/%s' % (ATL, rel)
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
ENGINE = hashlib.sha256(''.join(_eh(k) for k in sorted(_EF)).encode()).hexdigest()
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
def claim(tag):
    p = '%s/re_%s.lock' % (LOCK, tag)
    try:
        fd = os.open(p, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.write(fd, str(os.getpid()).encode()); os.close(fd); return True
    except FileExistsError:
        try: pid = int(open(p).read().strip() or 0)
        except Exception: pid = 0
        if pid and os.path.exists('/proc/%d' % pid): return False
        open(p, 'w').write(str(os.getpid())); return True
print('engine', ENGINE, flush=True)
for T in sys.argv[1:]:
    S = '%s/%s' % (ROOT, T)
    for i, f in enumerate(sorted(glob.glob(S + '/*.done'))):
        tag = os.path.basename(f)[:-5]
        if os.environ.get('SHARD'):  # SHARD=k/n: the i-th .done of this type (sorted) goes to i % n == k
            _k, _n = map(int, os.environ['SHARD'].split('/'))
            if i % _n != _k: continue
        rec = json.load(open(f))
        if rec.get('engine') == ENGINE: continue
        if os.path.exists('%s/%s.rfail' % (S, tag)): continue
        if not claim(tag): continue
        rec = json.load(open(f))
        if rec.get('engine') == ENGINE: continue
        mods = [l.split(' ')[0] for l in rec['build'] if l.startswith(B) and ' rc=0 ' in l]
        with tarfile.open('%s/mods/%s.tgz' % (S, tag)) as tf:
            names = tf.getnames()
            assert set(names) == set(rec['sha']), (tag, 'tar/record name sets differ')
            assert all('/' not in n and n.endswith('.lean') for n in names)
            tf.extractall(DIR)
        bad = [n for n in names if sha('%s/%s' % (DIR, n)) != rec['sha'][n]]
        assert not bad, (tag, 'sha mismatch', bad)
        assert set(m.split('.')[-1] + '.lean' for m in mods) == set(names), (tag, 'module/source sets differ')
        rb = subprocess.run(['bash', GEN + '/build_seq.sh'] + mods, capture_output=True, text=True)
        lines = [l for l in rb.stdout.strip().split('\n') if l.startswith(B)]
        ok = len(lines) == len(mods) and all(' rc=0 ' in l for l in lines)
        if ok:
            rec['build_prev'] = rec['build']; rec['build'] = rb.stdout.strip().split('\n'); rec['engine'] = ENGINE
            tmp = f + '.tmp'; json.dump(rec, open(tmp, 'w')); os.replace(tmp, f)
            print('OK', tag, flush=True)
        else:
            open('%s/%s.rfail' % (S, tag), 'w').write(rb.stdout[-4000:])
            print('FAIL', tag, flush=True)
        # setup.json files of finished modules are not needed after the build
        for m in mods:
            p = '%s/.lake/build/ir/%s.setup.json' % (ATL, m.replace('.', '/'))
            if os.path.exists(p): os.remove(p)
print('RECOMPILE_DONE', flush=True)
