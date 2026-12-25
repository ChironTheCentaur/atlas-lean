#!/usr/bin/env python3
"""Restart-proof driver for the cut cells of one triple type of F27_20_le (or _ge).
For each cell in the dump chunks (project folder), unless its done-marker exists:
generate (gen_fexcut.py) -> split (split_cell.py) -> build one module at a time (build_seq.sh),
then write the marker  STATE/<cid>.done  with the sha256 of every module it built, and copy the
modules (tar.gz) to STATE/mods/<cid>.tgz. A cell that fails writes STATE/<cid>.fail with the log.
Each cell is a few minutes; a restart loses at most the cell in flight.
usage: cell_driver.py FILE TYPE [--only CID] [--limit N]"""
import sys, os, re, glob, gzip, subprocess, hashlib, json, time, argparse
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('typ')
ap.add_argument('--only', default=''); ap.add_argument('--limit', type=int, default=10**9)
ap.add_argument('--plant', default='')
ap.add_argument('--dump', default='')
a = ap.parse_args()
F, T = a.file, a.typ
TIDX = {'000': 0, '001': 1, '011': 2, '111': 3}[T]
ROOT = '/home/user/w/state'  # local disk; gen/bundle.sh saves it to the project folder as one tar
DUMP = '/home/user/w/dump-v2/%s/%s' % (F, T)   # dumps are regenerable and large: local disk
STATE = '%s/cells-v2/%s/%s' % (ROOT, F, T)
os.makedirs(STATE + '/mods', exist_ok=True)
if os.path.exists(STATE + '/PC_OWNS'):  # this type was handed to the PC queue
    print('PC owns', F, T); sys.exit(0)
ATL = '/home/user/atlas-lean'
# Engine digest of the checkout (same file list and formula as JASWAL-FINISH/engine/check_engine.py),
# recorded in every .done so the assembly can refuse cells built on another engine.
_EF = ['T2a/FastFEx.lean', 'T2a/FastFExPieces.lean', 'T2a/FExBridge.lean', 'T2a/FExCut.lean', 'T2a/FastCut.lean',
       'T2a/FastHom.lean', 'T2a/Layout.lean', 'T2a/PairBox.lean', 'T2a/Certs.lean', 'T2a/Scalars.lean',
       'T2a/Side.lean', 'T2a/TripleSym.lean', 'RootB/Cells/FExDecEq.lean']
def _eh(rel):
    p = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/%s' % (ATL, rel)
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
ENGINE = hashlib.sha256(''.join(_eh(k) for k in sorted(_EF)).encode()).hexdigest()
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a'
DATA = 'F27_20_' + F
SYS = 'D4Packing.CasePairs.T2a.sys2720_' + F
DIR = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/%s' % (ATL, DATA)
# le: one cut table per type (mark box = ū of the type); ge: ū = (1, 1), one table Lone for all types
CELLMOD = '%s.Cut.%s' % (B, 'L' + T if F == 'le' else 'Lone')
CELLNS = 'D4Packing.CasePairs.T2aCut.%s' % ('L' + T if F == 'le' else 'Lone')
WORK = '/home/user/w/cells/%s_%s' % (F, T); os.makedirs(WORK, exist_ok=True)
FM = {'0': 'some false', 'h': 'some true', 'm': 'none'}

def cids_in(chunk):
    out = []
    with gzip.open(chunk, 'rt') as fh:
        for line in fh:
            p = line.split('\t', 2)
            if len(p) > 2 and p[1] == 'OK':
                out.append(p[0])
    return out

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()

n = 0
SHARDIX = {}
if os.environ.get('SHARD'):
    _all = sorted(c for ch in sorted(glob.glob(DUMP + '/c*.tsv.gz')) for c in cids_in(ch)
                  if not (os.environ.get('SKIP_RE') and re.search(os.environ['SKIP_RE'], c)) and '_mmm_' not in c)
    SHARDIX = {c: i for i, c in enumerate(_all)}
    SHARDIX.update({c: 0 for ch in sorted(glob.glob(DUMP + '/c*.tsv.gz')) for c in cids_in(ch) if c not in SHARDIX})
for chunk in ([a.dump] if a.dump else sorted(glob.glob(DUMP + '/c*.tsv.gz'))):
    for cid in cids_in(chunk):
        if a.only and cid != a.only: continue
        if os.environ.get('SHARD'):  # SHARD=k/n: cell number i (cids of this file+type, sorted) goes to i % n == k
            _k, _n = map(int, os.environ['SHARD'].split('/'))
            if SHARDIX[cid] % _n != _k: continue
        if cid in os.environ.get('EXCL', '').split(','): continue  # done elsewhere (does not change shard numbering)
        if not a.only and os.environ.get('SKIP_RE') and re.search(os.environ['SKIP_RE'], cid): continue  # left for a lone pass
        tag = cid + ('_' + a.plant if a.plant else '')
        if os.path.exists('%s/%s.done' % (STATE, tag)) and not a.only: continue
        if os.path.exists('%s/%s.big' % (STATE, tag)) and not a.only: continue
        # per-cell claim, so two drivers (one per type order) never build the same cell; a claim whose
        # process is gone (restart) is taken over
        LK = '/home/user/w/locks/%s_%s.lock' % (a.file, tag); os.makedirs(os.path.dirname(LK), exist_ok=True)
        try:
            fd = os.open(LK, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.write(fd, str(os.getpid()).encode()); os.close(fd)
        except FileExistsError:
            try: pid = int(open(LK).read() or 0)
            except Exception: pid = 0
            if pid and os.path.exists('/proc/%d' % pid) and pid != os.getpid(): continue
            open(LK, 'w').write(str(os.getpid()))
        if n >= a.limit: sys.exit(0)
        n += 1
        m = re.match(r'T(\d{3})_([0hm]{3})_j(n|\d+)_c(\d+)$', cid)
        Fs, Js, k = m.group(2), m.group(3), m.group(4)
        if Fs == 'mmm' and not a.only:
            # 3-sweep cells bind 28^3 pieces: their modules need ~13.5 GB, past this container
            open('%s/%s.big' % (STATE, tag), 'w').write('needs a machine with more than 16 GB\n'); continue
        cellname = 'c%s_j%s_%s' % (Fs, Js, k)
        chartJ = '∅' if Js == 'n' else '{%s}' % ', '.join(Js)
        chartF = '![%s]' % ', '.join(FM[c] for c in Fs)
        base = 'K' + cid[1:] + ('_' + a.plant if a.plant else '')
        mod = '%s.Triples.%s.%s' % (B, DATA, base)
        t0 = time.time()
        out = '%s/%s.lean' % (WORK, base)
        W = ['--Bp', '96', '--Br', '64', '--Cm', '48', '--depth', '64']
        sd = '%s/split_%s' % (WORK, base)
        resume = bool(os.environ.get('RESUME') or os.path.exists('/home/user/w/RESUME')) and os.path.exists('%s/%s.lean' % (sd, base)) and os.path.exists('%s/%s.json' % (WORK, base))
        for prec in ([] if resume else ([], W, W + ['--maxboxes', '2000000', '--chunk', os.environ.get('THIN_CHUNK', '5000')])[int(os.environ.get('START_TRY', '0')):]):
            r = subprocess.run(['python3', '-I', '/home/user/w/gen/gen_fexcut.py', chunk, cid, out, '--mod', mod,
                                '--data', DATA, '--cells', CELLMOD, '--cellns', CELLNS, '--cellname', cellname,
                                '--chartJ', chartJ, '--chartF', chartF, '--sys', SYS, '--tidx', str(TIDX),
                                '--stats', '%s/%s.json' % (WORK, base)] + (['--plant', a.plant] if a.plant else []) + prec,
                               capture_output=True, text=True)
            if r.returncode == 0: break
        tg = time.time() - t0
        if not resume and r.returncode != 0:
            open('%s/%s.fail' % (STATE, tag), 'w').write('GEN\n' + r.stdout[-3000:] + r.stderr[-3000:]); continue
        os.makedirs(sd, exist_ok=True)
        if not resume:  # RESUME=1: keep the split of an earlier run (its built modules are not rebuilt by lake)
            for f in glob.glob(sd + '/*.lean'): os.remove(f)
            subprocess.run(['python3', '-I', '/home/user/w/gen/split_cell.py', out, sd, mod], check=True, capture_output=True)
        files = sorted(glob.glob(sd + '/*.lean'))
        order = [f for f in files if f.endswith('_D.lean')] + [f for f in files if re.search(r'_P\d+\.lean$', f)] + \
                [f for f in files if re.search(r'_T\d+\.lean$', f)] + [f for f in files if re.search(r'_Q\w+\.lean$', f)] + \
                [sd + '/' + base + '.lean']
        for f in glob.glob('%s/%s*.lean' % (DIR, base)):
            if not resume or not os.path.exists(sd + '/' + os.path.basename(f)): os.remove(f)
        for f in order:  # cp -p keeps the mtime, so a resumed copy of the same bytes is not rebuilt
            d = DIR + '/' + os.path.basename(f)
            if not (resume and os.path.exists(d) and sha(d) == sha(f)): subprocess.run(['cp', f, DIR + '/'], check=True)
        mods = ['%s.Triples.%s.%s' % (B, DATA, os.path.basename(f)[:-5]) for f in order]
        rb = subprocess.run(['/home/user/w/gen/build_seq.sh'] + mods, capture_output=True, text=True)
        ok = all((' rc=0 ' in l) for l in rb.stdout.strip().split('\n') if l.startswith(B)) and \
            len([l for l in rb.stdout.split('\n') if l.startswith(B)]) == len(mods)
        rec = dict(cid=cid, engine=ENGINE, gen_s=round(tg), build=rb.stdout.strip().split('\n'),
                   sha={os.path.basename(f): sha(f) for f in order},
                   stats=json.load(open('%s/%s.json' % (WORK, base)))['stats'])
        if ok:
            subprocess.run(['tar', 'czf', '%s/mods/%s.tgz' % (STATE, tag), '-C', DIR] + [os.path.basename(f) for f in order], check=True)
            json.dump(rec, open('%s/%s.done' % (STATE, tag), 'w'))
        else:
            open('%s/%s.fail' % (STATE, tag), 'w').write(json.dumps(rec) + '\n' + rb.stdout[-4000:])
        print(tag, 'OK' if ok else 'FAIL', round(time.time() - t0), 's', rec['stats'], flush=True)
