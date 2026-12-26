#!/usr/bin/env python3
"""Restart-proof driver for the cut cells of one triple type of F27_20_le (or _ge).
For each cell in the dump chunks (project folder), unless its done-marker exists:
generate (gen_fexcut.py) -> split (split_cell.py) -> build one module at a time (build_seq.sh),
then write the marker  STATE/<cid>.done  with the sha256 of every module it built, and copy the
modules (tar.gz) to STATE/mods/<cid>.tgz. A cell that fails writes STATE/<cid>.fail with the log.
Each cell is a few minutes; a restart loses at most the cell in flight.
usage: cell_driver.py FILE TYPE [--only CID] [--limit N] [--big skip|only]
Env: ATLAS (checkout), C2720_ROOT (persistent state: dump-v2/, cells-v2/), C2720_WORK (scratch)."""
import sys, os, re, glob, gzip, subprocess, hashlib, json, time, argparse
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('typ')
ap.add_argument('--only', default=''); ap.add_argument('--limit', type=int, default=10**9)
ap.add_argument('--plant', default='')
ap.add_argument('--dump', default='')
ap.add_argument('--big', choices=['skip', 'only'], default='skip')  # 3-sweep (mmm) cells
a = ap.parse_args()
F, T = a.file, a.typ
TIDX = {'000': 0, '001': 1, '011': 2, '111': 3}[T]
ROOT = os.environ.get('C2720_ROOT', '/mnt/project-files/board-1215-sidework/BB7-T2a/c2720')
# dumps are regenerable and can pass the project folder's per-file size cap: scratch disk by default
DUMP = '%s/dump-v2/%s/%s' % (os.environ.get('C2720_DUMP', os.environ.get('C2720_WORK', '/home/user/w')), F, T)
STATE = '%s/cells-v2/%s/%s' % (ROOT, F, T)
os.makedirs(STATE + '/mods', exist_ok=True)
if os.path.exists(STATE + '/PC_OWNS'):  # this type was handed to another machine
    print('PC owns', F, T); sys.exit(0)
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
# Engine digest of the checkout (same file list and formula as JASWAL-FINISH/engine/check_engine.py),
# recorded in every .done so the assembly can refuse cells built on another engine.
_EF = ['T2a/FastFEx.lean', 'T2a/FastFExPieces.lean', 'T2a/FExBridge.lean', 'T2a/FExCut.lean', 'T2a/FastCut.lean',
       'T2a/FastHom.lean', 'T2a/Layout.lean', 'T2a/PairBox.lean', 'T2a/Certs.lean', 'T2a/Scalars.lean',
       'T2a/Side.lean', 'T2a/TripleSym.lean', 'RootB/Cells/FExDecEq.lean']
def _eh(rel):
    p = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/%s' % (ATL, rel)
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
ENGINE = hashlib.sha256(''.join(_eh(k) for k in sorted(_EF)).encode()).hexdigest()
GEN = os.path.dirname(os.path.abspath(__file__))
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a'
DATA = 'F27_20_' + F
SYS = 'D4Packing.CasePairs.T2a.sys2720_' + F
DIR = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples/%s' % (ATL, DATA)
CELLMOD = '%s.Cut.%s%s' % (B, 'L' if F == 'le' else 'G', T)
CELLNS = 'D4Packing.CasePairs.T2aCut.%s%s' % ('L' if F == 'le' else 'G', T)
WORK = '%s/cells/%s_%s' % (os.environ.get('C2720_WORK', '/home/user/w'), F, T); os.makedirs(WORK, exist_ok=True)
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
for chunk in ([a.dump] if a.dump else sorted(glob.glob(DUMP + '/c*.tsv.gz'))):
    for cid in cids_in(chunk):
        if a.only and cid != a.only: continue
        tag = cid + ('_' + a.plant if a.plant else '')
        if os.path.exists('%s/%s.done' % (STATE, tag)) and not a.only: continue
        if n >= a.limit: sys.exit(0)
        n += 1
        m = re.match(r'T(\d{3})_([0hm]{3})_j(n|\d+)_c(\d+)$', cid)
        Fs, Js, k = m.group(2), m.group(3), m.group(4)
        if os.path.exists('%s/%s.big' % (STATE, tag)) and a.big == 'skip' and not a.only: continue
        # per-cell claim, so two drivers never build the same cell; a claim whose process is gone is taken over
        LK = '%s/locks/%s_%s.lock' % (os.environ.get('C2720_WORK', '/home/user/w'), a.file, tag)
        os.makedirs(os.path.dirname(LK), exist_ok=True)
        try:
            fd = os.open(LK, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.write(fd, str(os.getpid()).encode()); os.close(fd)
        except FileExistsError:
            try: pid = int(open(LK).read() or 0)
            except Exception: pid = 0
            if pid and os.path.exists('/proc/%d' % pid) and pid != os.getpid(): continue
            open(LK, 'w').write(str(os.getpid()))
        if a.big == 'only' and Fs != 'mmm' and not a.only: continue
        if a.big == 'skip' and Fs == 'mmm' and not a.only:
            # 3-sweep cells bind 28^3 pieces: their modules need ~13.5 GB, past this container
            open('%s/%s.big' % (STATE, tag), 'w').write('needs a machine with more than 16 GB\n'); continue
        cellname = 'c%s_j%s_%s' % (Fs, Js, k)
        chartJ = '∅' if Js == 'n' else '{%s}' % ', '.join(Js)
        chartF = '![%s]' % ', '.join(FM[c] for c in Fs)
        base = 'K' + cid[1:] + ('_' + a.plant if a.plant else '')
        mod = '%s.Triples.%s.%s' % (B, DATA, base)
        t0 = time.time()
        out = '%s/%s.lean' % (WORK, base)
        # retry ladder: thin cells (relative margin ~1e-9 near the Gram boundary) need wider fields and a deeper tree
        W = ['--Bp', '96', '--Br', '64', '--Cm', '48', '--depth', '64']
        for prec in ([], W, W + ['--maxboxes', '2000000', '--chunk', '5000']):
            r = subprocess.run(['python3', '-I', GEN + '/gen_fexcut.py', chunk, cid, out, '--mod', mod,
                                '--data', DATA, '--cells', CELLMOD, '--cellns', CELLNS, '--cellname', cellname,
                                '--chartJ', chartJ, '--chartF', chartF, '--sys', SYS, '--tidx', str(TIDX),
                                '--stats', '%s/%s.json' % (WORK, base)] + (['--plant', a.plant] if a.plant else []) + prec,
                               capture_output=True, text=True)
            if r.returncode == 0: break
        tg = time.time() - t0
        if r.returncode != 0:
            open('%s/%s.fail' % (STATE, tag), 'w').write('GEN\n' + r.stdout[-3000:] + r.stderr[-3000:]); continue
        sd = '%s/split_%s' % (WORK, base); os.makedirs(sd, exist_ok=True)
        for f in glob.glob(sd + '/*.lean'): os.remove(f)
        subprocess.run(['python3', '-I', GEN + '/split_cell.py', out, sd, mod], check=True, capture_output=True)
        files = sorted(glob.glob(sd + '/*.lean'))
        order = [f for f in files if f.endswith('_D.lean')] + [f for f in files if re.search(r'_P\d+\.lean$', f)] + \
                [f for f in files if re.search(r'_T\d+\.lean$', f)] + [f for f in files if re.search(r'_Q\w+\.lean$', f)] + \
                [sd + '/' + base + '.lean']
        for f in glob.glob('%s/%s*.lean' % (DIR, base)): os.remove(f)
        for f in order: subprocess.run(['cp', f, DIR + '/'], check=True)
        mods = ['%s.Triples.%s.%s' % (B, DATA, os.path.basename(f)[:-5]) for f in order]
        rb = subprocess.run(['bash', GEN + '/build_seq.sh'] + mods, capture_output=True, text=True)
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
