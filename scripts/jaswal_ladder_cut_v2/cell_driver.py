#!/usr/bin/env python3
"""Restart-proof driver for the cut cells of one triple type of a Jaswal ladder cut file (F22_3, F22_4, F23_3,
F23_4), adapted from scripts/jaswal_t2a_cut/cell_driver.py (c2720): only the paths and namespaces differ.
For each cell in the dump chunks (project folder), unless its done-marker exists:
generate (gen_fexcut.py) -> split (split_cell.py) -> build one module at a time (build_seq.sh),
then write the marker  STATE/<cid>.done  with the sha256 of every module it built, and copy the
modules (tar.gz) to STATE/mods/<cid>.tgz. A cell that fails writes STATE/<cid>.fail with the log.
Each cell is a few minutes; a restart loses at most the cell in flight.
Files with cosine ceilings (Cut/<NAME>/CeilTab.lean: F23_3, F23_4): the generator gets --ceil. A cell on which some
ceiling can bind is proved in the form of T2a/CeilCut.lean (its .done has "ceil": true); any other cell, and every cell
built before the ceilings, keeps the old form, which is stronger. Finished cells stay valid.
usage: cell_driver.py NAME TYPE [--only CID] [--limit N] [--big skip|only]   (NAME e.g. F22_3)
Env: ATLAS (checkout), LCUT_ROOT (persistent state: dump/, cells/), LCUT_WORK (scratch)."""
import shutil, sys, os, re, glob, gzip, subprocess, hashlib, json, time, argparse
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('typ')
ap.add_argument('--only', default=''); ap.add_argument('--limit', type=int, default=10**9)
ap.add_argument('--plant', default='')
ap.add_argument('--dump', default='')
ap.add_argument('--big', choices=['skip', 'only'], default='skip')  # 3-sweep (mmm) cells
# --shard K/N (2026-12-31, for big VMs): list all cells of the dump sorted by (number of sweeps, cid) and take every
# N-th from position K, so N drivers on one type take disjoint cells with the same mix of sizes; each shard appends to its own tar <F>_<T>_sK.tar, and at start-up every <F>_<T>*.tar is restored.
ap.add_argument('--shard', default='')
a = ap.parse_args()
F, T = a.file, a.typ
TIDX = {'000': 0, '001': 1, '011': 2, '111': 3}[T]
ROOT = os.environ.get('LCUT_ROOT', os.path.expanduser('~/jaswal-ladder-cut'))
DUMP = '%s/dump/%s/%s' % (ROOT, F, T)
STATE = '%s/cells/%s/%s' % (ROOT, F, T)
os.makedirs(STATE + '/mods', exist_ok=True)
# Durable copy (restart-proofing for cloud containers, whose local disk can vanish): with LCUT_SAVE=<dir on the
# project folder or another persistent disk>, every finished cell is appended to <dir>/<F>_<T>.tar (one file per type),
# and at start-up any cell already in that tar is restored into STATE, so it is skipped.
SAVE = os.environ.get('LCUT_SAVE', '')
SHK, SHN = (int(x) for x in a.shard.split('/')) if a.shard else (0, 1)
SAVETAR = ('%s/%s_%s%s.tar' % (SAVE, F, T, '_s%d' % SHK if a.shard else '')) if SAVE else ''
HLIST = '%s/heavy_%s_%s.txt' % (SAVE or STATE, F, T)
heavy = set(l.split()[0] for l in open(HLIST)) if os.path.exists(HLIST) else set()
for _t in (sorted(glob.glob('%s/%s_%s.tar' % (SAVE, F, T)) + glob.glob('%s/%s_%s_s*.tar' % (SAVE, F, T))) if SAVE else []):
    subprocess.run(['tar', 'xf', _t, '-C', STATE, '--skip-old-files'], check=True)
# Git save (2026-12-25: the project folder filled up; the per-cell tar appends were its biggest writer). With
# LCUT_GITSAVE=<a git checkout whose current branch this container may push>, each finished cell's .done and tgz go
# to <checkout>/cut-cells/<F>_<T>/ as one commit that is pushed BEFORE the cell counts as done; the project folder
# gets only one text line per cell, in LCUT_SAVE/<F>_<T>.donelist: "<cid> <branch> <commit>". The old tars are only
# read. At start-up, cells in the checkout and in the donelist (fetched from their branch) are restored into STATE.
GIT = os.environ.get('LCUT_GITSAVE', '')
DONELIST = '%s/%s_%s.donelist' % (SAVE, F, T) if SAVE else ''
def git(*args, check=True):
    return subprocess.run(['git', '-C', GIT] + list(args), capture_output=True, text=True, check=check)
if GIT:
    GSUB = 'cut-cells/%s_%s' % (F, T)
    GBR = git('rev-parse', '--abbrev-ref', 'HEAD').stdout.strip()
    os.makedirs('%s/%s' % (GIT, GSUB), exist_ok=True)
    def restore(cid, src):
        if os.path.exists('%s/%s.done' % (STATE, cid)): return
        for rel, dst in ((cid + '.done', '%s/%s.done' % (STATE, cid)), (cid + '.tgz', '%s/mods/%s.tgz' % (STATE, cid))):
            data = src(rel)
            open(dst + '.tmp', 'wb').write(data); os.replace(dst + '.tmp', dst)
    for f in glob.glob('%s/%s/*.done' % (GIT, GSUB)):
        cid = os.path.basename(f)[:-5]
        restore(cid, lambda rel: open('%s/%s/%s' % (GIT, GSUB, rel), 'rb').read())
    if DONELIST and os.path.exists(DONELIST):
        fetched = set()
        for l in open(DONELIST):
            w = l.split()
            if len(w) != 3 or os.path.exists('%s/%s.done' % (STATE, w[0])): continue
            if w[1] not in fetched:
                git('fetch', '-q', 'origin', w[1]); fetched.add(w[1])
            restore(w[0], lambda rel, c=w[2]: subprocess.run(['git', '-C', GIT, 'show', '%s:%s/%s' % (c, GSUB, rel)],
                                                             capture_output=True, check=True).stdout)
def git_save(tag):
    # copy, commit, push (4 tries); any failure raises, and the caller then removes the local .done
    import shutil as _sh, fcntl
    lk = open('%s/.git/lcut-save.lock' % GIT, 'w')
    fcntl.flock(lk, fcntl.LOCK_EX)  # several drivers may share one checkout: one commit + push at a time
    _sh.copy('%s/%s.done' % (STATE, tag), '%s/%s/%s.done' % (GIT, GSUB, tag))
    _sh.copy('%s/mods/%s.tgz' % (STATE, tag), '%s/%s/%s.tgz' % (GIT, GSUB, tag))
    git('add', '%s/%s.done' % (GSUB, tag), '%s/%s.tgz' % (GSUB, tag))
    git('commit', '-q', '-m', 'ladder cut cell %s %s %s' % (F, T, tag))
    for k in range(4):
        r = git('push', '-q', 'origin', 'HEAD:' + GBR, check=False)
        if r.returncode == 0: break
        time.sleep(10 * 2 ** k)
    else:
        raise RuntimeError('git push failed: ' + r.stderr[-500:])
    c = git('rev-parse', 'HEAD').stdout.strip()
    with open(DONELIST, 'a') as fh:
        fh.write('%s %s %s\n' % (tag, GBR, c))
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
GEN = os.path.dirname(os.path.abspath(__file__))
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder'
DATA = F
DNS = 'D4Packing.CasePairs.Ladder.' + F
SYS = DNS + '.Tab.sysC'
DIR = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/%s' % (ATL, DATA)
CELLMOD = '%s.Cut.%s.C%s' % (B, DATA, T)
CELLNS = 'D4Packing.CasePairs.Ladder.Cut.%s.C%s' % (DATA, T)
# a root(b) file (N22 m5): its CutTab reads the forms (b) (FExRootB)
ROOTB = 'FExRootB' in open('%s/CutTab.lean' % DIR).read()
# c241 pole slices (scripts/jaswal_t2d_cut/prep_pole.sh): the CutTab imports T2a.FExPole; each generated cell is
# rewritten by jaswal_pole/to_pole.py (names only: matchesP, chartFExOKP, cellOK_of_cutPieces(_groups)P)
POLE = 'T2a.FExPole' in open('%s/CutTab.lean' % DIR).read()
CEIL = '%s/CeilTab.lean' % DIR if os.path.exists('%s/CeilTab.lean' % DIR) else ''
# Box-engine precision. N22 m5 (root(b), degree 31 pieces) needs more than the default 48/32 bits: at 48 its margin
# underflows near a cell edge and the search fails (99,728 fail boxes on T000_00m_j0_c0); at 96/64 it closes in 6,659.
PREC = os.environ.get('LCUT_GENARGS', '--Bp 96 --Br 64' if ROOTB else '').split()
# Tight cells (the box search does not close at depth 40 / 200k boxes) go on a durable list LCUT_SAVE/heavy_<F>_<T>.txt
# and are skipped by later runs; LCUT_HEAVY=1 runs only them, with a deeper search (one N22 m5 cell closed at depth 48
# after 246,823 boxes).
HEAVY = os.environ.get('LCUT_HEAVY') == '1'
# LCUT_DEADLINE=<unix time>: start no new cell after it (a run sharing a machine stops between cells, never mid-append)
DEADLINE = float(os.environ.get('LCUT_DEADLINE') or 0)
# 2026-12-25: near a Gram edge the M leaf's multiplier (~1e-6) overflowed the packed field, so those cells never closed
# (F22_3 000: 13 cells past 8M boxes; with 12 extra bits each closes in 6-17k). The heavy pass widens the field.
if HEAVY: os.environ.setdefault('LCUT_WEXTRA', '12')
# Shared claim (run_queue.sh): stop if the pair's hb file names another owner, so two streams never append to one tar.
CLAIM, OWNER = os.environ.get('LCUT_CLAIM', ''), os.environ.get('LCUT_OWNER', '')


def own_claim():
    if not CLAIM:
        return
    try:
        o = open(CLAIM + '/hb').read().split()[0]
    except (OSError, IndexError):
        o = ''
    if o != OWNER:
        print('LOST CLAIM %s: hb names %r, not %r' % (CLAIM, o, OWNER), flush=True)
        sys.exit(3)
# Precision ladder (generator only; each rung is a fresh box search). 48-bit boxes underflow on cells whose margin is
# small relative to the piece size: measured on F23_4 T000_000_jn_c0, 48/32 closed 311 of 200k boxes (98,973 fail),
# 96/64 closed it in 236,965 boxes. So 48 is tried first with a small budget, then 96/64; root(b) files start at 96.
W96 = ['--Bp', '96', '--Br', '64']
if os.environ.get('LCUT_GENARGS'):
    RUNGS = [PREC]
elif HEAVY:
    # a ceiling file's heavy list was mostly made without the ceilings: such a cell may now close with a tiny 48-bit tree
    RUNGS = ([['--maxboxes', '30000']] if CEIL else []) + [W96 + ['--depth', '96', '--maxboxes', '600000']]
elif ROOTB:
    RUNGS = [W96 + ['--maxboxes', '30000']]
else:
    # Both normal rungs stop at 30k boxes (~3-4 min): a 96-bit search that has not closed by then almost never closes
    # by 200k (batch 3 on F23_4: ~90k of 200k boxes still failing, 24-30 min wasted per cell), so it goes straight to
    # the heavy list, whose pass runs 96-bit with depth 96 and 600k boxes.
    RUNGS = [['--maxboxes', '30000'], W96 + ['--maxboxes', '30000']]
WORK = '%s/cells/%s_%s' % (os.environ.get('LCUT_WORK', os.path.expanduser('~/lcut-work')), F, T); os.makedirs(WORK, exist_ok=True)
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

SHARD_OF = {}
if a.shard:
    _all = sorted({c for ch in glob.glob(DUMP + '/c*.tsv.gz') for c in cids_in(ch)},
                  key=lambda c: (c.split('_')[1].count('m'), c))
    SHARD_OF = {c: i % SHN for i, c in enumerate(_all)}
n = 0
for chunk in ([a.dump] if a.dump else sorted(glob.glob(DUMP + '/c*.tsv.gz'))):
    for cid in cids_in(chunk):
        if a.only and cid != a.only: continue
        if a.shard and SHARD_OF[cid] != SHK: continue
        tag = cid + ('_' + a.plant if a.plant else '')
        if os.path.exists('%s/%s.done' % (STATE, tag)) and not a.only: continue
        if not a.only and not a.plant and (cid in heavy) != HEAVY: continue
        if n >= a.limit: sys.exit(0)
        if DEADLINE and time.time() > DEADLINE:
            print('DEADLINE reached: no new cell started', flush=True); sys.exit(0)
        own_claim()
        n += 1
        m = re.match(r'T(\d{3})_([0hm]{3})_j(n|\d+)_c(\d+)$', cid)
        Fs, Js, k = m.group(2), m.group(3), m.group(4)
        if a.big == 'only' and Fs != 'mmm' and not a.only: continue
        if a.big == 'skip' and Fs == 'mmm' and not a.only:
            # 3-sweep cells bind 28^3 pieces: their modules need ~13.5 GB, past this container
            open('%s/%s.big' % (STATE, tag), 'w').write('needs a machine with more than 16 GB\n'); continue
        cellname = 'c%s_j%s_%s' % (Fs, Js, k)
        chartJ = '∅' if Js == 'n' else '{%s}' % ', '.join(Js)
        chartF = '![%s]' % ', '.join(FM[c] for c in Fs)
        base = 'K' + cid[1:] + ('_' + a.plant if a.plant else '')
        mod = '%s.Cut.%s.%s' % (B, DATA, base)
        t0 = time.time()
        out = '%s/%s.lean' % (WORK, base)
        for rung in RUNGS:
            r = subprocess.run(['python3', '-I', GEN + '/gen_fexcut.py', chunk, cid, out, '--mod', mod,
                                '--data', DATA, '--cells', CELLMOD, '--cellns', CELLNS, '--cellname', cellname,
                                '--chartJ', chartJ, '--chartF', chartF, '--sys', SYS, '--tidx', str(TIDX),
                                '--tabns', DNS, '--opens', DNS + '.Tab',
                               ] + (['--egroup', os.environ['LCUT_EGROUP']] if os.environ.get('LCUT_EGROUP') else []) + (['--rootb'] if ROOTB else []) + (['--ceil', CEIL] if CEIL else []) + rung + (['--chunk', os.environ['LCUT_CHUNK']] if os.environ.get('LCUT_CHUNK') else []) + [
                                '--stats', '%s/%s.json' % (WORK, base)] + (['--plant', a.plant] if a.plant else []),
                               capture_output=True, text=True)
            if r.returncode != 2:
                break
        tg = time.time() - t0
        if r.returncode != 0:
            open('%s/%s.fail' % (STATE, tag), 'w').write('GEN\n' + r.stdout[-3000:] + r.stderr[-3000:])
            m2 = re.search(r'"stats": (\{[^}]*\})', r.stdout)
            if r.returncode == 2 and m2 and not HEAVY and not a.plant:
                st = json.loads(m2.group(1))
                with open(HLIST, 'a') as fh:
                    fh.write('%s boxes=%d fail=%d maxdepth=%d\n' % (cid, st['boxes'], st['fail'], st['maxdepth']))
            continue
        if POLE:
            subprocess.run(['python3', '-I', GEN + '/../jaswal_pole/to_pole.py', out], check=True, capture_output=True)
        sd = '%s/split_%s' % (WORK, base); os.makedirs(sd, exist_ok=True)
        for f in glob.glob(sd + '/*.lean'): os.remove(f)
        senv = dict(os.environ)
        if HEAVY: senv.setdefault('LCUT_TCHUNK', '150')
        # two- and three-sweep cells: the grouped _Q module (all kernel checks) peaked at 11.8 GB and was killed on
        # F22_5 T000_0mm_j01_c0, so their checks get one module each
        if cid.split('_')[1].count('m') >= 2: senv['LCUT_QGROUP'] = '0'  # heavy trees: 1000+ leaf checks, one _T module ran over an hour
        subprocess.run(['python3', '-I', GEN + '/split_cell.py', out, sd, mod], check=True, capture_output=True, env=senv)
        files = sorted(glob.glob(sd + '/*.lean'))
        order = [f for f in files if f.endswith('_D.lean')] + [f for f in files if re.search(r'_P\d+\.lean$', f)] + \
                [f for f in files if re.search(r'_T\d*\.lean$', f)] + [f for f in files if re.search(r'_Q\w*\.lean$', f)] + \
                [sd + '/' + base + '.lean']
        for f in glob.glob('%s/%s*.lean' % (DIR, base)): os.remove(f)
        for f in order: subprocess.run(['cp', f, DIR + '/'], check=True)
        mods = ['%s.Cut.%s.%s' % (B, DATA, os.path.basename(f)[:-5]) for f in order]
        rb = subprocess.run(['bash', GEN + '/build_seq.sh'] + mods, capture_output=True, text=True)
        ok = all((' rc=0 ' in l) for l in rb.stdout.strip().split('\n') if l.startswith(B)) and \
            len([l for l in rb.stdout.split('\n') if l.startswith(B)]) == len(mods)
        rec = dict(cid=cid, gen_s=round(tg), build=rb.stdout.strip().split('\n'),
                   sha={os.path.basename(f): sha(f) for f in order},
                   stats=json.load(open('%s/%s.json' % (WORK, base)))['stats'])
        rec['ceil'] = 'nets' in rec['stats']
        if ok:
            subprocess.run(['tar', 'czf', '%s/mods/%s.tgz' % (STATE, tag), '-C', DIR] + [os.path.basename(f) for f in order], check=True)
            json.dump(rec, open('%s/%s.done' % (STATE, tag), 'w'))
            try:
                if GIT:
                    own_claim()
                    git_save(tag)
                elif SAVETAR:
                    own_claim()
                    os.makedirs(SAVE, exist_ok=True)
                    subprocess.run(['tar', 'rf', SAVETAR, '-C', STATE, tag + '.done', 'mods/%s.tgz' % tag], check=True)
            except BaseException as e:  # a failed save (or a lost claim) must never leave a cell marked done: drop the marker and stop
                os.remove('%s/%s.done' % (STATE, tag))
                print('SAVE FAILED %s: %s' % (tag, e), flush=True)
                sys.exit(4)
            # the cell is saved (STATE/mods tgz, and the shared tar if any): drop its sources and build outputs, which
            # filled a container's disk after ~250 cells (~28 GB of K* oleans/IR); LCUT_KEEP=1 keeps them
            if os.environ.get('LCUT_KEEP') != '1':
                rel = os.path.relpath(DIR, ATL)
                pats = ['%s/%s.lean' % (DIR, base), '%s/%s_*.lean' % (DIR, base)]
                for sub in ('lib/lean', 'ir'):
                    pats += ['%s/.lake/build/%s/%s/%s.*' % (ATL, sub, rel, base), '%s/.lake/build/%s/%s/%s_*' % (ATL, sub, rel, base)]
                for pat in pats:
                    for f in glob.glob(pat): os.remove(f)
                shutil.rmtree(sd, ignore_errors=True)
                if os.path.exists(out): os.remove(out)
        else:
            open('%s/%s.fail' % (STATE, tag), 'w').write(json.dumps(rec) + '\n' + rb.stdout[-4000:])
            if not HEAVY and not a.plant:  # a build failure (e.g. killed for memory) is rerun by the heavy pass
                with open(HLIST, 'a') as fh:
                    fh.write('%s build-fail\n' % cid)
        print(tag, 'OK' if ok else 'FAIL', round(time.time() - t0), 's', rec['stats'], flush=True)
