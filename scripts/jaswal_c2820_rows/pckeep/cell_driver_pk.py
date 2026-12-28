#!/usr/bin/env python3
"""Restart-proof driver for the cut cells of one triple type of a 28-20 root(b) file (F28_20_m6/7/8).
Port of scripts/jaswal_t2a_cut/cell_driver.py (same markers and layout).
For each cell in the dump chunks (project folder), unless its done-marker exists:
generate (gen_fexcut.py) -> split (split_cell.py) -> build one module at a time (build_seq.sh),
then write the marker  STATE/<cid>.done  with the sha256 of every module it built, and copy the
modules (tar.gz) to STATE/mods/<cid>.tgz. A cell that fails writes STATE/<cid>.fail with the log.
Each cell is a few minutes; a restart loses at most the cell in flight.
usage: cell_driver.py FILE TYPE [--only CID] [--limit N] [--big skip|only|all]
Env: ATLAS (checkout), R2820_ROOT (persistent state: dump/, cells/), R2820_WORK (scratch).

cell_driver_pk.py (c2820 pckeep kit): cell_driver.py of 837y4h b8650dfd2 plus a search/build split, so the long
box searches of the PC_KEEP cells can run side by side and the Lean builds one at a time:
  --gen-only   run the precision ladder (gen_fexcut.py) only; on success write WORK/<base>.gen.ok (JSON: gargs,
               sha256 of the dump chunk and of the generated module, gen_s) and stop before the split; no ledger.
               A cell whose marker already matches is skipped (a restarted gen lane does not search again).
Builds go through build_par.sh: R2820_TPAR=N builds the _T modules N at a time (default 1 = build_seq.sh).
  --reuse-gen  if WORK/<base>.gen.ok exists and its dump and module sha256 equal the files on disk, skip the ladder
               and go on from the split with that module (a mismatch or no marker: run the ladder as usual).
The generator kit (gen_fexcut.py, split_cell.py, build_seq.sh, ledger.py) is R2820_GEN (default: the directory
of this file)."""
import sys, os, re, glob, gzip, subprocess, hashlib, json, time, argparse
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('typ')
ap.add_argument('--only', default=''); ap.add_argument('--limit', type=int, default=10**9)
ap.add_argument('--plant', default='')
ap.add_argument('--dump', default='')
ap.add_argument('--gen-only', action='store_true'); ap.add_argument('--reuse-gen', action='store_true')
ap.add_argument('--big', choices=['skip', 'only', 'all'], default='skip')  # 3-sweep (mmm) cells
a = ap.parse_args()
F, T = a.file, a.typ
TIDX = {'000': 0, '001': 1, '011': 2, '111': 3}[T]
ROOT = os.environ.get('R2820_ROOT', '/mnt/project-files/board-1215-sidework/BB7-rootb/c2820')
DUMP = '%s/dump/%s/%s' % (ROOT, F, T)
STATE = '%s/cells/%s/%s' % (ROOT, F, T)
os.makedirs(STATE, exist_ok=True)
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
GEN = os.environ.get('R2820_GEN') or os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, GEN)
import ledger  # done-records and module tarballs: local outbox, flushed as one tar per batch
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells'
DATA = F
SYS = ''
DIR = '%s/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cells/%s' % (ATL, DATA)
CELLMOD = '%s.%s.Cut.L%s' % (B, DATA, T)
CELLNS = 'D4Packing.CasePairs.RootB.Cells.%s.L%s' % (DATA, T)
WORK = '%s/cells/%s_%s' % (os.environ.get('R2820_WORK', '/home/user/w'), F, T); os.makedirs(WORK, exist_ok=True)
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
        if ledger.is_done(F, T, tag) and not a.only: continue
        if os.path.exists('%s/%s.big' % (STATE, tag)) and a.big != 'only' and not a.only: continue
        if n >= a.limit: sys.exit(0)
        n += 1
        m = re.match(r'T(\d{3})_([0hm]{3})_j(n|\d+)_c(\d+)$', cid)
        Fs, Js, k = m.group(2), m.group(3), m.group(4)
        # the PC (`only`): three-free cells, full-box cells, and every cell a cloud worker handed over with .big
        if a.big == 'only' and Fs != 'mmm' and not (Fs == '000' and Js == 'n') and not a.only \
                and not os.path.exists('%s/%s.big' % (STATE, tag)): continue
        if a.big == 'skip' and Fs == '000' and Js == 'n' and not a.only:
            # full-box charts: trees pass 200k boxes (m8 T000_000_jn_c0), so they go to the PC directly
            open('%s/%s.big' % (STATE, tag), 'w').write('full-box chart: tree over 200k boxes\n'); continue
        if a.big == 'skip' and Fs == 'mmm' and not a.only:
            # 3-sweep cells bind 28^3 pieces: their modules need ~13.5 GB, past this container
            open('%s/%s.big' % (STATE, tag), 'w').write('needs a machine with more than 16 GB\n'); continue
        cellname = 'c%s_j%s_%s' % (Fs, Js, k)
        chartJ = '∅' if Js == 'n' else '{%s}' % ', '.join(Js)
        chartF = '![%s]' % ', '.join(FM[c] for c in Fs)
        base = 'K' + cid[1:] + ('_' + a.plant if a.plant else '')
        mod = '%s.%s.%s' % (B, DATA, base)
        t0 = time.time()
        out = '%s/%s.lean' % (WORK, base)
        # precision ladder: the 28-20 rows touch their bounds at chart vertices to ~1e-10..1e-14 relative, so a
        # root that rounds the vertex below 0 never closes; try the cheaper root first (R2820_GENARGS: ';'-separated)
        mk = '%s/%s.gen.ok' % (WORK, base)
        reused = False
        if (a.reuse_gen or a.gen_only) and os.path.exists(mk) and os.path.exists(out) and os.path.exists('%s/%s.json' % (WORK, base)):
            g = json.load(open(mk))
            if g['dump_sha'] == sha(chunk) and g['out_sha'] == sha(out):
                reused = True; r = subprocess.CompletedProcess([], 0, '', ''); t0 -= g['gen_s']
                print(tag, 'REUSE-GEN', g['gargs'], flush=True)
            else:
                print(tag, 'gen.ok does not match the files: running the ladder', flush=True)
        for gargs in ([] if reused else os.environ.get('R2820_GENARGS', '--Bp 64 --Br 48;--Bp 96 --Br 64 --depth 96 --maxboxes 60000').split(';')):
          r = subprocess.run(['python3', '-I', GEN + '/gen_fexcut.py', chunk, cid, out, '--mod', mod,
                            '--data', DATA, '--cells', CELLMOD, '--cellns', CELLNS, '--cellname', cellname,
                            '--chartJ', chartJ, '--chartF', chartF, '--tidx', str(TIDX),
                            '--stats', '%s/%s.json' % (WORK, base)] + (['--plant', a.plant] if a.plant else []) + gargs.split(),
                           capture_output=True, text=True)
          if r.returncode == 0:
              break
        tg = time.time() - t0
        if r.returncode != 0:
            open('%s/%s.fail' % (STATE, tag), 'w').write('GEN\n' + r.stdout[-3000:] + r.stderr[-3000:]); continue
        if a.gen_only and reused:
            continue   # this search is already done (restart-safe gen lanes)
        if a.gen_only:
            json.dump(dict(gargs=gargs, dump_sha=sha(chunk), out_sha=sha(out), gen_s=round(tg)), open(mk + '.part', 'w'))
            os.replace(mk + '.part', mk)
            print(tag, 'GEN-OK', round(tg), 's', json.load(open('%s/%s.json' % (WORK, base)))['stats'], flush=True)
            continue
        sd = '%s/split_%s' % (WORK, base); os.makedirs(sd, exist_ok=True)
        for f in glob.glob(sd + '/*.lean'): os.remove(f)
        heavy = Fs.count('m') >= 2
        # two-sweep cells: optionally one module per decide check and smaller piece groups (R2820_HEAVYSPLIT=1). Off
        # by default: the extra ~60 module start-ups cost ~25 min a cell, and the one module seen too big alone
        # (Qhelev, 13.2 GB) is a single check that no split shrinks; such cells go to the PC (.big)
        fine = heavy and os.environ.get('R2820_HEAVYSPLIT', '0') == '1'
        senv = dict(os.environ, R2820_QGROUP='0', R2820_PBUDGET='8000000') if fine else os.environ
        subprocess.run(['python3', '-I', GEN + '/split_cell.py', out, sd, mod], check=True, capture_output=True, env=senv)
        files = sorted(glob.glob(sd + '/*.lean'))
        order = [f for f in files if f.endswith('_D.lean')] + [f for f in files if re.search(r'_P\d+\.lean$', f)] + \
                [f for f in files if re.search(r'_T\d*\.lean$', f)] + [f for f in files if re.search(r'_Q\w*\.lean$', f)] + \
                [sd + '/' + base + '.lean']
        for f in glob.glob('%s/%s*.lean' % (DIR, base)): os.remove(f)
        for f in order: subprocess.run(['cp', f, DIR + '/'], check=True)
        mods = ['%s.%s.%s' % (B, DATA, os.path.basename(f)[:-5]) for f in order]
        rb = subprocess.run(['bash', os.path.dirname(os.path.abspath(__file__)) + '/build_par.sh'] + mods, capture_output=True, text=True,
                            env=dict(os.environ, R2820_GEN=GEN, R2820_HEAVY='1' if Fs.count('m') >= 2 else '0'))
        ok = all((' rc=0 ' in l) for l in rb.stdout.strip().split('\n') if l.startswith(B)) and \
            len([l for l in rb.stdout.split('\n') if l.startswith(B)]) == len(mods)
        rec = dict(cid=cid, gen_s=round(tg), build=rb.stdout.strip().split('\n'),
                   sha={os.path.basename(f): sha(f) for f in order},
                   stats=json.load(open('%s/%s.json' % (WORK, base)))['stats'])
        if ok:
            tg_ = '%s/%s.tgz.tmp' % (ledger.OUT, tag)
            subprocess.run(['tar', 'czf', tg_, '-C', DIR] + [os.path.basename(f) for f in order], check=True)
            ledger.put(F, T, tag, rec, tg_)
            if os.path.exists('%s/%s.fail' % (STATE, tag)): os.remove('%s/%s.fail' % (STATE, tag))
        else:
            oom = 'code 137' in rb.stdout or 'code 247' in rb.stdout or 'killed (137)' in rb.stdout
            if heavy and oom and not a.only and a.big != 'only':
                # out of memory alone in the container: hand the cell to the PC (work.py `only` mode picks up .big)
                open('%s/%s.big' % (STATE, tag), 'w').write('OOM in a 15 GB container\n' + json.dumps(rec) + '\n' + rb.stdout[-2000:])
                if os.path.exists('%s/%s.fail' % (STATE, tag)): os.remove('%s/%s.fail' % (STATE, tag))
            else:
                open('%s/%s.fail' % (STATE, tag), 'w').write(json.dumps(rec) + '\n' + rb.stdout[-4000:])
        print(tag, 'OK' if ok else 'FAIL', round(time.time() - t0), 's', rec['stats'], flush=True)
        nf = ledger.flush()
        if nf: print('FLUSH', nf, 'cells', flush=True)
if not a.gen_only:
    nf = ledger.flush(force=True)
    if nf: print('FLUSH', nf, 'cells', flush=True)
