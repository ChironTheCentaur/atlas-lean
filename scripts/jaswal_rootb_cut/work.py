#!/usr/bin/env python3
"""Restart-proof, shardable batch for the 28-20 root(b) cut cells.

The work is cut into UNITS = (file, type, chunk of CH cells, in the cell table's order). Worker K of N
takes the units whose running index is K mod N, over the files and types given. Per unit:
  1. dump the chunk's Bernstein data (Lean, `DumpCell.lean`) into ROOT/dump/<file>/<type>/cLLL.tsv.gz,
     unless present (it counts only once renamed into place);
  2. run cell_driver.py on that chunk (one cell = generate, split, build module by module; a cell counts
     only once ROOT/cells/<file>/<type>/<cid>.done exists, with sha256 of every module and a tarball);
  3. when every cell of the chunk has a marker, write cLLL.complete and delete the dump (it is ~20 MB per
     cell; the PC re-dumps the cells it builds with DUMP_ONLY).
Every step is under an hour (a chunk of 8 dumps in ~5 min; a light cell is ~16 min with the 12-24 kit). After a restart, rerun the
same command: finished units and cells are skipped, at most the cell in flight is redone.
usage: work.py K N BIG(skip|only|all) FILE:TYPE[,TYPE..] ...   e.g. work.py 0 1 skip F28_20_m8:000,001
BIG=only (the PC): one unit per three-free-mark cell (cid T<ttt>_mmm_j<J>_c<k>), dumped alone.
Env: ATLAS, R2820_ROOT (persistent: project folder), R2820_WORK (scratch), R2820_CH (default 8)."""
import sys, os, json, gzip, glob, subprocess
K, N, BIG = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
GEN = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get('R2820_ROOT', '/mnt/project-files/board-1215-sidework/BB7-rootb/c2820')
WORK = os.environ.get('R2820_WORK', '/home/user/w')
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
CH = int(os.environ.get('R2820_CH', '8'))
os.environ.setdefault('R2820_ROOT', ROOT); os.environ.setdefault('R2820_WORK', WORK); os.environ.setdefault('ATLAS', ATL)
sys.path.insert(0, GEN)
import ledger  # noqa: E402
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']
B = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells'
TI = {'000': 0, '001': 1, '011': 2, '111': 3}
units = []
for arg in sys.argv[4:]:
    F, ts = arg.split(':')
    for T in ts.split(','):
        n = sum(c['ncells'] for c in json.load(open('%s/cells/%s_L%s.json' % (GEN, F, T)))['charts'])
        if BIG == 'only':  # three-free-mark cells only: one unit per cell, dumped alone (DUMP_ONLY)
            for c in json.load(open('%s/cells/%s_L%s.json' % (GEN, F, T)))['charts']:
                # plus the full-box charts c000_jn (one per file and type): their trees pass 200k boxes
                if c['cid'].startswith('cmmm') or c['cid'] == 'c000_jn':
                    for k in range(c['ncells']):
                        units.append((F, T, 'T%s_%s_%s_c%d' % (T, c['cid'][1:4], c['cid'].split('_')[1], k), None))
            # plus every cell a cloud worker handed over with a .big marker (two-sweep cells OOM in 15 GB)
            have = set(u[2] for u in units if u[0] == F and u[1] == T)
            for b in sorted(glob.glob('%s/cells/%s/%s/T*.big' % (ROOT, F, T))):
                cid = os.path.basename(b)[:-4]
                if cid not in have:
                    units.append((F, T, cid, None))
            continue
        for lo in range(0, n, CH):
            units.append((F, T, lo, min(lo + CH, n)))
SPLIT = os.environ.get('R2820_SPLIT')  # a frozen split from make_split.py (unit key -> worker index)
if SPLIT:
    own = json.load(open(SPLIT)); assert own['N'] == N, 'split file is for %d workers' % own['N']
    own = own['own']
    mine = [u for i, u in enumerate(units) if own.get('%s:%s:%s' % (u[0], u[1], ('c%03d' % u[2]) if u[3] is not None else u[2]), i % N) == K]
else:
    mine = [u for i, u in enumerate(units) if i % N == K]
if os.environ.get('R2820_UNITS'):  # restrict to these unit tags (cLLL or cids), e.g. for a planted check
    keep = set(os.environ['R2820_UNITS'].split(','))
    mine = [u for u in mine if (('c%03d' % u[2]) if u[3] is not None else u[2]) in keep]
print('worker %d/%d: %d of %d units' % (K, N, len(mine), len(units)), flush=True)
if os.environ.get('R2820_DRY'):
    print(mine); sys.exit(0)

def cids_of(chunk):
    out = []
    with gzip.open(chunk, 'rt') as fh:
        for line in fh:
            p = line.split('\t', 2)
            if len(p) > 2 and p[1] == 'OK':
                out.append(p[0])
    return out

for F, T, lo, hi in mine:
    D = '%s/dump/%s/%s' % (ROOT, F, T); S = '%s/cells/%s/%s' % (ROOT, F, T)
    os.makedirs(D, exist_ok=True); os.makedirs(S, exist_ok=True)
    tag = ('c%03d' % lo) if hi is not None else lo
    if os.path.exists('%s/%s.complete' % (D, tag)):
        continue
    chunk = '%s/%s.tsv.gz' % (D, tag)
    # the project folder refuses files over ~512 MB: a chunk bigger than 450 MB gz stays in WORK (lost on a
    # restart, then re-dumped; from shard 3's patch)
    lchunk = '%s/dump_%s_%s_%s.tsv.gz' % (WORK, F, T, tag)
    if not (os.path.exists(chunk) and os.path.getsize(chunk) > 0) and os.path.exists(lchunk) and os.path.getsize(lchunk) > 0:
        chunk = lchunk
    if not (os.path.exists(chunk) and os.path.getsize(chunk) > 0):
        os.makedirs(ATL + '/scratch', exist_ok=True)
        src = open(GEN + '/DumpCell.lean').read().replace('CELLIMPORT', '%s.%s.Cut.L%s' % (B, F, T)) \
            .replace('CELLNS', 'D4Packing.CasePairs.RootB.Cells.%s.L%s' % (F, T)) \
            .replace('TYPEIDX', str(TI[T])).replace('DATAMOD', F)
        lf = '%s/scratch/Dump_%s_%s.lean' % (ATL, F, T); open(lf, 'w').write(src)
        tmp = '%s/tmp_%s_%s_%s.tsv' % (WORK, F, T, lo)
        env = dict(os.environ, DUMP_LO=str(lo), DUMP_HI=str(hi), DUMP_OUT=tmp) if hi is not None else \
            dict(os.environ, DUMP_ONLY=lo, DUMP_OUT=tmp)
        r = subprocess.run(['python3', '-I', GEN + '/memslot.py', '6', '--', 'lake', 'env', 'lean', '--run', lf], cwd=ATL, env=env, capture_output=True, text=True)
        if r.returncode != 0 or not open(tmp).read().rstrip().split('\n')[-1].startswith('END'):
            print('DUMPFAIL', F, T, lo, r.stdout[-500:], r.stderr[-500:], flush=True); continue
        subprocess.run('gzip -c %s > %s.part && mv %s.part %s && rm %s' % (tmp, lchunk, lchunk, lchunk, tmp), shell=True, check=True)
        if os.path.getsize(lchunk) < 450 * 2**20 and os.environ.get('R2820_DUMPLOCAL', '1') != '1':  # 12-25: project folder full, dumps stay local
            subprocess.run('cp %s %s.part && mv %s.part %s && rm %s' % (lchunk, chunk, chunk, chunk, lchunk), shell=True, check=True)
        else:
            chunk = lchunk
    subprocess.run(['python3', '-I', GEN + '/cell_driver.py', F, T, '--dump', chunk, '--big', BIG])
    cids = cids_of(chunk)
    ds = ledger.done_set()
    # a .big cell is handed over (cloud) or the very target (`only`, the PC): it counts as left only on the PC
    left = [c for c in cids if not ledger.is_done(F, T, c, ds) and (BIG == 'only' or not os.path.exists('%s/%s.big' % (S, c)))]
    if not left:
        open('%s/%s.complete' % (D, tag), 'w').write(json.dumps(dict(cells=cids)) + '\n')
        os.remove(chunk)
    print('UNIT', F, T, tag, 'left', len(left), flush=True)
print('ALLDONE worker', K, N, flush=True)
