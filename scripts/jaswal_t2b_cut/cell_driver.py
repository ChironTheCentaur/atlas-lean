#!/usr/bin/env python3
"""Restart-proof driver for the cut cells of one chord file of T2b (any type with a C<TYPE>.lean, file set up by init_file.py).
For each cell, unless STATE/<cid>.done exists: dump its Bernstein data (DumpCell.lean.in, one cell at a time) ->
gen_fexcut.py -> split_cell.py -> build_seq.sh (one module at a time) -> append <cid>.done (sha256, wall and peak RSS of
every module) and mods/<cid>.tgz to STATE. A failed cell leaves <cid>.fail with the log and is retried by the next run.
A restart loses at most the cell in flight. Cells already done elsewhere are unpacked into the checkout and skipped.

usage: cell_driver.py FILE TYPE [--shard K/N] [--only CID,..] [--plant leaf|field] [--big skip|only|all] [--restore]
  --shard K/N  (drivers in ONE container need no shards: they lock cells) the cells with index = K mod N (disjoint by construction: give each container its own K)
  --big        three-sweep (mmm_j012) cells: skip them, run only them, or run all (default). They need more than
               14 GB; when the file has a SideTab (`--side`), its boxes replace them and they are never run
  --side       run the boxes of SideTab (all sides tight, in the sums of marks) in place of the cells
  --gen        only dump and search (price a file before building it); writes nothing to STATE
  --restore    only unpack the finished cells into the checkout
Env: ATLAS (checkout), T2BCUT_STATE (persistent dir), T2BCUT_WORK (scratch), T2BCUT_GENARGS (';'-separated rungs)."""
import sys, os, re, glob, subprocess, hashlib, json, time, argparse, shutil, fcntl
ap = argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('typ')
ap.add_argument('--shard', default='0/1'); ap.add_argument('--only', default=''); ap.add_argument('--plant', default='')
ap.add_argument('--big', choices=['skip', 'only', 'all'], default='all'); ap.add_argument('--restore', action='store_true')
ap.add_argument('--side', action='store_true')
ap.add_argument('--gen', action='store_true')
a = ap.parse_args()
F, T = a.file, a.typ
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
STATE = '%s/%s/%s' % (os.environ.get('T2BCUT_STATE', '/mnt/project-files/board-1215-sidework/BB7-T2b/cut-cells'), F, T)
WORK = '%s/%s_%s' % (os.environ.get('T2BCUT_WORK', os.path.expanduser('~/t2bcut-work')), F, T)
os.makedirs(STATE + '/mods', exist_ok=True); os.makedirs(WORK, exist_ok=True)
GEN = os.path.dirname(os.path.abspath(__file__))
REL = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2b/Cut/' + F
DIR, B = ATL + '/' + REL, REL.replace('/', '.')
CNS = 'D4Packing.CasePairs.T2b.Cut.' + F
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin:') + os.environ['PATH'], ATLAS=ATL,
           T2BCUT_QGROUP=os.environ.get('T2BCUT_QGROUP', '1'), T2BCUT_PBUDGET=os.environ.get('T2BCUT_PBUDGET', '24000000'))
RUNGS = os.environ.get('T2BCUT_GENARGS', '--Bp 64 --Br 48 --maxboxes 30000;--Bp 96 --Br 64 --depth 96 --maxboxes 600000').split(';')
NCLS = len(re.search(r'def hF : List ℤ := \[([^\]]*)\]', open(ATL + '/' + REL.replace('Cut/' + F, 'Data/' + F) + '.lean').read()).group(1).split(','))
_ts = re.search(r'^  ts := \[(.*?)\]', open(ATL + '/' + REL.replace('Cut/' + F, 'Data/' + F) + '.lean').read(), re.M | re.S).group(1)
TIDX = [''.join(m) for m in re.findall(r'\(\((\d) : Fin \d\), \((\d) : Fin \d\), \((\d) : Fin \d\)\)', _ts)].index(T)  # place of the type in the file
FM = {'0': 'some false', 'h': 'some true', 'm': 'none'}


def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def cells():
    if a.side: return ['T%s_side_c%d' % (T, i) for i in range(4)]
    src = open('%s/C%s.lean' % (DIR, T)).read()
    return ['T%s_%s_c%s' % (T, m.group(1), m.group(2)) for m in re.finditer(r'^def c([0hm]{3}_j(?:n|\d+))_(\d+) : Cell', src, re.M)]


def dump(cid):
    """the cell's exact Bernstein data, printed by Lean; kept until the cell is done"""
    f = '%s/%s.tsv' % (WORK, cid)
    KEY = DIR + ('/SideTab.lean' if a.side else '/C%s.lean' % T)
    if os.path.exists(f) and sha(KEY) == open(f + '.sha').read(): return f
    src = open(GEN + ('/DumpSide.lean.in' if a.side else '/DumpCell.lean.in')).read()
    for k, v in dict(DATAMOD=F, CELLIMPORT='%s.C%s' % (B, T), CELLNS='%s.C%s' % (CNS, T), TYPEIDX=str(TIDX), TYPENAME=T).items():
        src = src.replace(k, v)
    open('%s/Dump_%s.lean' % (WORK, cid), 'w').write(src)
    r = subprocess.run(['python3', '-I', GEN + '/memslot.py', '6', '--', 'lake', 'env', 'lean', '--run', '%s/Dump_%s.lean' % (WORK, cid)],
                       cwd=ATL, env=dict(ENV, DUMP_ONLY=cid, DUMP_OUT=f + '.part'), capture_output=True, text=True)
    if r.returncode or not subprocess.run(['tail', '-c', '40', f + '.part'], capture_output=True, text=True).stdout.count('END'):
        raise RuntimeError('DUMP rc=%d\n%s' % (r.returncode, (r.stdout + r.stderr)[-2000:]))
    os.replace(f + '.part', f); open(f + '.sha', 'w').write(sha(KEY))
    return f


def fail(tag, txt):
    open('%s/%s.fail' % (STATE, tag), 'w').write(txt); print(tag, 'FAIL', txt[:300].replace('\n', ' | '), flush=True)


K, N = map(int, a.shard.split('/'))
for i, cid in enumerate(cells()):
    big = '_mmm_j012_' in cid
    if (a.only and cid not in a.only.split(',')) or (not a.only and i % N != K) or \
            (a.big == 'skip' and big) or (a.big == 'only' and not big): continue
    tag = cid + ('_' + a.plant if a.plant else '')
    if os.path.exists('%s/%s.done' % (STATE, tag)):
        subprocess.run(['tar', 'xzf', '%s/mods/%s.tgz' % (STATE, tag), '-C', DIR, '--skip-old-files'], check=True)
        print(tag, 'already done, restored', flush=True); continue
    if a.restore: continue
    if not a.gen:   # several drivers of one container may share a list: a cell is taken by a lock on WORK
        lk = open('%s/%s.lock' % (WORK, tag), 'a')
        try: fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError: print(tag, 'taken by another driver', flush=True); continue
        if os.path.exists('%s/%s.done' % (STATE, tag)): continue
    if a.side: Fs, Js, k = 'mmm', 'n', cid[-1]
    else: m = re.match(r'T(\d{3})_([0hm]{3})_j(n|\d+)_c(\d+)$', cid); Fs, Js, k = m.group(2), m.group(3), m.group(4)
    base = 'K' + tag[1:]; mod = '%s.%s' % (B, base); out = '%s/%s.lean' % (WORK, base)
    t0 = time.time()
    try: df = dump(cid)
    except RuntimeError as e: fail(tag, str(e)); continue
    t1 = time.time()
    for rung in RUNGS:
        r = subprocess.run(['python3', '-I', GEN + '/gen_fexcut.py', df, cid, out, '--mod', mod, '--data', F,
                            '--cells', '%s.SideTab' % B if a.side else '%s.C%s' % (B, T), '--side', k if a.side else '-1', '--cellns', '%s.C%s' % (CNS, T), '--cellname', 'c%s_j%s_%s' % (Fs, Js, k),
                            '--chartJ', '∅' if Js == 'n' else '{%s}' % ', '.join(Js), '--chartF', '![%s]' % ', '.join(FM[c] for c in Fs),
                            '--sys', 'D4Packing.CasePairs.T2b.sys_' + F, '--tidx', str(TIDX), '--ncls', str(NCLS), '--tabns', 'D4Packing.CasePairs.T2b.' + F,
                            '--opens', 'D4Packing.CasePairs.T2b.Triples.%s.Tab %s' % (F, CNS), '--stats', '%s/%s.json' % (WORK, base)] +
                           rung.split() + (['--plant', a.plant] if a.plant else []), capture_output=True, text=True, env=ENV)
        print(tag, 'gen', rung, 'rc', r.returncode, round(time.time() - t1), 's', r.stdout[-300:].strip(), flush=True)
        if r.returncode != 2: break
    if a.gen: print(tag, 'GENONLY', 'rc', r.returncode, flush=True); continue
    if r.returncode: fail(tag, 'GEN\n' + r.stdout[-3000:] + r.stderr[-3000:]); continue
    t2 = time.time()
    sd = '%s/split_%s' % (WORK, base); shutil.rmtree(sd, ignore_errors=True); os.makedirs(sd)
    st = json.load(open('%s/%s.json' % (WORK, base)))['stats']
    env = dict(ENV, T2BCUT_HEAVY='1' if Fs.count('m') >= 2 and not a.side else '0', T2BCUT_TCHUNK='150')
    if big: env['T2BCUT_QGROUP'] = '0'
    subprocess.run(['python3', '-I', GEN + '/split_cell.py', out, sd, mod], check=True, capture_output=True, env=env)
    key = lambda f: (0 if f.endswith('_D.lean') else 1 if re.search(r'_P\d+\.lean$', f) else 2 if re.search(r'_T\d*\.lean$', f)
                     else 3 if re.search(r'_Q\w*\.lean$', f) else 4, f)
    order = sorted(glob.glob(sd + '/*.lean'), key=key)
    for f in glob.glob('%s/%s*.lean' % (DIR, base)):
        if re.match(re.escape(base) + r'(_[DPTQ]\w*)?\.lean$', os.path.basename(f)): os.remove(f)
    for f in order: shutil.copy(f, DIR)
    mods = ['%s.%s' % (B, os.path.basename(f)[:-5]) for f in order]
    rb = subprocess.run(['bash', GEN + '/build_seq.sh'] + mods, capture_output=True, text=True, env=env)
    got = [l for l in rb.stdout.split('\n') if l.startswith(B)]
    rec = dict(cid=cid, dump_s=round(t1 - t0), gen_s=round(t2 - t1), build_s=round(time.time() - t2), build=rb.stdout.strip().split('\n'),
               sha={os.path.basename(f): sha(f) for f in order}, stats=st)
    if len(got) == len(mods) and all(' rc=0 ' in l for l in got):
        subprocess.run(['tar', 'czf', '%s/mods/%s.tgz' % (STATE, tag), '-C', DIR] + [os.path.basename(f) for f in order], check=True)
        json.dump(rec, open('%s/%s.done' % (STATE, tag), 'w'))
        if os.path.exists('%s/%s.fail' % (STATE, tag)): os.remove('%s/%s.fail' % (STATE, tag))
        if not a.plant: os.remove(df)
        print(tag, 'OK', rec['dump_s'], rec['gen_s'], rec['build_s'], 's', st, flush=True)
    else: fail(tag, '\n'.join(rec['build'][-14:]) + '\n' + json.dumps(rec))
print('SHARDDONE', a.shard, flush=True)
