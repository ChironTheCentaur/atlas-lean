#!/usr/bin/env python3
"""Freeze a new worker split (12 -> NEW workers) without moving any started unit.
A unit (file, type, chunk of CH cells, as in work.py) that has been touched -- its dump exists, or any of its
cells has a done record, a .big or a .fail marker -- but is not .complete keeps its old owner (index i mod OLD),
so the cell in flight stays on its container (where lake reuses the built modules after a restart). Every
untouched unit goes, in order, to the index with the fewest open units. Writes ROOT/split<NEW>.json {N, own: {F:T:tag: k}};
work.py uses it when R2820_SPLIT points at it.
usage: make_split.py OLD NEW FILE:TYPE[,TYPE..] ...      (same file list, same order as the workers)"""
import sys, os, json, glob
GEN = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, GEN)
import ledger
OLD, NEW = int(sys.argv[1]), int(sys.argv[2])
ROOT = os.environ['R2820_ROOT']; CH = int(os.environ.get('R2820_CH', '8'))
ds = ledger.done_set()
units = []
for arg in sys.argv[3:]:
    F, ts = arg.split(':')
    for T in ts.split(','):
        cs = []
        for c in json.load(open('%s/cells/%s_L%s.json' % (GEN, F, T)))['charts']:
            cs += ['T%s_%s_%s_c%d' % (T, c['cid'][1:4], c['cid'].split('_')[1], k) for k in range(c['ncells'])]
        for lo in range(0, len(cs), CH):
            units.append((F, T, 'c%03d' % lo, cs[lo:lo + CH]))
def touched_(i):
    F, T, tag, cids = units[i]
    D = '%s/dump/%s/%s' % (ROOT, F, T); S = '%s/cells/%s/%s' % (ROOT, F, T)
    return os.path.exists('%s/%s.complete' % (D, tag)) or os.path.exists('%s/%s.tsv.gz' % (D, tag)) or any(
        ledger.is_done(F, T, c, ds) or os.path.exists('%s/%s.big' % (S, c)) or os.path.exists('%s/%s.fail' % (S, c))
        for c in cids)
# a unit in flight with its dump only on the worker's own disk (over 450 MB) looks untouched here: so each old
# worker also keeps the first unit after the last touched one in its old list (at worst it does one extra unit)
tch = [touched_(i) for i in range(len(units))]
nxt = set()
for k in range(OLD):
    idx = [i for i in range(len(units)) if i % OLD == k]
    last = max([j for j, i in enumerate(idx) if tch[i]], default=-1)
    if last + 1 < len(idx): nxt.add(idx[last + 1])
own, kept, dealt, done = {}, 0, 0, 0
open_ = [0] * NEW
for i, (F, T, tag, cids) in enumerate(units):
    D = '%s/dump/%s/%s' % (ROOT, F, T); S = '%s/cells/%s/%s' % (ROOT, F, T)
    key = '%s:%s:%s' % (F, T, tag)
    if os.path.exists('%s/%s.complete' % (D, tag)):
        own[key] = i % OLD; done += 1; continue
    if tch[i] or i in nxt:
        own[key] = i % OLD; kept += 1; open_[i % OLD] += 1
for i, (F, T, tag, cids) in enumerate(units):  # untouched units, in order, each to the least-loaded index
    key = '%s:%s:%s' % (F, T, tag)
    if key not in own:
        k = min(range(NEW), key=lambda j: (open_[j], j)); own[key] = k; open_[k] += 1; dealt += 1
out = '%s/split%d.json' % (ROOT, NEW)
json.dump(dict(N=NEW, old=OLD, own=own), open(out + '.tmp', 'w'), indent=0); os.replace(out + '.tmp', out)
load = [sum(1 for k, v in own.items() if v == j and not os.path.exists('%s/dump/%s/%s/%s.complete' % ((ROOT,) + tuple(k.split(':')))))
        for j in range(NEW)]
print('units %d: complete %d, kept with old owner %d, dealt %d -> %s' % (len(units), done, kept, dealt, out))
print('open units per index:', load)
