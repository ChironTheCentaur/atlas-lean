#!/usr/bin/env python3
"""Cut the PC's 13 ordinary files into cloud shards S1..S5 and the PC remainder, then check the split.

usage: python3 -I make_shards.py [--write] [--plant drop|dup]
Reads ../canonical_charts.tsv. A shard holds whole files minus the big grids that do not fit a 15 GB
cloud container (BIG). The PC keeps 26-25, 27-26, 29-24 and every BIG chart of the other files.
Check (always run, on the written files when --write is not given): the shard files and pc_remainder.tsv
are pairwise disjoint and their union equals the canonical rows of the 13 PC files, compared as sets of
chart names (file, T_cid). Prints SHARDS_OK (exit 0) or SHARDS_BAD (exit 1). --plant corrupts the
in-memory split first (drops one row / duplicates one row) to show the check fails."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
CAN = os.path.join(HERE, '..', 'canonical_charts.tsv')
BIG = {'26x26x13', '26x26x26', '22x22x18'}
PC_FILES = ['26-25', '27-26', '28-25', '28-26', '28-27', '29-24', '29-25', '29-26', '29-27',
            '30-24', '30-25', '30-26', '30-27']
SHARDS = {'S1': ['30-27', '30-26'], 'S2': ['30-25', '30-24'], 'S3': ['29-27', '29-26'],
          'S4': ['29-25', '28-26'], 'S5': ['28-25', '28-27']}
rows = [l.rstrip('\n').split('\t') for l in open(CAN) if l.strip()]
name = lambda r: (r[0], r[1].upper() + '_' + r[6])
pc = [r for r in rows if r[0] in PC_FILES]
split = {s: [r for r in pc if r[0] in fs and r[4] not in BIG] for s, fs in SHARDS.items()}
shard_files = {f for fs in SHARDS.values() for f in fs}
split['pc_remainder'] = [r for r in pc if r[0] not in shard_files or r[4] in BIG]
if '--write' in sys.argv:
    for s, rr in split.items():
        open(os.path.join(HERE, s + '.tsv'), 'w').write(''.join('\t'.join(r) + '\n' for r in rr))
else:
    split = {s: [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, s + '.tsv')) if l.strip()]
             for s in split}
if '--plant' in sys.argv:
    p = sys.argv[sys.argv.index('--plant') + 1]
    if p == 'drop': split['S3'] = split['S3'][1:]
    if p == 'dup': split['S1'] = split['S1'] + split['S2'][:1]
want = {name(r) for r in pc}
seen, dup = set(), set()
for s, rr in split.items():
    for r in rr:
        n = name(r)
        (dup if n in seen else seen).add(n)
bad_grid = [name(r) for s, rr in split.items() if s != 'pc_remainder' for r in rr if r[4] in BIG]
missing, extra = want - seen, seen - want
for s, rr in split.items(): print(s, len(rr), ' '.join(sorted({r[0] for r in rr})))
print('PC files rows', len(want))
if missing or extra or dup or bad_grid or len(want) != len(pc):
    print('SHARDS_BAD missing=%d extra=%d dup=%d big_in_shard=%d' % (len(missing), len(extra), len(dup), len(bad_grid)))
    sys.exit(1)
print('SHARDS_OK %d charts = %s' % (len(want), ' + '.join('%s %d' % (s, len(rr)) for s, rr in split.items())))
