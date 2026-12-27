#!/usr/bin/env python3
"""Split the ledger's cells into N helper shares of about equal recorded build time (longest first, greedy).

usage: plan_2820.py LEDGER_DIR N OUT_DIR [--skip FILE]
Writes OUT_DIR/share_<k>.txt (lines '<file> <type> <cid>') and OUT_DIR/plan.txt (seconds and cells per share). The
time of a cell is the sum of the seconds on its own ledger build lines (no number typed). Checks that the shares are
disjoint and their union is the ledger minus the skip list, as sets.
"""
import glob, json, os, re, sys
LED, N, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
SKIP = set(tuple(l.split()[:3]) for l in open(sys.argv[sys.argv.index('--skip') + 1]) if l.strip()) if '--skip' in sys.argv else set()
recs = {}
for fn in glob.glob(LED + '/*.jsonl'):
    for line in open(fn):
        if line.strip():
            r = json.loads(line); k = (r['file'], r['type'], r['cid']); assert k not in recs; recs[k] = r
sec = lambda r: sum(int(m.group(1)) for b in r['build'] for m in [re.search(r' (\d+)s ', b + ' ')] if m)
todo = sorted((k for k in recs if k not in SKIP), key=lambda k: (-sec(recs[k]), k))
sh = [[0, []] for _ in range(N)]
for k in todo:
    t = min(sh, key=lambda x: x[0]); t[0] += sec(recs[k]); t[1].append(k)
allk = [k for _, ks in sh for k in ks]
assert len(allk) == len(set(allk)) and set(allk) == set(recs) - SKIP
os.makedirs(OUT, exist_ok=True)
with open(OUT + '/plan.txt', 'w') as P:
    for i, (t, ks) in enumerate(sh):
        open('%s/share_%d.txt' % (OUT, i), 'w').write(''.join('%s %s %s\n' % k for k in sorted(ks)))
        P.write('share %d cells %d seconds %d hours %.1f\n' % (i, len(ks), t, t / 3600))
    P.write('total cells %d skipped %d\n' % (len(allk), len(SKIP & set(recs))))
print(open(OUT + '/plan.txt').read())
