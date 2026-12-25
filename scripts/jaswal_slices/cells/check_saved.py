#!/usr/bin/env python3
"""Read back what run_piece3.sh saved to the project folder before it writes DONE (12-25: the folder is near its
50 GB / 50,000-file cap, and a refused write there can look saved). usage: check_saved.py R TABLE_SRC PIECE_SRC
Checks, from the bytes on disk: R/table.lean and R/piece.lean equal their sources (sha256); the set of cells in
R/done.tsv equals the set in R/cells.list (sets, not sizes) and every done line carries a 64-hex sha; done.tsv's
first line is the #engine header. Exit 0 only if all hold; prints what failed."""
import hashlib, os, re, sys
R, tsrc, psrc = sys.argv[1:4]
bad = []
def sha(p):
    with open(p, 'rb') as f: return hashlib.sha256(f.read()).hexdigest()
for name, src in (('table.lean', tsrc), ('piece.lean', psrc)):
    p = os.path.join(R, name)
    if not os.path.isfile(p) or sha(p) != sha(src): bad.append(f'{name} differs from {src} or is missing')
want = set(l.split()[0] for l in open(os.path.join(R, 'cells.list')) if l.strip())
lines = open(os.path.join(R, 'done.tsv')).read().splitlines()
if not lines or not lines[0].startswith('#engine='): bad.append('done.tsv has no #engine header')
got = {}
for l in lines[1:]:
    f = l.split()
    if len(f) != 2 or not re.fullmatch(r'[0-9a-f]{64}', f[1]): bad.append(f'done.tsv bad line: {l!r}'); continue
    got[f[0]] = f[1]
if set(got) != want:
    bad.append(f'done.tsv cells != cells.list: missing {sorted(want - set(got))[:5]} extra {sorted(set(got) - want)[:5]}')
if bad: print('SAVE CHECK FAILED:', '; '.join(bad)); sys.exit(1)
print(f'SAVE CHECK OK: {len(want)} cells, table+piece sha match')
