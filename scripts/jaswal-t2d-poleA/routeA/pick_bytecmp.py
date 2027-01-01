#!/usr/bin/env python3
"""pick_bytecmp.py ROOT : one small cell per kit tree for bytecmp_cell.sh, from ra_stage.py's ROOT.
Per kit (ROUTEA_STAGE.tsv column 3): the batch with the fewest cells (the dump and table builds scale with it), and in
it the cell whose .olean is smallest. Prints `<kit> <batch> <cid> <cells in batch> <olean bytes>` a line."""
import os, re, sys
root = sys.argv[1]
kit = {l.split('\t')[0]: l.split('\t')[2] for l in open(os.path.join(root, 'ROUTEA_STAGE.tsv')) if not l.startswith('#')}
cells = {}
for l in open(os.path.join(root, 'ROUTEA.SHA256SUMS')):
    p = l.split()[1]
    m = re.search(r'/Slices/(S\d+)/Cells/(T\d+_b\d_k\d+)_(e\d+_c\d+)\.olean$', p)
    if m:
        b = m.group(1) + '_' + m.group(2)
        cells.setdefault(b, []).append((os.path.getsize(os.path.join(root, p)), m.group(3)))
best = {}
for b, cs in cells.items():
    if b not in kit:
        continue
    k = (len(cs), min(cs)[0])
    if kit[b] not in best or k < best[kit[b]][0]:
        best[kit[b]] = (k, b, min(cs)[1])
for k, ((n, sz), b, c) in sorted(best.items()):
    print(k, b, c, n, sz)
