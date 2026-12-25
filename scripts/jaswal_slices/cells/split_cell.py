#!/usr/bin/env python3
"""Split one generated cell module into modules that build one heavy check each (no engine change, no new lemma).

The memory of a big cell is in its per-piece binding checks (hp_i : bindFExScaledK16 ... = true, ~0.6-1.0 MB per field
of the piece; g4/bigcell/SLAB_SCOPE.md), and a module peaks at its largest check. So:
  <cell>_D  the definitions (cells, pieces, nets, tree), as generated
  <cell>_P<i>  hp_i and hqB_i of each piece with at least --heavy fields
  <cell>_R  every other theorem proved by `decide` (root checks, small pieces)
  <cell>    the rest (the case splits hp/hqB/hgel/hgx, the rfl facts, `cell`, `cellAt`): same module name, namespace and
            statements as the unsplit module, so the piece tables import it unchanged
Every declaration keeps its name and its text; only `private` is dropped, so that the parts can see each other.
The top module carries the sha256 of every other part in a comment above `module`, so the sha of the top file (the
cell's .ok and done.tsv line) binds the bytes of all its parts.
Prints one line per part, in build order (D, R, P<i> by piece, top): module name, the theorems it holds, its largest
piece (fields). --fields: print only the largest piece's fields and write nothing.
usage: split_cell.py CELL.lean MODULE [--heavy 6000] [--fields]
"""
import re, sys, argparse, os
ap = argparse.ArgumentParser(); ap.add_argument('src'); ap.add_argument('mod'); ap.add_argument('--heavy', type=int, default=6000); ap.add_argument('--fields', action='store_true')
a = ap.parse_args()
L = open(a.src).read().split('\n')
ns_i = next(i for i, l in enumerate(L) if l.startswith('namespace '))
ns = L[ns_i].split()[1]
end_i = max(i for i, l in enumerate(L) if l == 'end ' + ns)
imp_i = [i for i, l in enumerate(L) if re.match(r'^public (meta )?import ', l)]
open_end = ns_i + 1
while open_end < len(L) and (L[open_end].startswith('open ') or L[open_end] == ''): open_end += 1
thm = re.compile(r'^(private )?theorem (\S+)')
first_thm = next(i for i in range(open_end, end_i) if thm.match(L[i]))
# blocks: a theorem with the doc comment just above it
starts = []
for i in range(first_thm, end_i):
    if thm.match(L[i]):
        j = i
        if i > 0 and L[i - 1].rstrip().endswith('-/'):
            j = i - 1
            while not L[j].lstrip().startswith('/--'): j -= 1
        starts.append(j)
blocks = []
for k, s in enumerate(starts):
    e = starts[k + 1] if k + 1 < len(starts) else end_i
    b = L[s:e]
    while b and b[-1] == '': b.pop()
    name = next(thm.match(x).group(2) for x in b if thm.match(x))
    blocks.append((name, b))
assert len({n for n, _ in blocks}) == len(blocks), 'duplicate theorem names'
defs = L[open_end:first_thm]
dims = {}
for l in defs:
    m = re.match(r'^(?:private )?def cp_(\d+) : Cfg := ⟨\d+, \d+, \d+, (\d+), (\d+), (\d+)⟩', l)
    if m: dims[int(m.group(1))] = int(m.group(2)) * int(m.group(3)) * int(m.group(4))
if a.fields: print(max(dims.values())); sys.exit(0)
heavy = sorted(i for i, f in dims.items() if f >= a.heavy)
part = {}
for n, b in blocks:
    m = re.match(r'^(hp|hqB)_(\d+)$', n)
    if m and int(m.group(2)) in heavy: part[n] = 'P%s' % m.group(2)
    elif any('decide' in x for x in b): part[n] = 'R'
    else: part[n] = ''
dep = lambda x: re.sub(r'^private ', '', x)
head = L[:imp_i[0]]; imps = [L[i] for i in imp_i]; mid = L[imp_i[-1] + 1:open_end]
base = os.path.splitext(a.src)[0]
import hashlib
shas = []
def write(suffix, body, extra_imps):
    path = base + ('_' + suffix if suffix else '') + '.lean'
    h = head
    if not suffix:
        k = h.index('module')
        h = h[:k] + ['-- split part %s sha256 %s' % x for x in shas] + [''] + h[k:]
    out = h + imps + ['public import ' + a.mod + '_' + x for x in extra_imps] + mid + [dep(x) for x in body] + ['', 'end ' + ns, '']
    open(path, 'w').write('\n'.join(out))
    if suffix: shas.append((suffix, hashlib.sha256(open(path, 'rb').read()).hexdigest()))
names = sorted({p for p in part.values() if p}, key=lambda p: (p != 'R', int(p[1:]) if p != 'R' else 0))
write('D', defs, [])
for p in names:
    body = []
    for n, b in blocks:
        if part[n] == p: body += b + ['']
    write(p, body, ['D'])
top = []
for n, b in blocks:
    if part[n] == '': top += b + ['']
write('', top, ['D'] + names)
print('%s_D\tdefs\t-' % a.mod)
for p in names:
    ts = [n for n, _ in blocks if part[n] == p]
    big = max([dims[int(p[1:])]] if p != 'R' else [dims[i] for i in dims if i not in heavy] or [0])
    print('%s_%s\t%s\t%d' % (a.mod, p, ','.join(ts), big))
print('%s\t%s\t-' % (a.mod, ','.join(n for n, _ in blocks if part[n] == '')))
