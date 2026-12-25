#!/usr/bin/env python3
"""Point generated files of a degree-16 slice at the add-on: Tab.lean, CellTab.lean, DumpCells and the cell modules.

Every use of an engine declaration that has a `K16` copy is renamed to it, and the import of the copy is added. The
names are read from the add-on files themselves. A second run changes nothing. Statements in `piece`/`dep` files use
none of these names. Usage: python3 -I use_k16.py <tree> FILE...
"""
import re, sys
tree, files = sys.argv[1], sys.argv[2:]
MP = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.'
names = set()
for f in ('T2a.FastFEx16', 'T2a.FExBridge16', 'T2f.CellCharts16'):
    s = open(f'{tree}/{(MP + f).replace(".", "/")}.lean').read()
    names |= {n.split('.')[-1] for n in re.findall(r'^(?:@\[[^\]]*\]\s*|noncomputable )*(?:def|theorem) (\S+)K16\b', s, re.M)}
assert 'legData' in names and 'matches' in names
names -= {'matches'}
R = re.compile(r"(?<![\w'])(" + '|'.join(sorted(names, key=len, reverse=True)) + r"|(?<=\.)matches)(?![\w'])")
for p in files:
    s = open(p).read(); mod = re.search(r'^module$', s, re.M)
    head, body = [], []
    for l in s.split('\n'): (head if re.match(r'^(public |meta )*import ', l) else body).append(l)
    assert head, p
    kw = 'public import ' if mod else 'import '
    want = [kw + MP + 'T2f.CellCharts16'] + (['public meta import ' + MP + 'T2a.FastFEx16'] if 'evalNat%' in s else [])
    t = R.sub(r'\1K16', '\n'.join(body)).split('\n')
    # the imports go back as one block where the first import stood
    first = next(i for i, l in enumerate(s.split('\n')) if re.match(r'^(public |meta )*import ', l))
    out = '\n'.join(t[:first] + head + [w for w in want if w not in head] + t[first:])
    if out != s: open(p, 'w').write(out)
    print(p.split('/')[-1], 'changed' if out != s else 'unchanged', len(R.findall('\n'.join(body))), 'names')
