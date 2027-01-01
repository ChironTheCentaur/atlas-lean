"""Split one gen_fexcut.py cell module into four modules so that no Lean process holds the
whole cell: <M>_D (data defs), <M>_P* (piece bindings hp_j, hqB_j), <M>_T (leaf chunks of the tree
check), <M>_Q<name> (one per remaining kernel check), <M> (assembly + `cell`). Declarations are moved verbatim; `private` is dropped so the
names are visible across the four modules (they stay in the cell's own namespace).
usage: split_cell.py IN.lean OUTDIR MODULE"""
import sys, re
src, outdir, mod = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(src).read()
base = mod.rsplit('.', 1)[1]
i0 = s.index('\nprivate def ')
head, body = s[:i0 + 1], s[i0 + 1:]
nsl = re.search(r'\nend (\S+)\s*$', body)
ns_end = body[nsl.start():]
body = body[:nsl.start()]
decls = re.split(r'\n(?=private def |private theorem |theorem )', body)
decls = [d.strip('\n') for d in decls if d.strip()]
# a `set_option ... in` prefix line belongs to the NEXT declaration, but the split above leaves it at the end of the
# previous one (an ungrouped _Qhgx_5 module ended with a dangling `set_option ... in` and failed to parse)
for i in range(len(decls) - 1):
    ls = decls[i].split('\n')
    pre = []
    while ls and re.match(r'set_option \S+ \S+ in\s*$', ls[-1]):
        pre.insert(0, ls.pop())
    if pre:
        decls[i] = '\n'.join(ls).rstrip('\n')
        decls[i + 1] = '\n'.join(pre) + '\n' + decls[i + 1]
D, P, T, R = [], [], [], []
for d in decls:
    d2 = d.replace('private def ', 'def ', 1).replace('private theorem ', 'theorem ', 1)
    d = re.sub(r'^(set_option \S+ \S+ in\n)+', '', d)  # classify by the declaration itself
    if d.startswith('private def '):
        D.append(d2)
    elif re.match(r'private theorem (hp_\d+|hqB_\d+) ', d):
        P.append(d2)
    elif d.startswith('private theorem hchk_') and '_node_of' not in d:
        T.append(d2)
    else:
        R.append(d2)
imp_line = re.search(r'\npublic import [^\n]+\n', head)
def mk(name, imports, decls_):
    h = head
    last = [m.end() for m in re.finditer(r'public import [^\n]+\n', h)][-1]
    h = h[:last] + ''.join('public import %s\n' % m for m in imports) + h[last:]
    if imports:  # data imports already pull the cell table
        pass
    txt = h + '\n\n'.join(decls_) + '\n' + ns_end
    if 'bindUpFast_of_salted' in txt:   # tagged Gram digits: no numeral hash collisions on large grids
        j = [m.end() for m in re.finditer(r'public import [^\n]+\n', txt)][-1]
        txt = txt[:j] + 'public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FExUpSalted\n' + txt[j:]
    open('%s/%s.lean' % (outdir, name), 'w').write(txt)
# piece bindings grouped so each module's kernel work stays under BUDGET (cost ~ grid size * F)
import os
# ladder: env LCUT_PBUDGET raises the per-module budget (fewer modules: each costs ~10-20 s of start-up)
BUDGET = int(sys.argv[4]) if len(sys.argv) > 4 else int(os.environ.get('LCUT_PBUDGET', 8_000_000))
cost = {}
for d in D:
    m = re.match(r'def cp_(\d+) : Cfg := ⟨\d+, \d+, \d+, (\d+), (\d+), (\d+)⟩', d)
    if m:
        cost[int(m.group(1))] = int(m.group(2)) * int(m.group(3)) * int(m.group(4))
Fj = {}
for d in P:
    m = re.match(r'theorem hp_(\d+) :\s+bindFExScaled cp_\d+ \S+ \d+ \(pcs.getD \d+ \(.c 0 \[\]\)\) ks_\d+ (\d+)', d)
    if m:
        Fj[int(m.group(1))] = int(m.group(2))
groups, cur, cc = [], [], 0
for j in sorted(Fj, key=lambda j: -cost[j] * Fj[j]):
    c = cost[j] * Fj[j]
    if cur and cc + c > BUDGET:
        groups.append(cur); cur, cc = [], 0
    cur.append(j); cc += c
if cur: groups.append(cur)
mk(base + '_D', [], D)
pm = []
for g, js in enumerate(groups):
    sel = [d for d in P if re.match(r'theorem (hp|hqB)_(%s) ' % '|'.join(map(str, js)), d)]
    mk(base + '_P%d' % g, [mod + '_D'], sel)
    pm.append(mod + '_P%d' % g)
# heavy cells (~1000+ leaf chunks) take over an hour in one _T module: LCUT_TCHUNK=n splits the leaf checks into
# modules _T, _T1, _T2, ... of at most n checks each (independent, so lake can build them in parallel)
TC = int(os.environ.get('LCUT_TCHUNK', '0') or 0)
tparts = [T[i:i + TC] for i in range(0, len(T), TC)] if TC and len(T) > TC else [T]
tm = []
for k, part in enumerate(tparts):
    nm = base + '_T' + (str(k) if k else '')
    mk(nm, [mod + '_D'], part)
    tm.append(mod + '_T' + (str(k) if k else ''))
# each remaining `decide +kernel` check (hOK, hcut, hg3, helev, hx, hy, hGOK, hG, hbG) gets its own
# module too, so the main module only assembles (a 3-sweep cell's main module was killed at 13 GB)
qm, R2 = [], []
QG = os.environ.get('LCUT_QGROUP', '') == '1'  # ladder: all those checks in one module `_Q` (each is seconds)
QD = []
for d in R:
    m = re.match(r'theorem (\w+) ', d)
    if m and 'decide +kernel' in d and not m.group(1).startswith('hchk'):
        if QG:
            QD.append(d)
        else:
            mk(base + '_Q' + m.group(1), [mod + '_D'], [d])
            qm.append(mod + '_Q' + m.group(1))
    else:
        R2.append(d)
if QD:
    mk(base + '_Q', [mod + '_D'], QD)
    qm.append(mod + '_Q')
mk(base, pm + tm + qm, R2)
print(len(D), [len(g) for g in groups], len(T), len(qm), len(R2))
