"""Split one gen_fexcut.py cell module into four modules so that no Lean process holds the
whole cell: <M>_D (data defs), <M>_P* (piece bindings hp_j, hqB_j), <M>_T (leaf chunks of the tree
check), <M>_Q<name> (one per remaining kernel check), <M> (assembly + `cell`). Declarations are moved verbatim; `private` is dropped so the
names are visible across the four modules (they stay in the cell's own namespace).
usage: split_cell.py IN.lean OUTDIR MODULE

R2820_TSPLIT=1 (12-29, pckeep patch of jaswal_rootb_cut/split_cell.py a86cead63d86be0a): the tree is not kept in
<M>_D. Each leaf-chunk tree def t_<p> moves into the <M>_T module that holds its check hchk_<p>; the internal
node defs t_<p> := .node .. and tr_ch move into the assembly module <M> (which imports every _T module), ahead of
the check_node_of theorems. A 1.78M-box cell's _D (26 MB) was OOM-killed at 24 GB with the tree in it. Default off:
output identical to the original."""
import sys, re, os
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
D, P, T, R = [], [], [], []
for d in decls:
    d2 = d.replace('private def ', 'def ', 1).replace('private theorem ', 'theorem ', 1)
    if d.startswith('private def '):
        D.append(d2)
    elif re.match(r'private theorem (hp_\d+|hqB_\d+) ', d):
        P.append(d2)
    elif d.startswith('private theorem hchk_') and 'check_node_of' not in d:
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
    open('%s/%s.lean' % (outdir, name), 'w').write(txt)
# piece bindings grouped so each module's kernel work stays under BUDGET (cost ~ grid size * F)
BUDGET = int(sys.argv[4]) if len(sys.argv) > 4 else int(os.environ.get('R2820_PBUDGET', '24000000'))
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
TSPLIT = os.environ.get('R2820_TSPLIT', '0') == '1'
TD, ND = {}, []          # leaf tree defs by name; internal node defs + tr_ch (assembly module)
if TSPLIT:
    leafchk = set(re.match(r'theorem hchk_(\w+) ', d).group(1) for d in T)
    D2 = []
    for d in D:
        m = re.match(r'def t_(\w+) : Tree :=', d)
        if m and m.group(1) in leafchk:
            TD[m.group(1)] = d
        elif m or d.startswith('def tr_ch '):
            ND.append(d)
        else:
            D2.append(d)
    assert set(TD) == leafchk, 'leaf tree defs and leaf checks differ'
    D = D2
mk(base + '_D', [], D)
pm = []
for g, js in enumerate(groups):
    sel = [d for d in P if re.match(r'theorem (hp|hqB)_(%s) ' % '|'.join(map(str, js)), d)]
    mk(base + '_P%d' % g, [mod + '_D'], sel)
    pm.append(mod + '_P%d' % g)
# tree leaf chunks: R2820_TGROUP chunk checks per module (default 12, ~6k boxes): a 17.8k-box tree in one module
# peaked at 11.2 GB
TG = int(os.environ.get('R2820_TGROUP', '12'))
tm = []
for g in range(0, max(len(T), 1), TG):
    nm = base + '_T' + ('' if len(T) <= TG else str(g // TG))
    sel = T[g:g + TG]
    if TSPLIT:
        sel = [TD[re.match(r'theorem hchk_(\w+) ', d).group(1)] for d in sel] + sel
    mk(nm, [mod + '_D'], sel)
    tm.append(mod + nm[len(base):])
# each remaining `decide +kernel` check (hOK, hcut, hg3, helev, hx, hy, hGOK, hG, hbG) gets its own
# module too, so the main module only assembles (a 3-sweep cell's main module was killed at 13 GB)
# R2820_QGROUP (default 1): all of them in one module _Q (saves ~15 s of start-up per check; peak ~ the largest)
qm, R2, Qd = [], [], []
QG = os.environ.get('R2820_QGROUP', '1') == '1'
for d in R:
    m = re.match(r'theorem (\w+) ', d)
    if m and 'decide +kernel' in d and not m.group(1).startswith('hchk'):
        if QG:
            Qd.append(d)
        else:
            mk(base + '_Q' + m.group(1), [mod + '_D'], [d])
            qm.append(mod + '_Q' + m.group(1))
    else:
        R2.append(d)
if Qd:
    mk(base + '_Q', [mod + '_D'], Qd)
    qm.append(mod + '_Q')
mk(base, pm + tm + qm, ND + R2)
print(len(D), [len(g) for g in groups], len(T), len(qm), len(R2))
