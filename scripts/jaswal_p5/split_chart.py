#!/usr/bin/env python3
"""split_chart.py IN.lean OUTDIR MODULE [BUDGET]: split one gen_chart_fex.py chart module into modules so that
no single Lean process holds the whole chart (a 14 h / 31 GB monolith broke the 1 h restart rule):
  <M>_D   every def (data, pieces, trees)               imports: the chart's own imports
  <M>_P<g> the piece bindings hp_j, hqB_j, grouped by cost (grid size * F bits) under BUDGET
  <M>_S<k> one tree chunk each: its data sub/hx/hy_tr_ch_k and its check hsub_tr_ch_k
  <M>_K_<n> one heavy kernel check each (hFEx, helev, hx, hy, hGOK, hG, hbG)
  <M>_C    HS_tr_ch + hcut_tr_ch (imports every S module)
  <M>     the rest (hJ, hc, hps, hp, hqB, hS_tr_ch, the chart theorem)
Declarations move verbatim; `private` is dropped so names are visible across modules (same namespace).
Every module gets `set_option maxHeartbeats 0` (the PC run hit the 200000 default in the hp_j block).
Modelled on the c2720 thread's split_cell.py."""
import sys, re
src, outdir, mod = sys.argv[1], sys.argv[2], sys.argv[3]
BUDGET = int(sys.argv[4]) if len(sys.argv) > 4 else 8_000_000
s = open(src).read()
base = mod.rsplit('.', 1)[1]
i0 = s.index('\nprivate def ')
head, body = s[:i0 + 1], s[i0 + 1:]
head = head.replace('set_option maxRecDepth 100000\n', 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n', 1)
assert 'set_option maxHeartbeats 0\n' in head
nsl = re.search(r'\nend (\S+)\s*$', body)
ns_end, body = body[nsl.start():], body[:nsl.start()]
START = r'(?:set_option \S+ \S+ in\n)?(?:private )?(?:noncomputable )?(?:def|theorem|abbrev) '
decls = [d.strip('\n') for d in re.split(r'\n(?=' + START + ')', body) if d.strip()]
for i in range(len(decls) - 2, -1, -1):          # a lone `set_option .. in` chunk belongs to the next decl
    if re.fullmatch(r'set_option \S+ \S+ in\s*', decls[i]): decls[i:i + 2] = [decls[i].rstrip() + '\n' + decls[i + 1]]
def kind(d):
    m = re.match(r'(?:set_option \S+ \S+ in\n)?(?:private )?(?:noncomputable )?(def|theorem|abbrev) (\S+)', d)
    assert m, d[:200]
    return m.group(1), m.group(2)
D, P, S, R, TD = [], [], [], [], {}
for d in decls:
    k, n = kind(d)
    d2 = re.sub(r'^((?:set_option \S+ \S+ in\n)?)private ', r'\1', d)
    mt = re.fullmatch(r'(sub|hx|hy)_tr_ch_(\d+)', n)
    if k in ('def', 'abbrev') and mt: TD.setdefault(mt.group(2), []).append(d2)   # chunk data lives with its check
    elif k in ('def', 'abbrev') and re.search(r'\b(sub|hx|hy)_tr_ch_\d+\b', d): R.append(d2)   # e.g. HS_tr_ch: needs the chunks
    elif k in ('def', 'abbrev'): D.append(d2)
    elif re.fullmatch(r'(hp|hqB)_\d+', n): P.append((n, d2))
    elif re.fullmatch(r'hsub_tr_ch_\d+', n): S.append((n, d2))
    else: R.append(d2)
# every private name used across modules must have lost `private`
assert not any(re.match(r'(?:set_option \S+ \S+ in\n)?private ', d) for d in D + R + [x for _, x in P + S])
lasti = [m.end() for m in re.finditer(r'public import [^\n]+\n', head)][-1]
def mk(name, imports, ds):
    h = head[:lasti] + ''.join('public import %s\n' % m for m in imports) + head[lasti:]
    open('%s/%s.lean' % (outdir, name), 'w').write(h + '\n\n'.join(ds) + '\n' + ns_end)
cost = {}
for d in D:
    m = re.match(r'def cp_(\d+) : Cfg := ⟨\d+, \d+, \d+, (\d+), (\d+), (\d+)⟩', d)
    if m: cost[int(m.group(1))] = int(m.group(2)) * int(m.group(3)) * int(m.group(4))
Fj = {}
for n, d in P:
    m = re.match(r'theorem hp_(\d+) :\s+bindFExScaled cp_\d+ \S+ \d+ \(pcs\.getD \d+ \(\.c 0 \[\]\)\) ks_\d+ (\d+)', d)
    if m: Fj[int(m.group(1))] = int(m.group(2))
assert set(Fj) == set(cost), (sorted(Fj), sorted(cost))
groups, cur, cc = [], [], 0
for j in sorted(Fj, key=lambda j: -cost[j] * Fj[j]):
    c = cost[j] * Fj[j]
    if cur and cc + c > BUDGET: groups.append(cur); cur, cc = [], 0
    cur.append(j); cc += c
if cur: groups.append(cur)
mk(base + '_D', [], D)
sub = []
for g, js in enumerate(groups):
    sel = [d for n, d in P if int(n.split('_')[1]) in js]
    assert len(sel) == 2 * len(js)
    mk(base + '_P%d' % g, [mod + '_D'], sel); sub.append(mod + '_P%d' % g)
for n, d in S:
    k = n.rsplit('_', 1)[1]
    assert len(TD.get(k, [])) == 3, (k, len(TD.get(k, [])))
    mk(base + '_S' + k, [mod + '_D'], TD.pop(k) + [d]); sub.append(mod + '_S' + k)
assert not TD, sorted(TD)
# heavy kernel checks of the rest get a module each (the top alone hit 13 GB on c1nn_j02)
KN = ('hFEx', 'helev', 'hx', 'hy', 'hGOK', 'hG', 'hbG')
R2, K, C = [], {}, []
for d in R:
    k, n = kind(d)
    if k == 'theorem' and n in KN: K[n] = d
    elif n in ('HS_tr_ch', 'hcut_tr_ch'): C.append(d)
    else: R2.append(d)
assert set(K) == set(KN) and len(C) == 2, (sorted(K), len(C))
top = [x for x in sub if '_P' in x.rsplit('.', 1)[1]]
for n in KN:
    mk(base + '_K_' + n, [mod + '_D'], [K[n]]); top.append(mod + '_K_' + n)
mk(base + '_C', [x for x in sub if '_S' in x.rsplit('.', 1)[1]], C)
sub = sub + [mod + '_K_' + n for n in KN] + [mod + '_C']
mk(base, top + [mod + '_C'], R2)
print('defs', len(D), 'piece groups', [len(g) for g in groups], 'tree chunks', len(S), 'rest', len(R))
print('modules', ' '.join([base + '_D'] + [x.rsplit('.', 1)[1] for x in sub] + [base]))
