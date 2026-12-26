#!/usr/bin/env python3
"""split_chart_ord.py CHART.lean   (python3 -I; rewrites CHART.lean in place, writes its sub-modules beside it)

Split one ordinary gen_chart_fex.py chart module (an uncut chart: one tree `tr_ch`, pieces hp_j/hqB_j) into
modules, so that no single Lean process holds the whole chart, and lift the heartbeat limit.
  <C>_D        every def (data, pieces, tree) and `zn`          imports: the chart's own imports
  <C>_P<j>     piece j's bindings hp_j and hqB_j                 imports: <C>_D
  <C>_K_<n>    one heavy kernel check each: hFEx helev hx hy hGOK hG hbG hchk   imports: <C>_D
  <C>          the rest (hJ, hc, hps, hp, hqB, the chart theorem), same module name and theorem as before,
               importing every P and K module, so the dispatch modules that import <C> are unchanged.
Declarations move verbatim; only `private` is dropped, so names are visible across modules (all stay in the
chart's own namespace). Every module gets `set_option maxHeartbeats 0`: 29-24 T000_c62 hit the 200000 default
in hp/hqB (the per-declaration count over 7 pieces). Adapted from BB7-T2d/p5/tools/split_chart.py (c25i).
Refuses (exit 1) a chart that is already split or does not have exactly the expected declarations.
Prints the modules in build order."""
import os, re, sys
src = sys.argv[1]
s = open(src).read()
d0, base = os.path.dirname(src), os.path.basename(src)[:-5]
if 'set_option maxHeartbeats 0\n' in s or os.path.exists(os.path.join(d0, base + '_D.lean')):
    sys.exit('ALREADY_SPLIT ' + src)
mm = re.search(r'\nnamespace (\S+)\n', s); ns = mm.group(1)
mod = ns.replace('D4Packing.CasePairs.Ordinary.Triples.',
                 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.')
i0 = s.index('\nprivate def ')
head, body = s[:i0 + 1], s[i0 + 1:]
zm = re.search(r'\n(/-- A natural number[^\n]*-/\n)?def zn [^\n]*\n', head)
assert zm, 'zn not found'
zn_def = zm.group(0).strip('\n')
head_nozn = head[:zm.start()] + '\n' + head[zm.end():]
head = head.replace('set_option maxRecDepth 100000\n', 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n', 1)
head_nozn = head_nozn.replace('set_option maxRecDepth 100000\n',
                              'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n', 1)
assert head.count('set_option maxHeartbeats 0\n') == 1 and head_nozn.count('set_option maxHeartbeats 0\n') == 1
nsl = re.search(r'\nend (\S+)\s*$', body)
assert nsl and nsl.group(1) == ns
ns_end, body = body[nsl.start():], body[:nsl.start()]
START = r'(?:set_option \S+ \S+ in\n)?(?:private )?(?:noncomputable )?(?:def|theorem|abbrev) '
decls = [d.strip('\n') for d in re.split(r'\n(?=' + START + ')', body) if d.strip()]
def kind(d):
    m = re.match(r'(?:set_option \S+ \S+ in\n)?(?:private )?(?:noncomputable )?(def|theorem|abbrev) (\S+)', d)
    assert m, d[:200]
    return m.group(1), m.group(2)
KN = ('hFEx', 'helev', 'hx', 'hy', 'hGOK', 'hG', 'hbG', 'hchk')
REST = ('hJ', 'hc', 'hps', 'hp', 'hqB', 'c' + base.split('_c')[1])
D, P, K, R = [], {}, {}, []
for d in decls:
    k, n = kind(d)
    d2 = re.sub(r'^((?:set_option \S+ \S+ in\n)?)private ', r'\1', d)
    if k in ('def', 'abbrev'): D.append(d2)
    elif re.fullmatch(r'(hp|hqB)_\d+', n): P.setdefault(int(n.split('_')[1]), []).append(d2)
    elif n in KN: K[n] = d2
    elif n in REST: R.append((n, d2))
    else: sys.exit('UNEXPECTED_DECL %s in %s' % (n, src))
assert set(K) == set(KN), sorted(K)
assert sorted(n for n, _ in R) == sorted(REST), sorted(n for n, _ in R)
assert P and sorted(P) == list(range(len(P))) and all(len(v) == 2 for v in P.values())
assert not any(re.match(r'(?:set_option \S+ \S+ in\n)?private ', x) for x in D + list(K.values()) +
               [y for v in P.values() for y in v] + [y for _, y in R])
lasti = lambda h: [m.end() for m in re.finditer(r'public import [^\n]+\n', h)][-1]
out = []
def mk(name, imports, ds, h):
    p = os.path.join(d0, name + '.lean')
    li = lasti(h)
    open(p, 'w').write(h[:li] + ''.join('public import %s\n' % m for m in imports) + h[li:] +
                       '\n\n'.join(ds) + '\n' + ns_end)
    out.append(name)
mk(base + '_D', [], [zn_def] + D, head_nozn)
subs = []
for j in sorted(P):
    mk(base + '_P%d' % j, [mod + '_D'], P[j], head_nozn); subs.append(mod + '_P%d' % j)
for n in KN:
    mk(base + '_K_' + n, [mod + '_D'], [K[n]], head_nozn); subs.append(mod + '_K_' + n)
mk(base, subs, [y for _, y in R], head_nozn)
print('pieces', len(P), 'defs', len(D), 'modules', ' '.join(out))
