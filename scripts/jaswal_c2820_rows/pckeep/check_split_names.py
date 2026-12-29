# static check of a split cell: every t_/x_/y_/hchk_ name a module uses is defined in it or in a module it
# (transitively) imports; and the multiset of declarations equals that of the reference split.
import sys, re, os, glob, collections
d, ref = sys.argv[1], sys.argv[2]
mods = {}
for f in glob.glob(d + '/*.lean'):
    s = open(f).read(); n = os.path.basename(f)[:-5]
    imps = [i.rsplit('.', 1)[1] for i in re.findall(r'public import (\S+)', s) if '.K' in i]
    defs = set(re.findall(r'^(?:def|theorem) ((?:t|x|y|hchk)_\w+)', s, re.M))
    uses = set(re.findall(r'\b((?:t|x|y|hchk)_[A-Za-z0-9]+)\b', s))
    mods[n] = (imps, defs, uses, s)
def vis(n, seen=None):
    seen = seen if seen is not None else set()
    if n in seen or n not in mods: return set()
    seen.add(n); v = set(mods[n][1])
    for i in mods[n][0]: v |= vis(i, seen)
    return v
bad = 0
for n, (imps, defs, uses, s) in mods.items():
    miss = {u for u in uses if u not in vis(n) and u not in ('x_tot', 'y_tot') or (u in ('x_tot','y_tot') and u not in vis(n))}
    miss = {u for u in miss if re.search(r'^(?:def|theorem) %s\b' % u, ''.join(m[3] for m in mods.values()), re.M)}
    if miss: bad += 1; print('MISSING', n, sorted(miss)[:5])
def decls(dd):
    c = collections.Counter()
    for f in glob.glob(dd + '/*.lean'):
        for m in re.findall(r'^((?:def|theorem) \S+)', open(f).read(), re.M): c[m] += 1
    return c
same = decls(d) == decls(ref)
print('modules', len(mods), 'missing-modules', bad, 'decl multiset equal', same)
print('PASS' if bad == 0 and same else 'FAIL')
