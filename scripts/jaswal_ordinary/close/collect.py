#!/usr/bin/env python3
"""collect.py FILE SRC_DIR... [--expect TSV] [--dry]   (run with python3 -I from anywhere)

Gather one ordinary file's engine-B chart oleans from bundles and install them for build_triples.sh.
Each SRC_DIR is a jaswal-sp4-data checkout (any branch). The bundle is SRC_DIR/ordinary-oleans-B/<FILE>.tgz with
<FILE>.sha256. It holds <T>_<cid>.tgz (one chart's olean files) and <T>_<cid>.done, the driver's JSON
{"src", "olean", "engine"}.
Checks, all before anything is installed:
  1. every inner .tgz matches the bundle's .sha256 list, and the list names exactly the inner .tgz files;
  2. every .done records engine B (ENGINE_B.json combined) and its src equals the sha256 of the chart module
     in this checkout (ATLAS), so each olean is bound to the source on the pinned branch;
  3. every inner .tgz holds only regular files under the chart's own path in lib/lean (no absolute path,
     no '..', no link), and its .olean hashes to the .done's olean sha;
     A split chart's .done also lists every module {module: [src sha, olean sha]}; that set must equal the
     chart's split on this checkout, and every module's source and olean are checked the same way;
  4. set check by name: the union of charts over all sources equals the expected rows (default: the file's
     rows of canonical_charts.tsv). A chart seen again (a later part, another source) keeps its first verified copy.
Sources may hold per-file bundles ordinary-oleans-B/<FILE>.tgz (+ inner sha list) and part tars
ordinary-oleans-B/<dir>/part_*.tar (+ whole-tar .sha256), members <FILE>/<T>_<cid>.{tgz,done}.
Prints COLLECT_OK <file> <n> and installs into ATLAS/.lake/build/lib/lean (not with --dry), or COLLECT_BAD with
the failing items (exit 1)."""
import hashlib, io, json, os, re, sys, tarfile
args = [x for x in sys.argv[1:] if not x.startswith('--')]
F, SRCS = args[0], args[1:]
opt = lambda k: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else None
HERE = os.path.dirname(os.path.abspath(__file__))
ATLAS = os.environ.get('ATLAS', os.path.abspath(os.path.join(HERE, '../../..')))
EB = '62beb2639fcabe597fd0ee5aa8d59650c0cdeeaa44225ef03962f715da21bf4d'
n, N = F.split('-'); m = 'F%s_%s' % (n, N)
REL = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ordinary/Triples/' + m
exp_tsv = opt('--expect') or os.path.join(HERE, '..', 'canonical_charts.tsv')
if '--expect' in sys.argv: SRCS = [s for s in SRCS if s != exp_tsv]
want = {r[1].upper() + '_' + r[6] for r in (l.rstrip('\n').split('\t') for l in open(exp_tsv) if l.strip()) if r[0] == F}
sha = lambda b: hashlib.sha256(b).hexdigest()
bad, have, install, dups = [], {}, {}, 0

def entries(S):
    """Yield (origin, chart, tgz bytes, done bytes) for FILE from one checkout: the per-file bundle
    ordinary-oleans-B/<FILE>.tgz (inner sha list <FILE>.sha256) and every part tar ordinary-oleans-B/*/part_*.tar
    (whole-tar sha in <part>.sha256; members <FILE>/<T>_<cid>.tgz|.done, optionally prefixed './')."""
    root = os.path.join(S, 'ordinary-oleans-B')
    B = os.path.join(root, F + '.tgz')
    if os.path.exists(B):
        lst = {}
        for l in open(B[:-4] + '.sha256'):
            h, nm = l.split(); lst[nm.lstrip('*')] = h
        t = tarfile.open(B); mem = {x.name: x for x in t.getmembers()}
        tgz = {k for k in mem if k.endswith('.tgz')}
        if tgz != set(lst): bad.append('%s: sha256 list != inner tgz set (%d vs %d)' % (B, len(lst), len(tgz)))
        for k in sorted(tgz):
            if not mem[k].isfile() or '/' in k: bad.append('%s: bad member %s' % (B, k)); continue
            data = t.extractfile(mem[k]).read()
            if sha(data) != lst.get(k): bad.append('%s %s: tgz sha mismatch' % (B, k)); continue
            dn = mem.get(k[:-4] + '.done')
            yield B, k[:-4], data, (t.extractfile(dn).read() if dn else b'')
    for d in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        pd = os.path.join(root, d)
        if not os.path.isdir(pd): continue
        for P in sorted(x for x in os.listdir(pd) if x.startswith('part_') and x.endswith('.tar')):
            P = os.path.join(pd, P)
            hs = open(P + '.sha256').read().split()[0] if os.path.exists(P + '.sha256') else None
            if hs != sha(open(P, 'rb').read()): bad.append('%s: part sha mismatch or no .sha256' % P); continue
            t = tarfile.open(P); mem = {}
            for x in t.getmembers():
                nm = x.name[2:] if x.name.startswith('./') else x.name
                if nm.startswith(F + '/'): mem[nm[len(F) + 1:]] = x
            for k in sorted(k for k in mem if k.endswith('.tgz')):
                if not mem[k].isfile() or '/' in k: bad.append('%s: bad member %s' % (P, k)); continue
                dn = mem.get(k[:-4] + '.done')
                yield P, k[:-4], t.extractfile(mem[k]).read(), (t.extractfile(dn).read() if dn else b'')

for S in SRCS:
    for origin, c, data, done in entries(S):
        try: d = json.loads(done.decode().splitlines()[0])
        except Exception: d = {}
        if d.get('engine') != EB: bad.append('%s %s: engine %s' % (origin, c, d.get('engine'))); continue
        srcp = os.path.join(ATLAS, REL, c + '.lean')
        if not os.path.exists(srcp) or d.get('src') != sha(open(srcp, 'rb').read()):
            bad.append('%s %s: src sha != module on this checkout' % (origin, c)); continue
        # a split chart (split/split_chart_ord.py) records every module: {module: [src sha, olean sha]}
        subs_here = {x[:-5] for x in os.listdir(os.path.dirname(srcp)) if re.fullmatch(
            re.escape(c) + r'_(D|P\d+|K_\w+)\.lean', x)}
        mods = d.get('mods', {c: [d.get('src'), d.get('olean')]})
        if set(mods) != subs_here | {c} or mods.get(c) != [d.get('src'), d.get('olean')]:
            bad.append('%s %s: module set %d != split on this checkout %d' % (origin, c, len(mods), len(subs_here) + 1))
            continue
        if any(mods[m][0] != sha(open(os.path.join(ATLAS, REL, m + '.lean'), 'rb').read()) for m in mods):
            bad.append('%s %s: a sub-module src sha != this checkout' % (origin, c)); continue
        inner = tarfile.open(fileobj=io.BytesIO(data)); files = {}
        for x in inner.getmembers():
            p = os.path.normpath(x.name)
            if not x.isfile() or x.name.startswith('/') or '..' in x.name.split('/') or \
               not any(p.startswith(os.path.join(REL, m) + '.') for m in mods):
                bad.append('%s %s: refused member %s' % (origin, c, x.name)); files = None; break
            files[p] = inner.extractfile(x).read()
        if files is None: continue
        if any(files.get(os.path.join(REL, m + '.olean')) is None or
               sha(files[os.path.join(REL, m + '.olean')]) != mods[m][1] for m in mods):
            bad.append('%s %s: olean sha != .done' % (origin, c)); continue
        if c in have: dups += 1; continue          # same chart again (later part, or another machine): keep the first
        have[c] = S; install.update(files)
missing, extra = want - set(have), set(have) - want
if missing: bad.append('missing %d: %s' % (len(missing), ' '.join(sorted(missing)[:12])))
if extra: bad.append('extra %d: %s' % (len(extra), ' '.join(sorted(extra)[:12])))
if bad:
    print('COLLECT_BAD %s' % F); [print('  ' + b) for b in bad[:40]]; sys.exit(1)
if '--dry' not in sys.argv:
    root = os.path.join(ATLAS, '.lake/build/lib/lean')
    for p, b in install.items():
        q = os.path.join(root, p); os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'wb').write(b)
print('COLLECT_OK %s %d charts from %s (%d repeats ignored)' % (F, len(have), ', '.join('%s:%d' % (os.path.basename(s.rstrip('/')), sum(1 for v in have.values() if v == s)) for s in SRCS), dups))
