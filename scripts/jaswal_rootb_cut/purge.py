#!/usr/bin/env python3
"""Free local disk: delete the Lean sources and build outputs (.olean/.ilean/.c/.trace/... under .lake/build) of
every cell whose record is already in ROOT/ledger (a flushed, read-back-verified batch) -- never one that is only
in an outbox or still building. A finished cell leaves ~0.13 GB; a container fills after a few hundred.
usage: purge.py [--dry]     (ATLAS, R2820_ROOT as for work.py; run by flusher.py after each flush)"""
import os, sys, glob, json, re, time
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
ROOT = os.environ.get('R2820_ROOT', '/mnt/project-files/board-1215-sidework/BB7-rootb/c2820')
REL = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cells'
dry = '--dry' in sys.argv
flushed = set()
for lf in glob.glob(ROOT + '/ledger/*.jsonl'):
    for line in open(lf):
        try:
            r = json.loads(line); flushed.add((r['file'], r['type'], r['cid']))
        except Exception:
            pass
nb = nf = 0
for D in sorted(glob.glob('%s/%s/F28_20_m*' % (ATL, REL))):
    F = os.path.basename(D)
    bases = set()
    for f in os.listdir(D):
        m = re.match(r'(K(\d{3})_\w{3}_j\w+?_c\d+)(_[A-Za-z]\w*)?\.lean$', f)
        if m: bases.add((m.group(1), m.group(2)))
    for base, T in sorted(bases):
        if (F, T, 'T' + base[1:]) not in flushed:
            if dry: print('keep', F, base)
            continue
        pat = re.compile(re.escape(base) + r'([._]|$)')
        # never a cell being (re)built now -- a planted control or an `--only` rerun of a done cell: skip any
        # base with a source touched in the last 3 h
        if any(pat.match(f) and time.time() - os.path.getmtime(D + '/' + f) < 3 * 3600 for f in os.listdir(D)):
            if dry: print('keep (recent)', F, base)
            continue
        for top in ['%s/%s/%s' % (ATL, REL, F), '%s/.lake/build/lib/lean/%s/%s' % (ATL, REL, F),
                    '%s/.lake/build/ir/%s/%s' % (ATL, REL, F)]:
            if not os.path.isdir(top): continue
            for f in os.listdir(top):
                if pat.match(f):
                    p = top + '/' + f
                    if os.path.isfile(p):
                        nb += os.path.getsize(p); nf += 1
                        if not dry: os.remove(p)
print('purge: %d files, %.2f GB%s' % (nf, nb / 1e9, ' (dry)' if dry else ''), flush=True)
