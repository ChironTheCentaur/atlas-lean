#!/usr/bin/env python3
"""Gather the rebuilt 28-20 cell outputs from the jaswal-sp4-data branches into one OUT dir for assemble_c2820.sh.

usage: gather_2820.py LEDGER_DIR JSD OUT BRANCH [BRANCH ...] [--keep FILE] [--dry]
  JSD: a jaswal-sp4-data clone (partial clones are fine: blobs are fetched lazily by `git cat-file`).
  BRANCH: (REMOTE:BRANCH for a branch of an overflow repo that is a git remote REMOTE of JSD)
          remote branch names that hold c2820/out/<file>/<type>/<cid>.tgz (helpers) or
          <cid>.tgz.partNN + SHA256SUMS(.parts) (the PC's split packs).
  --keep FILE: lines '<file> <type> <cid>' of cells whose outputs are already in the assembling checkout (the PC's
          37); they must NOT be in the ledger, and are counted in the census, not gathered.
Writes OUT/<file>/<type>/<cid>.tgz. Every split pack is joined in part order; each part is checked against
SHA256SUMS.parts and the joined file against SHA256SUMS (a missing sum line is an error); a whole tgz is checked
against SHA256SUMS when its directory has one (helpers write none). Every gathered tgz must
open as a gzip tar. A cell found on two branches is taken from the first branch listed and reported DUP.
Census: the gathered key set must equal the ledger key set; the --keep set is disjoint from it. Prints
GATHER PASS / GATHER FAIL with the missing and extra sets; exit 1 on FAIL. --dry lists only (no blobs fetched).
"""
import glob, hashlib, io, json, os, re, subprocess, sys, tarfile
LED, JSD, OUT = sys.argv[1:4]
rest = sys.argv[4:]
KEEP = set()
if '--keep' in rest:
    i = rest.index('--keep'); KEEP = set(tuple(l.split()[:3]) for l in open(rest[i + 1]) if l.strip()); del rest[i:i + 2]
DRY = '--dry' in rest
BR = [b for b in rest if b != '--dry']
git = lambda *a, **k: subprocess.run(['git', '-C', JSD, *a], check=True, capture_output=True, **k).stdout
recs = set()
for fn in sorted(glob.glob(LED + '/*.jsonl')):
    for line in open(fn):
        if line.strip():
            r = json.loads(line); k = (r['file'], r['type'], r['cid']); assert k not in recs, k; recs.add(k)
PAT = re.compile(r'c2820/out/(F28_20_m[678])/(\d{3})/(T\d{3}_[0hm]{3}_j(?:n|\d+)_c\d+)\.tgz(?:\.part(\d+))?$')
found = {}   # key -> (branch, commit, {part or None: blob}, sums, partsums)
bad = []
for b in BR:
    rem, br = b.split(':', 1) if ':' in b else ('origin', b)   # REMOTE:BRANCH = a branch of another repo (a remote of JSD)
    ref = 'refs/gather/%s' % b.replace(':', '/')
    git('fetch', '-q', '--filter=blob:none', '--depth=1', rem, '+refs/heads/%s:%s' % (br, ref))
    c = git('rev-parse', ref, text=True).strip()
    loc = {}
    sums = {}
    for line in git('ls-tree', '-r', c, '--', 'c2820/out', text=True).splitlines():
        meta, path = line.split('\t'); blob = meta.split()[2]
        if path.endswith('/SHA256SUMS') or path.endswith('/SHA256SUMS.parts'):
            sums[path] = blob; continue
        m = PAT.match(path)
        if not m: bad.append((b, path)); continue
        k = m.group(1, 2, 3); part = m.group(4)
        loc.setdefault(k, {})[part] = blob
    for k, parts in loc.items():
        if None in parts and len(parts) > 1: bad.append((b, 'whole and parts %s' % (k,))); continue
        if k in found: print('DUP', *k, b, 'kept', found[k][0], flush=True); continue
        found[k] = (b, c, parts, sums)
    print('BRANCH', b, c[:10], len(loc), 'cells', flush=True)
def sumfile(sums, d, name):
    blob = sums.get(d + '/' + name)
    if blob is None: return {}
    return {l.split()[1].lstrip('*'): l.split()[0] for l in git('cat-file', 'blob', blob, text=True).splitlines() if l.strip()}
n = 0
for k in sorted(found):
    if DRY or k not in recs: continue
    b, c, parts, sums = found[k]; F, T, cid = k; d = 'c2820/out/%s/%s' % (F, T)
    if None in parts:
        data = git('cat-file', 'blob', parts[None])
        s = sumfile(sums, d, 'SHA256SUMS').get(cid + '.tgz')
        if s is not None and s != hashlib.sha256(data).hexdigest(): bad.append((b, 'sha %s' % (k,))); continue
    else:
        idx = sorted(parts, key=int)
        if [int(i) for i in idx] != list(range(len(idx))): bad.append((b, 'part gap %s %s' % (k, idx))); continue
        ps = sumfile(sums, d, 'SHA256SUMS.parts'); whole = sumfile(sums, d, 'SHA256SUMS').get(cid + '.tgz')
        chunks = []
        for i in idx:
            x = git('cat-file', 'blob', parts[i]); nm = '%s.tgz.part%s' % (cid, i)
            if ps.get(nm) != hashlib.sha256(x).hexdigest(): bad.append((b, 'part sha %s' % nm)); break
            chunks.append(x)
        else:
            data = b''.join(chunks)
            if whole != hashlib.sha256(data).hexdigest(): bad.append((b, 'joined sha %s' % (k,))); continue
        if len(chunks) != len(idx): continue
    try:
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as tf: tf.getmembers()
    except Exception as e: bad.append((b, 'not a tgz %s %s' % (k, e))); continue
    os.makedirs('%s/%s/%s' % (OUT, F, T), exist_ok=True)
    with open('%s/%s/%s/%s.tgz' % (OUT, F, T, cid), 'wb') as f: f.write(data)
    n += 1
got = set(found)
miss, extra = sorted(recs - got), sorted(got - recs)
print('CENSUS ledger', len(recs), 'found', len(got), 'written', n, 'missing', len(miss), 'extra', len(extra),
      'keep', len(KEEP), 'keep&ledger', len(KEEP & recs), 'bad', len(bad), flush=True)
for k in miss[:50]: print('MISSING', *k)
for k in extra[:50]: print('EXTRA', *k)
for x in bad[:50]: print('BAD', *x)
ok = not miss and not extra and not bad and not (KEEP & recs) and (DRY or n == len(recs))
print('GATHER', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
