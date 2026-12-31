#!/usr/bin/env python3
"""install_batches.py SLICE SRC_DIR... : install the slice's batch oleans into .lake/build/lib/lean for its Join.

For every batch <SLICE>_T<rst>_b<i>_k<jkm> of the slice (the same list check_dep.py --join imports), take its tar from
the first SRC_DIR that has it, as <batch>.oleans.tgz or as parts <batch>.oleans.tgz.pNN (concatenated in order; if
<batch>.oleans.SHA256SUMS.parts is there its whole-tar line must match). From the tar's OLEAN.SHA256SUMS take every
.olean, .olean.private and .olean.server (an import needs all three), require the tar to hold exactly those, check each
file's sha256, and write it into the lake lib. A file already there (Tab, CellTab, shared modules) must be byte-equal.
Writes LIB_DIR/../c2624-inputs/<SLICE>.tsv (batch, source, tar sha256, sha256 of its OLEAN.SHA256SUMS).
Exit 0 only when every batch is installed. --plant-corrupt flips one byte of the first file before its check: must
exit 1."""
import hashlib, io, os, re, sys, tarfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_assembly as A
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
LIB = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean'); KEEP = ('.olean', '.olean.private', '.olean.server')
sha = lambda b: hashlib.sha256(b).hexdigest()
def batches(sl):
    data = open(os.path.join(A.PAIRS, 'T2f', 'Slices', sl, 'Data.lean')).read()
    flat = bool(re.search(r'abbrev G : .*:= !\[!\[\(0 : ℝ\), \(0 : ℝ\)\], !\[\(0 : ℝ\), \(0 : ℝ\)\]\]', data)); nc = 1 if flat else 2
    return ['%s_T%s_b%d_k%d%d%d' % (sl, t, i, j, k, m) for t, nb in (('000', 1), ('001', 2), ('011', 2))
            for i in range(nb) for j in range(nc) for k in range(nc) for m in range(nc)]
def find(b, srcs):
    for d in srcs:
        w = os.path.join(d, b + '.oleans.tgz')
        parts = sorted(x for x in os.listdir(d) if re.fullmatch(re.escape(b) + r'\.oleans\.tgz\.p\d+', x)) if os.path.isdir(d) else []
        if os.path.exists(w): data = open(w, 'rb').read()
        elif parts: data = b''.join(open(os.path.join(d, x), 'rb').read() for x in parts)
        else: continue
        sp = os.path.join(d, b + '.oleans.SHA256SUMS.parts')
        if os.path.exists(sp):
            want = [l.split()[0] for l in open(sp) if l.split()[1].endswith('.oleans.tgz')]
            if want and want[0] != sha(data): raise SystemExit('FAIL %s: tar sha %s != %s' % (b, sha(data), want[0]))
        return d, data
    return None
def install(b, src, data, plant):
    tf = tarfile.open(fileobj=io.BytesIO(data), mode='r:gz'); mem = {m.name: m for m in tf.getmembers() if m.isfile()}
    sums_raw = tf.extractfile(mem['OLEAN.SHA256SUMS']).read(); sums = {}
    for l in sums_raw.decode().splitlines():
        h, n = l.split(None, 1); n = n.strip().lstrip('*')
        if n.endswith(KEEP): sums[n] = h
    have = {n for n in mem if n.endswith(KEEP)}
    if set(sums) != have: return 'FAIL %s: %d files in OLEAN.SHA256SUMS, %d in tar (e.g. missing %s)' % (b, len(sums), len(have), sorted(set(sums) ^ have)[:1])
    mods = {n[:-6] for n in sums if n.endswith('.olean')}
    for e in KEEP:
        if {n[:-len(e)] for n in sums if n.endswith(e)} != mods: return 'FAIL %s: some module lacks %s' % (b, e)
    todo = []
    for i, n in enumerate(sorted(have)):
        x = tf.extractfile(mem[n]).read()
        if plant and i == 0: x = bytes([x[0] ^ 1]) + x[1:]
        if sha(x) != sums[n]: return 'FAIL %s: sha256 of %s does not match OLEAN.SHA256SUMS' % (b, n)
        dst = os.path.join(LIB, n)
        if os.path.exists(dst):
            if sha(open(dst, 'rb').read()) != sums[n]: return 'FAIL %s: %s differs from the file already in the lake lib' % (b, n)
        else: todo.append((dst, x))
    for dst, x in todo:
        os.makedirs(os.path.dirname(dst), exist_ok=True); open(dst + '.tmp', 'wb').write(x); os.replace(dst + '.tmp', dst)
    return 'OK %s %d files (%d new) from %s' % (b, len(have), len(todo), src) + '\t' + sha(data) + '\t' + sha(sums_raw)
if __name__ == '__main__':
    plant = '--plant-corrupt' in sys.argv; a = [x for x in sys.argv[1:] if x != '--plant-corrupt']
    sl, srcs = a[0], a[1:]; rows = []; bad = 0
    for b in batches(sl):
        g = find(b, srcs)
        r = ('MISSING %s' % b) if g is None else install(b, g[0], g[1], plant)
        print(r.split('\t')[0], flush=True)
        if r.startswith('OK'): rows.append('%s\t%s\t%s\t%s' % (b, g[0], r.split('\t')[1], r.split('\t')[2]))
        else: bad = 1
        if plant and g is not None: break
    out = os.path.join(ROOT, '.lake', 'build', 'c2624-inputs'); os.makedirs(out, exist_ok=True)
    if not plant: open(os.path.join(out, sl + '.tsv'), 'w').write(''.join(x + '\n' for x in rows))
    sys.exit(1 if bad else 0)
