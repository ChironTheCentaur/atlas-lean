#!/usr/bin/env python3
"""ra_stage.py LIST ROOT --need NEED --toolchain TC --engine HASH [--no-engine-ok BATCHES] [--dry]

Route A, step 1 (read-only on the tars): check and unpack the degree-16 batch tars into one extra olean root ROOT.

LIST lines: `<batch> <sha256|-> <tgz path>` (one whole .tgz per batch; join split parts with `cat` first and give the
sha256 your records give for the whole object). For each line, in one streaming pass:
  * the tgz's sha256 must equal the listed one (`-` = not recorded: the batch is reported UNBOUND and the verdict FAILs
    unless --unbound-ok is given, which the report then says);
  * MANIFEST must exist, its `batch` must equal the LIST batch, its `toolchain` line must equal TC exactly;
  * done.tsv's first line must be `#engine=HASH` (the ENGINE_B combined hash; check_engine.py). A batch named in
    --no-engine-ok (comma list) may lack done.tsv; the report lists it;
  * the original kernel-run records inside the tar: GATE.md must say `VERDICT: PASS` (--no-gate-ok BATCHES lists
    exceptions, reported), and done.tsv's cell ids must be exactly the cells whose Cells/<piece>_<cid>.olean it holds;
  * OLEAN.SHA256SUMS must exist and the SET of its paths must equal the SET of members ending .olean, .olean.server,
    .olean.private (and their .hash files, which the real tars list too), and every such member's bytes must hash to its line;
  * every such member goes to ROOT/<path>; a path already in ROOT (another tar, an earlier run) must be byte-identical,
    else CLASH (a shared module built from different bytes: exactly the import-byte failure route A cannot tolerate).
After all lines: the SET of batches must equal the SET in NEED (one `<S>_T<t>_b<b>_k<k>` a line, need405.txt), and every
need batch's piece olean ROOT/.../Slices/<S>/Pieces/<piece>.olean must exist.
Writes ROOT/ROUTEA_STAGE.tsv (batch, tgz sha256, kit, tree, engine, oleans) and ROOT/ROUTEA.SHA256SUMS (every staged
file, sorted), and prints `STAGE PASS` or `STAGE FAIL <reasons>` as its last line; exit 0 only on PASS.
A restart re-runs it: finished batches are re-read (the check is the point) but identical files are not rewritten.
"""
import hashlib, os, re, shutil, sys, tarfile

EXT = ('.olean', '.olean.server', '.olean.private', '.olean.hash', '.olean.server.hash', '.olean.private.hash')
PFX = os.environ.get('RA_PFX', 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/')


class HashReader:
    def __init__(self, f):
        self.f, self.h = f, hashlib.sha256()

    def read(self, n=-1):
        b = self.f.read(n)
        self.h.update(b)
        return b


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()


def arg(a, k, d=None):
    if k in a:
        i = a.index(k); v = a[i + 1]; del a[i:i + 2]; return v
    return d


def main():
    a = sys.argv[1:]
    need_f = arg(a, '--need'); tc = arg(a, '--toolchain'); eng = arg(a, '--engine')
    noeng = set(filter(None, (arg(a, '--no-engine-ok', '') or '').split(',')))
    nogate = set(filter(None, (arg(a, '--no-gate-ok', '') or '').split(',')))
    unbound_ok = '--unbound-ok' in a; a = [x for x in a if x != '--unbound-ok']
    dry = '--dry' in a; a = [x for x in a if x != '--dry']
    lst, root = a
    need = {l.split()[0] for l in open(need_f) if l.strip() and not l.startswith('#')}
    bad, rows, staged, unbound = [], [], {}, []
    seen = set()
    for ln in open(lst):
        if not ln.strip() or ln.startswith('#'):
            continue
        batch, want, path = ln.split()[:3]
        if batch in seen:
            bad.append('%s listed twice' % batch); continue
        seen.add(batch)
        try:
            f = open(path, 'rb')
        except OSError as e:
            bad.append('%s: cannot open %s (%s)' % (batch, path, e)); continue
        hr = HashReader(f)
        tmp = os.path.join(root, '.stage', batch); shutil.rmtree(tmp, ignore_errors=True)
        mem, sums, manifest, done1, donecells, gate = {}, None, None, None, set(), None
        try:
            with tarfile.open(fileobj=hr, mode='r|gz') as t:
                for m in t:
                    if not m.isfile():
                        continue
                    n = m.name[2:] if m.name.startswith('./') else m.name
                    if n.endswith(EXT):   # streamed to ROOT/.stage/<batch>/ while hashed: a member is never held whole
                        q = os.path.join(tmp, n); os.makedirs(os.path.dirname(q), exist_ok=True)
                        h, src = hashlib.sha256(), t.extractfile(m)
                        with open(q, 'wb') as o:
                            for blk in iter(lambda: src.read(1 << 20), b''):
                                h.update(blk); o.write(blk)
                        mem[n] = h.hexdigest(); continue
                    b = t.extractfile(m).read()
                    if n == 'OLEAN.SHA256SUMS':
                        sums = {l.split()[1]: l.split()[0] for l in b.decode().splitlines() if l.strip()}
                    elif n == 'MANIFEST':
                        manifest = dict(l.split(' ', 1) for l in b.decode().splitlines() if ' ' in l)
                    elif n == 'done.tsv':
                        dl = b.decode().splitlines(); done1 = dl[0] if dl else ''
                        donecells = {l.split()[0] for l in dl[1:] if l.strip() and not l.startswith('#')}
                    elif n == 'GATE.md':
                        gate = b.decode('utf-8', 'replace')
            while hr.read(1 << 20):
                pass
        except Exception as e:
            bad.append('%s: tar read failed (%s)' % (batch, e)); continue
        got = hr.h.hexdigest()
        if want == '-':
            unbound.append(batch)
        elif got != want:
            bad.append('%s: tgz sha256 %s != listed %s' % (batch, got, want)); continue
        if manifest is None:
            bad.append('%s: no MANIFEST' % batch); continue
        if manifest.get('batch') != batch:
            bad.append('%s: MANIFEST batch is %s' % (batch, manifest.get('batch')))
        if manifest.get('toolchain') != tc:
            bad.append('%s: toolchain %r' % (batch, manifest.get('toolchain')))
        if done1 is None:
            if batch not in noeng:
                bad.append('%s: no done.tsv (engine unknown)' % batch)
        elif done1 != '#engine=' + eng:
            bad.append('%s: done.tsv engine line %r' % (batch, done1))
        if sums is None:
            bad.append('%s: no OLEAN.SHA256SUMS' % batch); continue
        if set(sums) != set(mem):
            bad.append('%s: OLEAN.SHA256SUMS paths != olean members (only in sums %d, only in tar %d)'
                       % (batch, len(set(sums) - set(mem)), len(set(mem) - set(sums)))); continue
        nb = [n for n in mem if mem[n] != sums[n]]
        if nb:
            bad.append('%s: %d oleans differ from OLEAN.SHA256SUMS, first %s' % (batch, len(nb), sorted(nb)[0])); continue
        # the original kernel-run records: GATE.md (piece built, axioms) must say VERDICT: PASS, and the done list (one line
        # per cell module that built with exit 0 and no error) must name exactly the cells whose oleans the tar holds
        s_, pc_ = batch.split('_', 1)
        cellol = {re.match(r'.*/Cells/' + re.escape(pc_) + r'_(e\d+_c\d+)\.olean$', n).group(1) for n in mem
                  if re.match(r'.*/Cells/' + re.escape(pc_) + r'_(e\d+_c\d+)\.olean$', n)}
        gv = 'NO_GATE' if gate is None else ('PASS' if re.search(r'^VERDICT: PASS', gate, re.M) else 'NOT_PASS')
        if gv != 'PASS' and batch not in nogate:
            bad.append('%s: GATE.md %s' % (batch, gv))
        if done1 is not None and donecells != cellol:
            bad.append('%s: done.tsv cells != cell oleans (only in done %d, only oleans %d)'
                       % (batch, len(donecells - cellol), len(cellol - donecells)))
        for n in sorted(mem):
            h = sums[n]; p = os.path.join(root, n)
            if n in staged and staged[n][0] != h:
                bad.append('CLASH %s: %s (%s) vs %s (%s)' % (n, batch, h[:12], staged[n][1], staged[n][0][:12])); continue
            if os.path.exists(p):
                if n not in staged and sha_file(p) != h:
                    bad.append('CLASH %s: %s differs from the file already in ROOT' % (n, batch)); continue
            elif not dry:
                os.makedirs(os.path.dirname(p), exist_ok=True)
                os.replace(os.path.join(tmp, n), p)
            staged.setdefault(n, (h, batch))
        shutil.rmtree(tmp, ignore_errors=True)
        rows.append((batch, got, manifest.get('kit', '-'), manifest.get('tree', '-'),
                     (done1 or 'NO_DONE').replace('#engine=', ''), str(sum(n.endswith('.olean') for n in mem)),
                     gv, str(len(donecells)), str(len(cellol))))
    miss, extra = sorted(need - seen), sorted(seen - need)
    if miss:
        bad.append('need batches not in LIST: %d, first %s' % (len(miss), miss[:3]))
    if extra:
        bad.append('LIST batches not needed: %d, first %s' % (len(extra), extra[:3]))
    for b in sorted(need & {r[0] for r in rows}):
        s, pc = b.split('_', 1)
        if PFX + s + '/Pieces/' + pc + '.olean' not in staged:
            bad.append('%s: its piece olean is not in the tar' % b)
    if unbound and not unbound_ok:
        bad.append('UNBOUND (no listed sha256): %d, first %s' % (len(unbound), unbound[:3]))
    shutil.rmtree(os.path.join(root, '.stage'), ignore_errors=True)
    if not dry:
        os.makedirs(root, exist_ok=True)
        with open(os.path.join(root, 'ROUTEA_STAGE.tsv'), 'w') as o:
            o.write('#batch\ttgz_sha256\tkit\ttree\tengine\toleans\tgate\tdone_cells\tcell_oleans\n')
            for r in sorted(rows):
                o.write('\t'.join(r) + '\n')
        with open(os.path.join(root, 'ROUTEA.SHA256SUMS'), 'w') as o:
            for n in sorted(staged):
                o.write('%s  %s\n' % (staged[n][0], n))
    kits = sorted({r[2] for r in rows})
    print('batches read %d, files staged %d, kits %s, unbound %d%s'
          % (len(rows), len(staged), ','.join(k[:10] for k in kits), len(unbound), ' (allowed)' if unbound and unbound_ok else ''))
    if noeng:
        print('no-engine-ok batches: %s' % ','.join(sorted(noeng)))
    if nogate:
        print('no-gate-ok batches (no PASS gate record; route A rests on their done list alone): %s' % ','.join(sorted(nogate)))
    print('gate records: %s' % ', '.join('%s %d' % (k, v) for k, v in sorted(
        {g: sum(1 for r in rows if r[6] == g) for g in {r[6] for r in rows}}.items())))
    for x in bad[:40]:
        print('  ' + x)
    print('STAGE PASS' if not bad else 'STAGE FAIL (%d problems)' % len(bad))
    sys.exit(0 if not bad else 1)


if __name__ == '__main__':
    main()
