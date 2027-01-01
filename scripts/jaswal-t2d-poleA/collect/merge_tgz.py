#!/usr/bin/env python3
"""merge_tgz.py LIST [--cat CMD] > one.tar : join many .tgz objects into ONE tar stream on stdout, with no disk copy,
for `mksquashfs - X.sqfs -tar` on the PC (DISK_PLAN option 2 takes one tar per image; the pole-slice run stores one
tgz per cell and per module).

LIST lines: `<sha256|-> <object> [prefix]`. Each object is read through CMD (default `gcloud storage cat {}`; `cat {}`
for local files), its bytes hashed as they stream, every member re-emitted under `prefix/`. When a line gives a
sha256, a mismatch stops the stream with exit 2 BEFORE the tar end marker is written, so mksquashfs sees a truncated
archive and the image must be dropped (the PC's rule). A member path seen twice with different bytes is exit 3.
stderr ends with `MERGE_OK objects N members M` only if every object was read and matched.
"""
import io, sys, tarfile, hashlib, subprocess, shlex


class HashReader:
    def __init__(self, f):
        self.f, self.h = f, hashlib.sha256()

    def read(self, n=-1):
        b = self.f.read(n)
        self.h.update(b)
        return b


def main():
    a = sys.argv[1:]
    cat = 'gcloud storage cat {}'
    if '--cat' in a:
        i = a.index('--cat'); cat = a[i + 1]; del a[i:i + 2]
    items = [l.split() for l in open(a[0]) if l.strip() and not l.startswith('#')]
    out = tarfile.open(fileobj=sys.stdout.buffer, mode='w|', format=tarfile.PAX_FORMAT)
    seen, nm = {}, 0
    for it in items:
        want, obj, pre = it[0], it[1], (it[2].rstrip('/') + '/' if len(it) > 2 else '')
        p = subprocess.Popen(shlex.split(cat.replace('{}', shlex.quote(obj))), stdout=subprocess.PIPE)
        hr = HashReader(p.stdout)
        with tarfile.open(fileobj=hr, mode='r|gz') as t:
            for m in t:
                data = t.extractfile(m).read() if m.isfile() else None
                rel = m.name[2:] if m.name.startswith('./') else m.name.lstrip('/')
                if not rel or rel == '.':
                    continue
                m.name = pre + rel
                if m.isfile():
                    d = hashlib.sha256(data).hexdigest()
                    if seen.get(m.name, d) != d:
                        sys.stderr.write('MERGE_CLASH %s in %s\n' % (m.name, obj)); sys.exit(3)
                    if m.name in seen:
                        continue
                    seen[m.name] = d
                    out.addfile(m, io.BytesIO(data)); nm += 1
                elif m.isdir():
                    out.addfile(m)
        while hr.read(1 << 20):
            pass
        if p.wait() != 0:
            sys.stderr.write('MERGE_READ_FAIL %s\n' % obj); sys.exit(2)
        if want != '-' and hr.h.hexdigest() != want:
            sys.stderr.write('MERGE_SHA_MISMATCH %s\n' % obj); sys.exit(2)
    out.close()
    sys.stderr.write('MERGE_OK objects %d members %d\n' % (len(items), nm))


main()
