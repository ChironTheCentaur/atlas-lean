"""Bundle loose files into one tar.gz (T2f G4b; the project folder has a file-count limit).
usage: bundle.py OUT.tgz DIR [FILE ...]   -- FILEs relative to DIR; none = every file under DIR.
Writes OUT.tgz.tmp, reads it back and checks every member's sha256 against the file on disk and the member set
against the file set, then renames to OUT.tgz (adding to an existing OUT.tgz keeps its members). Exit 0 only
when the check passed; the caller removes the loose files only then. Prints `BUNDLED n files sha256`."""
import sys, os, tarfile, hashlib
out, base = sys.argv[1], sys.argv[2]
files = sys.argv[3:] or sorted(os.path.relpath(os.path.join(dp, f), base) for dp, _, fs in os.walk(base) for f in fs)
files = [f for f in files if os.path.isfile(os.path.join(base, f))]
sha = lambda b: hashlib.sha256(b).hexdigest()
want = {f: sha(open(os.path.join(base, f), 'rb').read()) for f in files}
old = {}
if os.path.exists(out):
    with tarfile.open(out) as t:
        for m in t.getmembers():
            if m.isfile() and m.name not in want: old[m.name] = t.extractfile(m).read()
tmp = out + '.tmp'
with tarfile.open(tmp, 'w:gz') as t:
    for name, data in sorted(old.items()):
        import io; ti = tarfile.TarInfo(name); ti.size = len(data); t.addfile(ti, io.BytesIO(data))
    for f in files: t.add(os.path.join(base, f), arcname=f)
got = {}
with tarfile.open(tmp) as t:
    for m in t.getmembers():
        if m.isfile(): got[m.name] = sha(t.extractfile(m).read())
exp = dict(want); exp.update({k: sha(v) for k, v in old.items()})
if set(got) != set(exp) or any(got[k] != exp[k] for k in exp):
    os.remove(tmp); print('BUNDLE CHECK FAILED'); sys.exit(1)
os.replace(tmp, out)
print('BUNDLED %d files %s' % (len(got), sha(open(out, 'rb').read())))
