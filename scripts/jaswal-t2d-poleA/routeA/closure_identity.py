#!/usr/bin/env python3
"""closure_identity.py ATLAS REF KIT... --roots FILE : route A's import-byte evidence from source (git only, seconds).

For the modules in FILE (the imports of the staged oleans from outside the staged set, as ra_check.sh step 4 lists them
in logs/ext_imports.txt, or ImportsOf.lean's output), walk the import closure inside the atlas package (modules whose
file exists in the tree; Mathlib etc. are pinned by lake-manifest.json instead) at REF and at each KIT commit, and
compare, file by file, the git blob ids. Also compares lean-toolchain, lake-manifest.json and lakefile.* blobs.
Prints one line per kit: `KIT <k> SAME <n> files` or `KIT <k> DIFF <n>: <paths>`, then CLOSURE_IDENTICAL or
CLOSURE_DIFFERS. Identical closures + the same toolchain mean the builders compiled the staged oleans' imports from
the same bytes REF's Lake build compiles (Lean's output is deterministic for the same input and toolchain: ADOPT_TEST).
"""
import re, subprocess, sys

IMP = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
PIN = ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean']


class Git:
    def __init__(self, repo):
        self.p = subprocess.Popen(['git', '-C', repo, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def get(self, rev, path):
        self.p.stdin.write(('%s:%s\n' % (rev, path)).encode()); self.p.stdin.flush()
        hdr = self.p.stdout.readline().decode().split()
        if len(hdr) < 3 or hdr[1] == 'missing':
            return None, None
        data = self.p.stdout.read(int(hdr[2])); self.p.stdout.read(1)
        return hdr[0], data


def closure(g, rev, roots):
    seen, todo, blobs = set(), list(roots), {}
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        path = m.replace('.', '/') + '.lean'
        oid, data = g.get(rev, path)
        if oid is None:
            continue          # not an atlas file (Mathlib, Init, ...): pinned by the manifest
        blobs[path] = oid
        todo.extend(IMP.findall(data.decode('utf-8', 'replace')))
    return blobs


def main():
    a = sys.argv[1:]
    i = a.index('--roots'); roots = [l.split()[0] for l in open(a[i + 1]) if l.strip()]; del a[i:i + 2]
    repo, ref, kits = a[0], a[1], a[2:]
    g = Git(repo)
    base = closure(g, ref, roots)
    pins = {p: g.get(ref, p)[0] for p in PIN}
    print('REF %s: %d atlas files in the closure of %d roots' % (ref[:12], len(base), len(roots)))
    bad = 0
    for k in kits:
        kb = closure(g, k, roots)
        diff = sorted(p for p in set(base) | set(kb) if base.get(p) != kb.get(p))
        diff += ['PIN ' + p for p in PIN if g.get(k, p)[0] != pins[p]]
        if diff:
            bad += 1; print('KIT %s DIFF %d: %s' % (k[:12], len(diff), ' '.join(diff[:20])))
        else:
            print('KIT %s SAME %d files (+ toolchain, manifest, lakefile)' % (k[:12], len(kb)))
    print('CLOSURE_IDENTICAL' if not bad else 'CLOSURE_DIFFERS')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
