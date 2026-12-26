#!/usr/bin/env python3
"""Rewrite a generated Lean module so that no line exceeds 100 characters (the repo's style limit).

usage: wrap100.py FILE.lean [--check]

* an integer literal of more than 70 digits becomes `(zn [d_1, ..., d_m])`, its base-2^256 digits (most
  significant first), with `def zn (l : List ℕ) : ℕ := l.foldl (fun a d => a * 2 ^ 256 + d) 0`
  inserted after the module's `namespace` line; `(-N)` becomes `(-(zn [...] : ℤ))`. Every rewrite is checked
  by folding the digits back in Python and comparing with the original literal;
* an `open A B C ...` line is split into several `open` lines;
* any other long line is broken at spaces, continuation lines indented 4 more than the line.
Lines inside `/- ... -/` comments are only broken at spaces.
"""
import re, sys

W = 100
CH = 70


def digits256(n):
    ds = []
    while n: ds.append(n % (1 << 256)); n >>= 256
    return ds[::-1] or [0]


def fold(ds):
    v = 0
    for d in ds: v = v * (1 << 256) + d
    return v


def rewrite(src):
    out = []
    checks = []
    for line in src.split('\n'):
        if len(line) <= W:
            out.append(line); continue
        ind = ' ' * (len(line) - len(line.lstrip(' ')) + 4)
        if line.startswith('open '):
            names = line.split()[1:]
            cur = 'open'
            for nm in names:
                if len(cur) + 1 + len(nm) > W:
                    out.append(cur); cur = 'open ' + nm
                else:
                    cur += ' ' + nm
            out.append(cur); continue

        def zs(d):
            ds = digits256(int(d)); checks.append((d, ds))
            return 'zn [%s]' % (',\n' + ind).join(map(str, ds))

        def rep(m):
            if m.group(1): return '(-(%s : ℤ))' % zs(m.group(1))
            return '(%s)' % zs(m.group(2))
        line2 = re.sub(r'\(-(\d{%d,})\)|(?<![A-Za-z_0-9.])(\d{%d,})(?![A-Za-z_0-9])' % (CH + 1, CH + 1), rep, line)
        # break remaining long physical lines at spaces
        for pl in line2.split('\n'):
            while len(pl) > W:
                cut = pl.rfind(' ', len(ind), W)
                if cut <= len(ind):
                    break
                out.append(pl[:cut]); pl = ind + pl[cut + 1:]
            out.append(pl)
    return '\n'.join(out), checks


if __name__ == '__main__':
    p = sys.argv[1]
    src = open(p).read()
    new, checks = rewrite(src)
    for d, ds in checks:
        assert fold(ds) == int(d), d[:20]
    if checks:
        m = re.search(r'^namespace [^\n]*\n', new, re.M)
        assert m, 'no namespace line'
        new = (new[:m.end()] + '\n/-- A natural number from its base-`2²⁵⁶` digits, most significant first. -/\n'
               'def zn (l : List ℕ) : ℕ := l.foldl (fun a d => a * 2 ^ 256 + d) 0\n' + new[m.end():])
    bad = [i + 1 for i, l in enumerate(new.split('\n')) if len(l) > W]
    if '--check' in sys.argv:
        print('numerals rewritten %d, long lines left %d' % (len(checks), len(bad)))
        sys.exit(0)
    open(p, 'w').write(new)
    print('%s: numerals rewritten %d, long lines left %d' % (p, len(checks), len(bad)))
    if bad: sys.exit(1)
