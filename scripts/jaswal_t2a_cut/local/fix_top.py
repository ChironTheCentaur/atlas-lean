#!/usr/bin/env python3
"""Rewrite the membership proofs of a cut cell's TOP module only.

The split top module proves  `theorem H : ∀ q ∈ L, body := by intro..; simp only [L,..] at h; rcases h with rfl|..; · exact H_0 ..`.
With 46 pieces (ge three-sweep cells) that proof hit "maximum recursion depth" on the PC.  This rewrites each such
proof to a term:  `by unfold L; exact List.forall_mem_cons.2 ⟨H_0, List.forall_mem_cons.2 ⟨H_1, .. List.forall_mem_nil _⟩⟩`
(chunk-free, no rcases, no simp).  Statements are unchanged; every other line of the file is unchanged; sub-modules are
not touched, so their oleans stay valid.

usage: fix_top.py TOP.lean [OUT.lean]    (OUT defaults to TOP in place)
exit 0 and prints the number of rewritten blocks; exit 2 if a block's bullet list is not exactly X_0..X_{n-1} in order.
"""
import re, sys

src = sys.argv[1]; out = sys.argv[2] if len(sys.argv) > 2 else src
lines = open(src, encoding='utf-8').read().split('\n')
res, i, nfix = [], 0, 0
while i < len(lines):
    ln = lines[i]
    m = re.match(r'  intro (\w+) (\w+)$', ln)
    if m and i + 2 < len(lines) and res and res[-1].rstrip().endswith(':= by'):
        v, hv = m.groups()
        ms = re.match(r'  simp only \[(\w+), List\.mem_cons, List\.not_mem_nil, or_false\] at %s$' % hv, lines[i + 1])
        mr = re.match(r'  rcases %s with rfl( \| rfl)*$' % hv, lines[i + 2])
        if ms and mr:
            L = ms.group(1)
            nalt = lines[i + 2].count('rfl')
            j = i + 3; names = []
            while j < len(lines) and re.match(r'  · exact \w+$', lines[j]):
                names.append(lines[j].split()[-1]); j += 1
            base = re.match(r'(\w+)_0$', names[0]).group(1) if names and re.match(r'(\w+)_0$', names[0]) else None
            if base is None or names != ['%s_%d' % (base, k) for k in range(len(names))] or len(names) != nalt:
                print('UNEXPECTED bullet list at line %d' % (i + 1), file=sys.stderr); sys.exit(2)
            term = 'List.forall_mem_nil _'
            for nm in reversed(names):
                term = 'List.forall_mem_cons.2 ⟨%s, %s⟩' % (nm, term)
            res.append('  unfold %s' % L)
            res.append('  exact ' + term)
            nfix += 1; i = j; continue
    res.append(ln); i += 1
open(out, 'w', encoding='utf-8').write('\n'.join(res))
print(nfix)
