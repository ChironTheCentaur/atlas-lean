#!/usr/bin/env python3
"""Rewrite the membership proofs of a cut cell's TOP module only (v2).

The split top module proves `theorem H : ∀ q ∈ L, body := by intro..; simp only [L,..] at h; rcases h with rfl|..;
· exact H_0 ..` and `theorem hgs : .. := by rfl`.  On three-sweep cells at elevation 31 the numbers x_i / xg_i are
`ofChunksTree320 [..]` over ~8,000 chunks, and matching `(tuple).2.2.2.2` against `x_i` made Lean unfold x_i:
"maximum recursion depth" (PC, ge T000_mmm_j012_c0).  v2 never asks for that unfolding:
  * each membership proof becomes  `by unfold L; exact List.forall_mem_cons.2 ⟨(by dsimp only; exact H_0), ..⟩`
    (`dsimp only` reduces the tuple projections first, so `exact` meets its own statement syntactically);
  * `hgs` becomes  `by simp only [gs, ps, qg_0, .., List.map_cons, List.map_nil, List.flatten_cons, ..]`.
Statements and every other line are unchanged; sub-modules are not touched, so their oleans stay valid.
Accepts an original top module or one rewritten by v1 (`unfold L` + `exact List.forall_mem_cons.2 ⟨H_0, ..⟩`).

usage: fix_top.py TOP.lean [OUT.lean]    (OUT defaults to TOP in place)
prints the number of rewritten blocks; exit 2 if a block is not of the expected shape.
"""
import re, sys

src = sys.argv[1]; out = sys.argv[2] if len(sys.argv) > 2 else src
lines = open(src, encoding='utf-8').read().split('\n')
res, i, nfix, ngs = [], 0, 0, None

def chain(L, names):
    base = re.match(r'(\w+)_0$', names[0]).group(1) if names and re.match(r'(\w+)_0$', names[0]) else None
    if base is None or names != ['%s_%d' % (base, k) for k in range(len(names))]:
        print('UNEXPECTED names %s' % names[:3], file=sys.stderr); sys.exit(2)
    term = 'List.forall_mem_nil _'
    for nm in reversed(names):
        term = 'List.forall_mem_cons.2 ⟨(by dsimp only; exact %s), %s⟩' % (nm, term)
    return ['  unfold %s' % L, '  exact ' + term]

while i < len(lines):
    ln = lines[i]
    after_by = bool(res) and res[-1].rstrip().endswith(':= by')
    m = re.match(r'  intro (\w+) (\w+)$', ln)
    if m and after_by and i + 2 < len(lines):
        v, hv = m.groups()
        ms = re.match(r'  simp only \[(\w+), List\.mem_cons, List\.not_mem_nil, or_false\] at %s$' % hv, lines[i + 1])
        mr = re.match(r'  rcases %s with rfl( \| rfl)*$' % hv, lines[i + 2])
        if ms and mr:
            L = ms.group(1); nalt = lines[i + 2].count('rfl')
            j = i + 3; names = []
            while j < len(lines) and re.match(r'  · exact \w+$', lines[j]):
                names.append(lines[j].split()[-1]); j += 1
            if len(names) != nalt: print('UNEXPECTED bullets at %d' % (i + 1), file=sys.stderr); sys.exit(2)
            res += chain(L, names); nfix += 1
            if L == 'gs': ngs = len(names)
            i = j; continue
    m = re.match(r'  unfold (\w+)$', ln)
    if m and after_by and i + 1 < len(lines) and lines[i + 1].startswith('  exact List.forall_mem_cons.2 ⟨'):
        L = m.group(1)
        names = re.findall(r'List\.forall_mem_cons\.2 ⟨(?:\(by dsimp only; exact )?(\w+)\)?,', lines[i + 1])
        res += chain(L, names); nfix += 1
        if L == 'gs': ngs = len(names)
        i += 2; continue
    res.append(ln); i += 1
# hgs: rfl -> simp only unfolding (needs the number of groups, read from the gs chains above)
txt = '\n'.join(res)
pat = 'theorem hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2) := by\n  rfl\n'
if pat in txt:
    if not ngs: print('hgs found but no gs chain', file=sys.stderr); sys.exit(2)
    qs = ', '.join('qg_%d' % k for k in range(ngs))
    txt = txt.replace(pat, pat.replace('  rfl\n', '  simp only [gs, ps, %s, List.map_cons, List.map_nil, List.flatten_cons,\n'
                                       '    List.flatten_nil, List.cons_append, List.nil_append, List.append_nil]\n' % qs))
    nfix += 1
open(out, 'w', encoding='utf-8').write(txt)
print(nfix)
