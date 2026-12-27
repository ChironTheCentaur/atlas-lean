#!/usr/bin/env python3
"""Rebuild one heavy piece module of a split cell (split_cell.py) as chunk modules plus a joining module.

A piece check hp_i : bindFExScaledK16 ... = true spends nearly all its memory in the piece's g3 node, the sum over
k of bil(M_k, x, y) H_k (g4/bigcell/PIECE_EVAL_SCOPE.md). T2a/FastFEx16Chunk proves the same hp_i from the values of
consecutive chunks of that sum, each checked by the kernel in its own module:
  <cell>_P<i>C<j>  noncomputable def ra<i>_<j> : HV := <value>;  hc<i>_<j> : hvBEq (g3ChunkLocalK16 ... o k) ra<i>_<j>
  <cell>_P<i>      hp_i (same statement, now from bindFExScaledK16_of_chunks) and hqB_i, as before
A piece of the k <= 15 engine (hp_i : bindFExScaled ...) is chunked the same way with T2a/FastFExChunk (the same
declarations without K16 in their names).
The chunk values come from a compiled run of g3ChunkLocalK16 (lean --run, against the built <cell>_D); they are not
trusted, the kernel checks each one. The joining module carries the sha256 of each chunk module in a comment above
`module`, and the top module's split-part line for P<i> is rewritten with the joining module's new sha256, so the top
file's sha (the cell's .ok) still binds every byte.
Needs <cell>_D built. Prints the chunk modules in build order, then the joining module.
usage: chunk_piece.py TOP.lean MODULE I [--cut 1,1,2,...] [--max-chunk-fields N] [--sizes]
"""
import re, sys, os, argparse, subprocess, hashlib, tempfile, shutil
ap = argparse.ArgumentParser(); ap.add_argument('top'); ap.add_argument('mod'); ap.add_argument('i', type=int)
ap.add_argument('--cut'); ap.add_argument('--max-chunk-fields', type=int, default=0)
ap.add_argument('--sizes', action='store_true'); ap.add_argument('--root', default=os.getcwd())
a = ap.parse_args()
I = a.i
base = os.path.splitext(a.top)[0]; pf = base + '_P%d.lean' % I
L = open(pf).read().split('\n')
ns_i = next(k for k, l in enumerate(L) if l.startswith('namespace ')); ns = L[ns_i].split()[1]
imp_i = [k for k, l in enumerate(L) if re.match(r'^public (meta )?import ', l)]
head = L[:imp_i[0]]; imps = [L[k] for k in imp_i]
opens = [l for l in L[ns_i + 1:] if l.startswith('open ')]
txt = '\n'.join(L)
K = 'K16' if re.search(r'theorem hp_%d :\n    bindFExScaledK16 ' % I, txt) else ''   # k = 16 engine, or the k <= 15 one
m = re.search((r'theorem hp_%d :\n(    bindFExScaled' + K + r' cp_%d CellTab\.P 2 \(pcs\.getD %d \(\.c 0 \[\]\)\) ks_%d (\d+)\n      \(\d+ \+ \d+\) \d+ x_%d = true) := by\n  decide \+kernel\n') % (I, I, I, I, I), txt)
assert m, 'hp_%d not in the form split_cell.py writes' % I
stmt, F = m.group(1), int(m.group(2))
mq = re.search(r'theorem hqB_%d : okBFast cp_%d x_%d = true := by decide \+kernel' % (I, I, I), txt); assert mq
mid = L[imp_i[-1] + 1:ns_i + 1 + len(opens) + 1]   # options, section, namespace, opens
S = '(%d * (cp_%d.n1 * cp_%d.n2)) (%d * cp_%d.n2) %d' % (F, I, I, F, I, F)
NODE = '(g3Node (pcs.getD %d (.c 0 [])))' % I
CH = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.' + ('FastFEx16Chunk' if K else 'FastFExChunk')
HX = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.HexInt'
# the compiled run: matrix sizes (entries) of the node, then each chunk's value
def run(cut):
    d = tempfile.mkdtemp(dir='/tmp')
    g = os.path.join(d, 'G.lean')
    open(g, 'w').write('\n'.join(['import %s_D' % a.mod, 'import ' + CH] + opens + ['open ' + ns, '''
partial def hexOf (n : Nat) (w : Nat) : String :=
  if w ≤ 64 then
    let d := Nat.toDigits 16 n; String.ofList (List.replicate (w - d.length) '0' ++ d)
  else
    let h := w / 2
    hexOf (n >>> (4 * h)) (w - h) ++ hexOf (n &&& ((1 <<< (4 * h)) - 1)) h
def hexInt (v : Int) : String :=
  let n := v.natAbs; let w := if n = 0 then 1 else n.log2 / 4 + 1
  (if v < 0 then "-" else "") ++ hexOf n w
def main (args : List String) : IO Unit := do
  let n := %s
  IO.println s!"sizes {n.2.2.2.map fun M => M.length * maxRowLen M}"
  let cut := ((args.headD "").splitOn ",").filter (· ≠ "") |>.map String.toNat!
  let mut o := 0
  for k in cut do
    let h := g3ChunkLocal%s CellTab.P 2 %s n o k
    IO.FS.writeFile s!"%s/c_{o}_{k}.txt" s!"{hexInt h.v}\\n{h.ks}\\n{h.d0} {h.d1} {h.d2}\\n"
    o := o + k
''' % (NODE, K, S, d)]))
    r = subprocess.run(['lake', 'env', 'lean', '--run', g, ','.join(map(str, cut))], cwd=a.root, capture_output=True, text=True)
    assert r.returncode == 0, 'compiled run failed: ' + r.stdout[-2000:] + r.stderr[-2000:]
    sz = eval(re.search(r'^sizes (\[.*\])$', r.stdout, re.M).group(1))
    return sz, d
sz, d0_ = run([]); shutil.rmtree(d0_)
if a.sizes: print(len(sz), sz); sys.exit(0)
if a.cut: cut = [int(x) for x in a.cut.split(',')]
else:   # greedy: consecutive matrices while the chunk's entries stay within --max-chunk-fields (one matrix at least)
    cut, cur, tot = [], 0, 0
    for s in sz:
        if cur and a.max_chunk_fields and tot + s > a.max_chunk_fields: cut.append(cur); cur, tot = 0, 0
        cur += 1; tot += s
    cut.append(cur)
assert all(k > 0 for k in cut) and sum(cut) == len(sz), 'cut %s does not cover %d matrices' % (cut, len(sz))
_, d = run(cut)
shas, o = [], 0
for j, k in enumerate(cut, 1):
    v, ks, dd = open('%s/c_%d_%d.txt' % (d, o, k)).read().split('\n')[:3]
    d0, d1, d2 = dd.split()
    body = ['/-- Chunk %d of the g3 node of piece %d: matrices %d to %d (value from a compiled run, checked below). -/' % (j, I, o, o + k - 1),
            'noncomputable def ra%d_%d : HV := ⟨hexInt%% "%s", %s, %s, %s, %s⟩' % (I, j, v, ks, d0, d1, d2), '',
            'theorem hc%d_%d : hvBEq (g3ChunkLocal%s CellTab.P 2 %s\n    %s %d %d) ra%d_%d = true := by\n  decide +kernel' % (I, j, K, S, NODE, o, k, I, j)]
    out = head + imps + ['public import ' + CH, 'public meta import ' + HX] + mid + [''] + body + ['', 'end ' + ns, '']
    p = base + '_P%dC%d.lean' % (I, j)
    open(p, 'w').write('\n'.join(out))
    shas.append(('P%dC%d' % (I, j), hashlib.sha256(open(p, 'rb').read()).hexdigest()))
    print('%s_P%dC%d\tchunk o=%d k=%d' % (a.mod, I, j, o, k))
    o += k
shutil.rmtree(d)
cks = ', '.join('(%d, ra%d_%d)' % (k, I, j) for j, k in enumerate(cut, 1))
pfs = ',\n      '.join('(g3ChunkLocal%s_eq _ _ _ _ _ _ _ _).symm.trans (eq_of_hvBEq hc%d_%d)' % (K, I, j) for j in range(1, len(cut) + 1))
body = ['theorem hp_%d :\n%s :=' % (I, stmt),
        '  bindFExScaled%s_of_chunks _ _ _ _ _ _ _ _ _ [%s]' % (K, cks),
        '    (by simp only [ChunksAre%s]; exact ⟨%s, trivial⟩)' % (K, pfs), '    (by decide +kernel)', '', mq.group(0)]
k0 = head.index('module')
h = head[:k0] + ['-- chunk %s sha256 %s' % x for x in shas] + [''] + head[k0:]
out = h + imps + ['public import %s_%s' % (a.mod, x) for x, _ in shas] + mid + [''] + body + ['', 'end ' + ns, '']
open(pf, 'w').write('\n'.join(out))
nsha = hashlib.sha256(open(pf, 'rb').read()).hexdigest()
T = open(a.top).read()
T2, n = re.subn(r'^-- split part P%d sha256 [0-9a-f]{64}$' % I, '-- split part P%d sha256 %s' % (I, nsha), T, flags=re.M)
assert n == 1, 'top module has no split-part line for P%d' % I
open(a.top, 'w').write(T2)
print('%s_P%d\tjoin of %d chunks' % (a.mod, I, len(cut)))
