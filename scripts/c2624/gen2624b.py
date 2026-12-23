"""BB7-T2f kill test generator: gen2624b.py CHART.json TAG B C S OUTDIR [PLANT]
Like gen_atlas.py (T1a), but every piece of <= S boxes starts from its own literal tensors (the root
data halved along the piece's path by the engine model, which mirrors PackedBernstein.halve), so a
piece's kernel cost does not include the path from the root.  Writes OUTDIR/<TAG>_<i>.lean, one module
per piece (header + cfg + hx/hy + one theorem), and prints a JSON summary.  PLANT 'leaf' flips the last
leaf of the last piece (P <-> G): that piece must be refused by the kernel."""
import sys, json, hashlib, os
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as M
import textwrap
path, tag, B, C, S, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
plant = sys.argv[7] if len(sys.argv) > 7 else ''
SRC = os.environ['T2F_SRC']; MD5 = os.environ['T2F_MD5']
import pickle
_ck = os.path.join(os.environ.get('T2F_CACHE', '/home/user/w/cache'), '%s_%d_%d.pkl' % (
    hashlib.sha256(open(path, 'rb').read()).hexdigest()[:16], B, C))
cached = os.path.exists(_ck)
if cached:
    st, tree, x, y, kp, ref0 = pickle.load(open(_ck, 'rb'))   # the refined run below, cached by chart sha
else:
    st, tree, (x, y, kp) = M.run(path, B, C)
d, shape, p, g = M.load(path)
E = M.Engine(shape, B, C)
if y is None: y = E.pack([0] * E.N)   # no Gram condition: G = 0, so a G leaf can never pass
live = [a for a in range(3) if shape[a] > 1]
ref = dict(refined=0, fail=0)
def leaf(xx, yy):
    if E.leafP(xx): return 'P'
    if E.leafG(yy): return 'G'
    m = M.multiplier(E.unpack(xx), E.unpack(yy))
    if m is not None and max(m.numerator, m.denominator).bit_length() <= C and \
            E.leafM(xx, yy, m.numerator, m.denominator):
        return ['M', m.numerator, m.denominator]
    return None
def fix(t, xx, yy, extra=0):
    """re-run the engine model's tree; a leaf the rounded data cannot close is split further
    (round robin over the live axes, at most 9 extra levels)"""
    if not (isinstance(t, list) and t[0] != 'M'):
        if t != 'F':
            return t
        lf = leaf(xx, yy)
        if lf is not None:
            return lf
        if extra >= 9:
            ref['fail'] += 1; return 'F'
        ref['refined'] += 1
        a = live[extra % len(live)]
        return [a] + [fix('F', E.halve(xx, a, s_, False), E.halve(yy, a, s_, True), extra + 1) for s_ in (0, 1)]
    a = t[0]
    return [a] + [fix(t[1 + s_], E.halve(xx, a, s_, False), E.halve(yy, a, s_, True), extra) for s_ in (0, 1)]
if cached:
    ref.update(ref0)
elif st['fail']:
    tree = fix(tree, x, y)
assert ref['fail'] == 0, (st, ref)
if not cached:
    os.makedirs(os.path.dirname(_ck), exist_ok=True)
    pickle.dump((st, tree, x, y, kp, dict(ref)), open(_ck, 'wb'))
sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
def isn(t): return isinstance(t, list) and t[0] != 'M'
def boxes(t): return 1 + boxes(t[1]) + boxes(t[2]) if isn(t) else 1
def lt(t):
    if t == 'P': return '.P'
    if t == 'G': return '.G'
    if t[0] == 'M': return '(.M %d %d)' % (t[1], t[2])
    return '(.node %d %s %s)' % (t[0], lt(t[1]), lt(t[2]))
pieces, top = [], [0]
def cut(t, xx, yy):
    if boxes(t) <= S or not isn(t):
        pieces.append((t, xx, yy)); return
    top[0] += 1
    a = t[0]
    for s in (0, 1):
        cut(t[1 + s], E.halve(xx, a, s, False), E.halve(yy, a, s, True))
cut(tree, x, y)
assert sum(boxes(t) for t, _, _ in pieces) + top[0] == boxes(tree) >= d['boxes']
if plant.startswith('leaf'):
    pi = int(plant.split(':')[1]) if ':' in plant else len(pieces) - 1
    t, hx, hy = pieces[pi]
    def last(t):
        if isn(t): return [t[0], t[1], last(t[2])]
        return 'G' if t == 'P' else 'P'
    pieces[pi] = (last(t), hx, hy)
def wrap(s, w=96):
    out, line = [], ''
    for tok in s.split(' '):
        if line and len(line) + 1 + len(tok) > w:
            out.append(line); line = '    ' + tok
        else:
            line = tok if not line else line + ' ' + tok
    out.append(line)
    return '\n'.join(out)
def hexlit(v):
    """balanced form: `cat k a b = a * 2 ^ k + b`, leaves are 320-bit hex chunks, so the kernel builds the
    number in O(n log n) bits instead of the O(n^2) of a left fold"""
    h = '%x' % v
    h = '0' * (-len(h) % 80) + h
    ch = ['0x' + h[i:i + 80] for i in range(0, len(h), 80)]
    def bal(lo, hi):
        if hi - lo == 1: return ch[lo]
        m = (lo + hi) // 2
        return '(cat %d %s %s)' % (320 * (hi - m), bal(lo, m), bal(m, hi))
    return wrap(bal(0, len(ch)), 98)
HDR = '''/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernstein

/-!
# Packed Bernstein kill test, Jaswal pair (26,24): chart %(tag)s, piece %(i)d

%(para)s
-/

@[expose] public section

set_option maxRecDepth 100000
set_option Elab.async false

namespace PackedBernstein.Jaswal2624.%(tag)s.P%(i)d

open PackedBernstein

/-- `a` above `k` bits of `b`: the literals below are balanced trees of 320-bit chunks. -/
def cat (k a b : Nat) : Nat := a * 2 ^ k + b

/-- The layout of the chart's packed tensors. -/
def cfg : Cfg := ⟨%(W)d, %(O)d, %(B)d, %(n0)d, %(n1)d, %(n2)d⟩

'''
PARA = ('A benchmark, not a mathematical statement: the theorem says only that the computation accepts '
        'this data. Chart %(idx)d of the sign tests that the deposit checker runs on `%(src)s` (MANIFEST md5 '
        '`%(md5)s`) of M. Jaswal, *The sphere packing problem in dimension 4*, data deposit '
        '`sphere-packing-dimension-4-data` (doi:10.5281/zenodo.25255648; certificates CC BY 4.0, checker '
        'MIT); shape %(shape)s, dump sha256 `%(sha)s`. Root data rounded at %(B)d bits, multipliers of at '
        'most %(C)d bits; piece %(i)d of %(np)d of the checker\'s tree (refined where the rounded data '
        'needs it), %(nb)d boxes here, started from the root halved along its path. Generated by script '
        '(`gen2624b.py`); no number was typed.')
os.makedirs(outdir, exist_ok=True)
for i, (t, hx, hy) in enumerate(pieces):
    kw = dict(tag=tag, i=i, idx=d['index'], src=SRC, md5=MD5, shape='×'.join(map(str, shape)), sha=sha,
              B=B, C=C, np=len(pieces), nb=boxes(t), W=E.W, O=E.O, n0=shape[0], n1=shape[1], n2=shape[2])
    kw['para'] = textwrap.fill(PARA % kw, 100, break_long_words=False, break_on_hyphens=False)
    L = [HDR % kw]
    L.append('/-- Start data for `-P`. -/\nnoncomputable def hx : Nat :=\n  %s\n' % hexlit(hx))
    L.append('/-- Start data for the Gram determinant. -/\nnoncomputable def hy : Nat :=\n  %s\n' % hexlit(hy))
    L.append('/-- The piece of the tree. -/\ndef pc : Tree :=\n  %s\n' % wrap(lt(t)))
    L.append('theorem ok : check cfg pc hx hy = true := by\n  decide +kernel\n')
    L.append("/-- info: 'PackedBernstein.Jaswal2624.%s.P%d.ok' depends on axioms: [propext] -/\n"
             '#guard_msgs in\n#print axioms ok\n' % (tag, i))
    L.append('end PackedBernstein.Jaswal2624.%s.P%d\n' % (tag, i))
    open(os.path.join(outdir, '%s_%d.lean' % (tag, i)), 'w').write('\n'.join(L))
print(json.dumps(dict(refined=ref['refined'], tree_boxes=boxes(tree), chart=path, sha=sha, B=B, W=E.W, N=E.N, kp=kp, boxes=d['boxes'], pieces=len(pieces),
                      top=top[0], sizes=[boxes(t) for t, _, _ in pieces])))
