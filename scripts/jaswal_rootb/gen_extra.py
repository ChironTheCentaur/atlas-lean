"""Generate the Lean data of the fields `augdeg` and `extra` (lem:root(b)) of one deposit file.

    python3 -I gen_extra.py CHECKER_DIR FILE.json OUT.lean MODNAME [PLANT]

Writes `tab : ExtraTab c` (Cases/Pairs/RootB/FileDataB.lean) with the file's `augdeg` and `extra`
copied as integers (no scaling: the common factor `lamS` of the base `FileTab` enters as the
argument of `ExtraTab.rb`), and proves in the module

  * `tab_augOK`  : the further block has at most the powers of the block of `fcls` (lem:root(b)),
  * `tab_symOK`, `tab_sym` : every `F′_{r,k}` is symmetric, so `FBSym (tab.rb lam)`,
  * `tab_FB_psd` : every `F′_{r,k}` is positive semidefinite (rounded congruence of the matrix
    padded by one zero row and column, `ExtraTab.fbm_psd`), for every `lam ≥ 0`.

Binding: before writing, the generator (1) re-reads the tables it emits and asserts they equal the
file's `augdeg`/`extra` exactly, and (2) runs `check_rows.py` (the Lean reading `idxB`/G1R/G2R/G3R
against the deposit checker's own `extra_rows`) on the same file, which must exit 0. The module
records the sha256 of the deposit file.

PLANT (self-tests; each must make the Lean module fail to build):
  cong  the first congruence certificate's last diagonal entry is negated,
  sym   one off-diagonal entry of `extra[0][1]` is changed on one side only (the generator's own
        PSD step is run on the symmetrised pristine matrix, so only the Lean `symOK` can catch it).
"""
import hashlib
import json
import os
import subprocess
import sys
import textwrap
from fractions import Fraction as Q
from math import isqrt

sys.set_int_max_str_digits(0)
ck, path, out, modname = sys.argv[1:5]
PLANT = sys.argv[5] if len(sys.argv) > 5 else ''
assert PLANT in ('', 'cong', 'sym'), PLANT
raw_bytes = open(path, 'rb').read()
sha = hashlib.sha256(raw_bytes).hexdigest()
raw = json.loads(raw_bytes)
c = len(raw['n'])
aug = [[int(v) for v in g] for g in raw['augdeg']]
ext = [[[[int(v) for v in row] for row in M] for M in r] for r in raw['extra']]
FCLS = 1
assert all(len(g) == c + 1 for g in aug), 'augdeg shape'
assert all(len(row) == len(M) for r in ext for M in r for row in M), 'extra not square'

# (2) the reading of these fields equals the deposit checker's extra_rows
here = os.path.dirname(os.path.abspath(__file__))
rc = subprocess.run([sys.executable, '-I', os.path.join(here, 'check_rows.py'), ck, path],
                    capture_output=True, text=True)
sys.stdout.write(rc.stdout)
assert rc.returncode == 0 and rc.stdout.startswith('EQUAL'), 'check_rows.py did not pass'

pristine = json.loads(json.dumps(ext))
if PLANT == 'sym':
    ext[0][1][1][2] += 1          # one side of a symmetric pair only
emit_aug, emit_ext = aug, ext


def linv(M):
    n = len(M)
    A = [[Q(v) for v in r] for r in M]
    P = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    for j in range(n):
        if A[j][j] == 0:
            assert all(x == 0 for x in A[j]) and all(x == int(i == j) for i, x in enumerate(P[j])), \
                'zero pivot off a zero row'
            continue
        assert A[j][j] > 0, 'negative pivot'
        for i in range(j + 1, n):
            f = A[i][j] / A[j][j]
            if f == 0:
                continue
            A[i] = [x - f * y for x, y in zip(A[i], A[j])]
            for r in A:
                r[i] = r[i] - f * r[j]
            P[i] = [x - f * y for x, y in zip(P[i], P[j])]
    return P, [A[i][i] for i in range(n)]


def rnd(x, s, d):
    """round(x * 2^s / sqrt(d)), x a Fraction, d > 0 a Fraction (any rounding: checked exactly)."""
    if x == 0:
        return 0
    F = x * x * 4 ** s / d
    v = (isqrt(F.numerator * 4 // F.denominator) + 1) // 2
    return v if x > 0 else -v


def rounded(M, P, dd, s):
    n = len(M)
    Pt = []
    for i in range(n):
        if dd[i] == 0:
            Pt.append([int(i == j) for j in range(n)])
            continue
        Pt.append([rnd(x, s, dd[i]) if j <= i else 0 for j, x in enumerate(P[i])])
    if any(Pt[i][i] <= 0 for i in range(n)):
        return None
    R = [[sum(Pt[i][k] * M[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    S = [[sum(R[i][t] * Pt[j][t] for t in range(n)) for j in range(n)] for i in range(n)]
    for i in range(n):
        if any(S[i][j] != S[j][i] for j in range(n)):
            return None
        if sum(abs(x) for x in S[i]) > 2 * S[i][i]:
            return None
    return Pt


def cert(S):
    m = max([len(S)] + [len(r) for r in S])
    Z = [[(S[i][j] if i < len(S) and j < len(S[i]) else 0) for j in range(m + 1)]
         for i in range(m + 1)]
    Zs = [[Z[min(i, j)][max(i, j)] for j in range(m + 1)] for i in range(m + 1)]
    P, dd = linv(Zs)
    for sb in range(8, 1024, 8):
        Pt = rounded(Zs, P, dd, sb)
        if Pt:
            return m, [v for row in Pt for v in row]
    raise AssertionError('no rounded congruence')


def pack(vals):
    w = max([abs(v) for v in vals] + [1]).bit_length() + 2
    z = 0
    for i, v in enumerate(vals):
        z |= (v + (1 << (w - 1))) << (w * i)
    return w, len(vals), z


def hexlit(v):
    h = '%x' % v
    h = '0' * (-len(h) % 80) + h
    return 'ofChunks [\n    ' + ',\n    '.join('0x' + h[i:i + 80] for i in range(0, len(h), 80)) + ']'


def mat_lean(M):
    """The rows of `M` as a Lean list literal, one row per block of lines, every line <= 100."""
    lines = ['  [']
    for i, row in enumerate(M):
        rs = '[' + ', '.join(str(v) for v in row) + ']' + (',' if i + 1 < len(M) else '')
        lines += textwrap.wrap(rs, 96, initial_indent='   ', subsequent_indent='    ',
                               break_long_words=False, break_on_hyphens=False)
    lines.append('  ]')
    return '\n'.join(lines)


def chain(n, f):
    e = 'lt_zero_all'
    for k in range(n):
        e = 'lt_succ_all (%s) %s' % (e, f(k))
    return e


def wrapl(s, ind):
    return '\n'.join(textwrap.wrap(s, 100 - ind, initial_indent=' ' * ind,
                                   subsequent_indent=' ' * ind, break_long_words=False,
                                   break_on_hyphens=False))


L = []
L.append('/-\nCopyright (c) 2026 ATLAS contributors. All rights reserved.\n'
         'Released under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n')
L.append('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.FileDataB\n')
rel = path.split('certificates/')[-1]
L.append('/-!\n# The fields `augdeg` and `extra` of `%s` (generated by `gen_extra.py`)\n\n'
         'sha256 of the deposit file: `%s`.\n\n'
         'The tables as `ExtraTab` (copied unscaled; `tab.rb lamS` puts them on the scale of the base\n'
         '`FileTab`), with `tab_augOK`, `tab_sym` (`FBSym`) and `tab_FB_psd` (every `F′_{r,k}` positive\n'
         'semidefinite, for every `lam ≥ 0`). The generator checked, before writing, that these tables are\n'
         'the file\'s and that their reading equals the deposit checker\'s `extra_rows`\n'
         '(`check_rows.py`).\n-/\n' % (rel, sha))
L.append('@[expose] public section\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n'
         'set_option Elab.async false\n')
L.append('namespace D4Packing.CasePairs.RootB.%s\n' % modname)
L.append('open D4Packing.CasePairs D4Packing.MarkedBridge D4Packing.CasePairs.RootB\n')
for r in range(len(emit_ext)):
    for k in range(len(emit_ext[r])):
        L.append('/-- `F′_{%d,%d}`. -/\ndef m%d_%d : List (List ℤ) :=\n%s\n'
                 % (r, k, r, k, mat_lean(emit_ext[r][k])))
extl = ['[' + ', '.join('m%d_%d' % (r, k) for k in range(len(emit_ext[r]))) + ']'
        for r in range(len(emit_ext))]
L.append('/-- The fields `augdeg` and `extra` of the file. -/\ndef tab : ExtraTab %d where\n'
         '  fcls := %d\n  aug := %s\n  ext := [%s]\n'
         % (c, FCLS, json.dumps(emit_aug).replace(',', ', ').replace(',  ', ', '), ', '.join(extl)))
L.append('theorem tab_augOK : tab.augOK = true := by decide +kernel\n')
L.append('theorem tab_symOK : tab.symOK = true := by decide +kernel\n')
L.append('theorem tab_sym (lam : ℤ) : FExRootB.FBSym (tab.rb lam) := tab.fbSym lam tab_symOK\n')
first = True
for r in range(len(emit_ext)):
    for k in range(len(emit_ext[r])):
        m, PL = cert(emit_ext[r][k])
        if PLANT == 'cong' and first:
            PL[-1] = -PL[-1]
        first = False
        w, n_, z = pack(PL)
        L.append('noncomputable def P%d_%d : List ℤ :=\n  ints %d %d (%s)\n'
                 % (r, k, w, n_, hexlit(z).replace('\n', '\n  ')))
        L.append('theorem psd%d_%d {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin %d) ι)\n'
                 '    {lam : ℤ} (hlam : 0 ≤ lam) : ((tab.rb lam).FBm S %d %d).PosSemidef :=\n'
                 '  tab.fbm_psd S hlam (r := %d) (k := %d) (m := %d) (PL := P%d_%d) (by decide +kernel)\n'
                 '    (by decide +kernel)\n' % (r, k, c, r, k, r, k, m, r, k))
asm = ['/-- **Every `F′_{r,k}` of the file is positive semidefinite** (the hypothesis `hFB` of',
       '`FormDataB.isCertificateF` / `markedData_ofB`). -/',
       'theorem tab_FB_psd {ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin %d) ι) {lam : ℤ}' % c,
       '    (hlam : 0 ≤ lam) : ∀ r k, k < (tab.rb lam).nb r → ((tab.rb lam).FBm S r k).PosSemidef := by',
       '  intro r',
       '  fin_cases r']
for r in range(c):
    nr = len(emit_ext[r]) if r < len(emit_ext) else 0
    asm += ['  · show ∀ k < %d, ((tab.rb lam).FBm S %d k).PosSemidef' % (nr, r),
            '    exact', wrapl(chain(nr, lambda k: '(psd%d_%d S hlam)' % (r, k)), 6)]
L.append('\n'.join(asm) + '\n')
L.append('end D4Packing.CasePairs.RootB.%s\n' % modname)
txt = '\n'.join(L)

# (1) parse the emitted tables back out of the module text and compare with the file
import re
back = {}
for mm in re.finditer(r'def m(\d+)_(\d+) : List \(List ℤ\) :=\n(.*?)\n\n', txt, re.S):
    back[int(mm.group(1)), int(mm.group(2))] = json.loads(mm.group(3).replace('\n', ' '))
keys = {(r, k) for r in range(len(pristine)) for k in range(len(pristine[r]))}
assert set(back) == keys, 'emitted matrix keys != file keys'
same = all(back[r, k] == pristine[r][k] for (r, k) in keys)
am = re.search(r'  aug := (.*)\n', txt)
same = same and json.loads(am.group(1)) == [[int(v) for v in g] for g in raw['augdeg']]
print('parse-back of emitted tables vs file:', 'EQUAL' if same else 'DIFF')
assert same or PLANT == 'sym', 'emitted tables != file'
assert (not same) or PLANT != 'sym', 'sym plant not visible in the emitted tables'
open(out, 'w').write(txt)
long = [l for l in txt.split('\n') if len(l) > 100]
print('wrote', out, len(txt), 'bytes; sha256 of file', sha, '; lines > 100:', len(long),
      '; plant:', PLANT or 'none')
