"""PSD module (adapted from BB7-T2d gen_psdtab2.py for the chord files; usage as there, with
NS = the data module's namespace prefix as env DATA_NS, default D4Packing.CasePairs.T2b, and
DATA_IMPORT the import prefix, default MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data).
 for a FileTab data module (T2e's Data/Fn_N.lean): every Q_k (Qfull) and
every F_{a,r,k} (Fm) of `tab` is positive semidefinite, by a rounded congruence (`congOK`).

usage: gen_psdtab.py GEN_DATA.py CHECKER_MARKED FILE.json SIDECONDS.json n N DATA.lean OUT.lean [PLANT]
Runs T2e's gen_data.py on the file (into a scratch path) and asserts its output is byte-identical
to DATA.lean (the committed data module), then takes the tables (Qn, newroot) from that run.
Each matrix S (m x m, m = its shape bound) is padded by one zero row/column; P is the rounded,
scaled L^-1 of the padded matrix (zero pivots only on zero rows, where P is the unit row).
PLANT 'cong': the first certificate's last diagonal entry of P is negated (the check must fail).
"""
import sys, os, runpy, hashlib, tempfile, textwrap, json
import mpmath as mp
mp.mp.prec = 1200
sys.set_int_max_str_digits(0)
from fractions import Fraction as Q

# usage: gen_psdtab2.py DATA.lean OUT.lean PLANT|- GEN.py ARG... (GEN's args with OUT.lean and MODNAME
# last two, as gen_data_m2.py / gen_data_pole.py take them; SRC = the deposit file = GEN's 2nd arg)
data, out, PLANT = sys.argv[1:4]
PLANT = '' if PLANT == '-' else PLANT
gd, gargs = sys.argv[4], sys.argv[5:]
src = gargs[1]
md = os.path.basename(data)[:-5]
tmp = tempfile.mkdtemp()
tout = os.path.join(tmp, 'D.lean')
argv0 = sys.argv
sys.argv = [gd] + gargs + [tout, os.environ.get('DATA_NS', 'D4Packing.CasePairs.T2b') + '.' + md]
G = runpy.run_path(gd, run_name='__main__')
sys.argv = argv0
assert open(tout, 'rb').read() == open(data, 'rb').read(), 'generator output != committed data module'
dsha = hashlib.sha256(open(data, 'rb').read()).hexdigest()
fsha = hashlib.sha256(open(src, 'rb').read()).hexdigest()
c, Qn, newroot = G['c'], G['Qn'], G['newroot']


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


def rounded(M, P, dd, s):
    n = len(M)
    Pt = []
    for i in range(n):
        if dd[i] == 0:
            Pt.append([int(i == j) for j in range(n)])
            continue
        sc = mp.mpf(2) ** s / mp.sqrt(mp.mpf(dd[i].numerator) / dd[i].denominator)
        Pt.append([int(mp.nint(mp.mpf(x.numerator) / x.denominator * sc)) if j <= i else 0
                   for j, x in enumerate(P[i])])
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


def cert(S):
    m = max([len(S)] + [len(r) for r in S])
    Z = [[(S[i][j] if i < len(S) and j < len(S[i]) else 0) for j in range(m + 1)] for i in range(m + 1)]
    P, dd = linv(Z)
    for sb in range(8, 1024, 8):
        Pt = rounded(Z, P, dd, sb)
        if Pt:
            return m, [v for row in Pt for v in row]
    raise AssertionError('no rounded congruence')


body, names = [], []
first = [True]


def emit(nm, S, stmt, call):
    m, PL = cert(S)
    if PLANT == 'cong' and first[0]:
        PL[-1] = -PL[-1]
    first[0] = False
    w, k, z = pack(PL)
    body.append('noncomputable def P_%s : List ℤ :=\n  ints %d %d (%s)\n' %
                (nm, w, k, hexlit(z).replace('\n', '\n  ')))
    body.append('theorem psd_%s : %s :=\n  %s (m := %d) (PL := P_%s) (by decide +kernel)\n'
                '    (by decide +kernel)\n' % (nm, stmt, call, m, nm))
    names.append(nm)


K = len(Qn)
for k in range(K):
    emit('Q%d' % (k + 1), Qn[k], '(tab.fd.Qfull %d).PosSemidef' % (k + 1), 'tab.qfull_psd')
nr = {}
for a in range(2):
    for r in range(c):
        nr[a, r] = len(newroot[a][r])
        for k in range(nr[a, r]):
            emit('F%d_%d_%d' % (a, r, k), newroot[a][r][k],
                 '(tab.fd.Fm %d %d %d).PosSemidef' % (a, r, k),
                 'tab.fm_psd (α := %d) (r := %d) (k := %d)' % (a, r, k))


def chain(n, f):
    e = 'lt_zero_all'
    for k in range(n):
        e = 'lt_succ_all (%s) %s' % (e, f(k))
    return e


def wrapl(s, ind):
    return '\n'.join(textwrap.wrap(s, 100 - ind, initial_indent=' ' * ind, subsequent_indent=' ' * ind,
                                   break_long_words=False, break_on_hyphens=False))


asm = ['theorem tab_Q_psd : ∀ k < tab.fd.K, (tab.fd.Qfull (k + 1)).PosSemidef := by',
       '  rw [show tab.fd.K = %d from rfl]' % K, '  exact', wrapl(chain(K, lambda k: 'psd_Q%d' % (k + 1)), 4), '']
for a in range(2):
    for r in range(c):
        asm += ['theorem tab_F_psd_%d_%d : ∀ k < tab.fd.nr %d %d, (tab.fd.Fm %d %d k).PosSemidef := by'
                % (a, r, a, r, a, r),
                '  rw [show tab.fd.nr %d %d = %d from rfl]' % (a, r, nr[a, r]), '  exact',
                wrapl(chain(nr[a, r], lambda k: 'psd_F%d_%d_%d' % (a, r, k)), 4), '']
asm += ['/-- **The forms of the file are positive semidefinite**, as `markedData_of` needs them. -/',
        'theorem tab_F_psd : ∀ α r k, k < tab.fd.nr α r → (tab.fd.Fm α r k).PosSemidef := by',
        '  intro α r', '  fin_cases α <;> fin_cases r', '  exacts [' +
        ', '.join('tab_F_psd_%d_%d' % (a, r) for a in range(2) for r in range(c)) + ']', '']
ns = os.environ.get('DATA_NS', 'D4Packing.CasePairs.T2b') + '.' + md
imp = os.environ.get('DATA_IMPORT', 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Data')
txt = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.PsdTab
public import %s.%s

/-!
# The forms of `%s` are positive semidefinite

Generated by `gen_psd_chord.py`.

sha256 of the deposit file: `%s`;
sha256 of the data module `%s.lean`:
`%s`.

Each `Q_k` and `F_{α,r,k}` of `tab` by a rounded congruence of the matrix padded by one zero row
and column (`FileTab.qfull_psd`, `FileTab.fm_psd`); `tab_Q_psd` and `tab_F_psd` are the
hypotheses of `markedData_of`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace %s

open D4Packing.CasePairs D4Packing.MarkedBridge

%s
%s
end %s
''' % (imp, md, src.split('certificates/')[-1], fsha, md, dsha, ns, '\n'.join(body), '\n'.join(asm), ns)
os.makedirs(os.path.dirname(out) or '.', exist_ok=True)
open(out, 'w').write(txt)
print(json.dumps(dict(file=src, sha=fsha, data_sha=dsha, mats=names, out=out)))
