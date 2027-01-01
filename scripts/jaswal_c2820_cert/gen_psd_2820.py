#!/usr/bin/env python3
"""[c2820 port of scripts/jaswal_ladder/psd/gen_psd.py @ e01ffe0a3d: only the data module, namespaces and
output path differ; the certificate code is unchanged.]
Generate RootB/Bind/F28_20_m<k>Psd.lean (was Ladder/Bind/F<N>_<m>Psd.lean): every Q_k (Qfull) and F_{a,r,k} (Fm) of a ladder box file's `tab` is
positive semidefinite, by a rounded congruence (`congOK`, PsdData.lean) -- the route of
BB7-T2d/tools/gen_psdtab.py, whose certificate core (linv, rounded, pack, hexlit, cert) is copied verbatim
(this file: scripts/jaswal_slices/psd/gen_slice_psd.py @ 1629ff1cfa with the paths and namespaces of the ladder).

The matrices are NOT read from the deposit: the script asks Lean (`#eval` of the file's own `tab.Q`,
`tab.root`, `tab.fd.K`, `tab.fd.nr`) and certifies exactly what Lean holds. The sha256 of DataM/F<N>_<m>.lean is
recorded in the module. usage (atlas-lean root, lake on PATH): gen_psd.py F22_6 [F23_5 ...] [--plant cong] [--base]
--base: the base-form files, whose table is in Ladder/Data (default Ladder/DataM).
PLANT 'cong': the first certificate's last diagonal entry of P is negated (the check must fail).
"""
import sys, os, json, hashlib, subprocess, tempfile, textwrap
import mpmath as mp
mp.mp.prec = 1200
sys.set_int_max_str_digits(0)
from fractions import Fraction as Q

ROOT = os.getcwd()
SL = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB'
MOD = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs'
args = [a for a in sys.argv[1:] if not a.startswith('--')]
DATA = 'Data'   # the 28-20 base FileTab: RootB/Data/F28_20_m<k>.lean
PLANT = 'cong' if '--plant' in sys.argv else ''
if PLANT:
    args = [a for a in args if a != 'cong']


def probe(s):
    src = ['import %s.RootB.%s.%s' % (MOD, DATA, s), 'open D4Packing.CasePairs.Ordinary.%s' % s,
           '#eval tab.fd.K', '#eval [tab.fd.nr 0 0, tab.fd.nr 0 1, tab.fd.nr 1 0, tab.fd.nr 1 1]',
           '#eval IO.println (toString tab.Q)', '#eval IO.println (toString tab.root)']
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('\n'.join(src) + '\n'); p = f.name
    out = subprocess.run(['lake', 'env', 'lean', p], capture_output=True, text=True, cwd=ROOT)
    os.unlink(p)
    if out.returncode != 0:
        sys.exit('probe %s failed:\n%s\n%s' % (s, out.stdout[-3000:], out.stderr[-3000:]))
    # each #eval prints one value; values may wrap over lines, so split on top-level values
    txt, vals, depth, cur = out.stdout, [], 0, ''
    for ch in txt:
        if ch == '\n' and depth == 0:
            if cur.strip(): vals.append(json.loads(cur))
            cur = ''; continue
        depth += (ch == '[') - (ch == ']'); cur += ch
    if cur.strip(): vals.append(json.loads(cur))
    assert len(vals) == 4, 'probe %s: %d values' % (s, len(vals))
    K, nrl, Qn, root = vals
    assert K == len(Qn), (K, len(Qn))
    nr = {(a, r): nrl[2 * a + r] for a in range(2) for r in range(2)}
    for (a, r), v in nr.items():
        assert v <= len(root[a][r]), (s, a, r, v)
    return K, nr, Qn, root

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




def gen(s):
    K, nr, Qn, root = probe(s)
    data = os.path.join(ROOT, SL, DATA, s + '.lean')
    dsha = hashlib.sha256(open(data, 'rb').read()).hexdigest()
    body, names, first = [], [], [True]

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

    for k in range(K):
        emit('Q%d' % (k + 1), Qn[k], '(tab.fd.Qfull %d).PosSemidef' % (k + 1), 'tab.qfull_psd')
    for a in range(2):
        for r in range(2):
            for k in range(nr[a, r]):
                emit('F%d_%d_%d' % (a, r, k), root[a][r][k], '(tab.fd.Fm %d %d %d).PosSemidef' % (a, r, k),
                     'tab.fm_psd (α := %d) (r := %d) (k := %d)' % (a, r, k))

    def chain(n, f):
        e = 'lt_zero_all'
        for k in range(n):
            e = 'lt_succ_all (%s) %s' % (e, f(k))
        return e

    def wrapl(t, ind):
        return '\n'.join(textwrap.wrap(t, 100 - ind, initial_indent=' ' * ind, subsequent_indent=' ' * ind,
                                       break_long_words=False, break_on_hyphens=False))

    asm = ['theorem psdQ : ∀ k < tab.fd.K, (tab.fd.Qfull (k + 1)).PosSemidef := by',
           '  rw [show tab.fd.K = %d from rfl]' % K, '  exact', wrapl(chain(K, lambda k: 'psd_Q%d' % (k + 1)), 4), '']
    for a in range(2):
        for r in range(2):
            asm += ['theorem psdF_%d_%d : ∀ k < tab.fd.nr %d %d, (tab.fd.Fm %d %d k).PosSemidef := by'
                    % (a, r, a, r, a, r),
                    '  rw [show tab.fd.nr %d %d = %d from rfl]' % (a, r, nr[a, r]), '  exact',
                    wrapl(chain(nr[a, r], lambda k: 'psd_F%d_%d_%d' % (a, r, k)), 4), '']
    asm += ['/-- **The root forms of the file are positive semidefinite.** -/',
            'theorem psdF : ∀ α r k, k < tab.fd.nr α r → (tab.fd.Fm α r k).PosSemidef := by',
            '  intro α r', '  fin_cases α <;> fin_cases r',
            '  exacts [' + ', '.join('psdF_%d_%d' % (a, r) for a in range(2) for r in range(2)) + ']', '']
    ns = 'D4Packing.CasePairs.RootB.Bind.%s.Psd' % s
    txt = """/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import %(MOD)s.PsdTab
public import %(MOD)s.RootB.%(DATA)s.%(s)s

/-!
# 28-20 file %(s)s: the base forms are positive semidefinite (generated)

Generated by `scripts/jaswal_c2820_cert/gen_psd_2820.py` (port of `scripts/jaswal_ladder/psd/gen_psd.py`) from Lean's own `#eval` of `tab.Q` and `tab.root`.
sha256 of `%(DATA)s/%(s)s.lean`: `%(dsha)s`.

Each `Q_k` and `F_{α,r,k}` of `tab` by a rounded congruence of the matrix padded by one zero row
and column (`FileTab.qfull_psd`, `FileTab.fm_psd`); `psdQ`, `psdF` give the named input `Cert.Psd` of the file.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace %(ns)s

open D4Packing.CasePairs D4Packing.MarkedBridge D4Packing.CasePairs.Ordinary.%(s)s

%(body)s
%(asm)s
end %(ns)s
""" % dict(MOD=MOD, DATA=DATA, s=s, dsha=dsha, ns=ns, body='\n'.join(body), asm='\n'.join(asm))
    out = os.path.join(ROOT, SL, 'Bind', s + 'Psd.lean')
    open(out, 'w', newline='\n').write(txt)
    print(json.dumps(dict(file=s, data_sha=dsha, mats=len(names), out=out)))


for s in args:
    gen(s)
