#!/usr/bin/env python3
"""Generate StubMixed.lean: the mixedA/mixedB assemblies with every row's kernel-checked `tests` theorem
taken as a HYPOTHESIS (no sorry, no axiom). Each row's `tests` type is cut verbatim from its Row.lean;
`c_bound` and `beta_le` are copied with their (cheap, norm_num) proofs. Imports only the 8 Data modules and
the generic MixedRow/MixedRowB, so it compiles in seconds with no row chart built.
Usage: gen_stub.py REPO_ROOT > StubMixed.lean"""
import sys, re, os
root = sys.argv[1]
R = os.path.join(root, 'MathlibExt/Geometry/SpherePackingDimensionFour/Reduction')
A = ['MixedA25', 'MixedA26', 'MixedA27']; B = ['MixedB28', 'MixedB29', 'MixedB30', 'MixedB31', 'MixedB32']
def block(src, name):
    m = re.search(r'^theorem ' + name + r' :(.*?)(?=^theorem |^/--|^end )', src, re.S | re.M)
    assert m, name; return 'theorem ' + name + ' :' + m.group(1).rstrip() + '\n'
def ttype(src):
    m = re.search(r'^theorem tests :\n(.*?) :=\n', src, re.S | re.M); assert m; return m.group(1)
out = ['module', '', 'public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRow',
       'public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedRowB']
out += [f'public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.{r}.Data' for r in A + B]
out += ['', '@[expose] public section', '', 'set_option autoImplicit false', '']
for r in A + B:
    src = open(os.path.join(R, r, 'Row.lean'), encoding='utf-8').read()
    out += [f'namespace D4Packing.Reduction.{r}', '',
            'open PackedBernstein D4Packing.Reduction D4Packing.PackingBounds', '',
            '/-- The type of this row\'s kernel-checked `tests` theorem, cut verbatim from its Row.lean. -/',
            'def TestsP : Prop :=', ttype(src).rstrip(), '', block(src, 'c_bound')]
    if r in B: out += [block(src, 'beta_le')]
    out += [f'end D4Packing.Reduction.{r}', '']
asm = {}
for X, rows in (('A', A), ('B', B)):
    src = open(os.path.join(R, f'Mixed{X}.lean'), encoding='utf-8').read()
    body = src[src.index('namespace D4Packing.Reduction.Mixed'):]
    hyps = ' '.join(f'(h{r[-2:]} : {r}.TestsP)' for r in rows)
    old = f'theorem mixed{X}Check : Mixed{X}Check := by'
    assert body.count(old) == 1
    body = body.replace(old, f'theorem mixed{X}Check_of_rows {hyps} :\n    Mixed{X}Check := by')
    for r in rows:
        assert body.count(f'{r}.tests') == 1; body = body.replace(f'{r}.tests', f'h{r[-2:]}')
    body = body.replace('namespace D4Packing.Reduction.Mixed', f'namespace D4Packing.Reduction.Stub{X}')
    body = body.replace('end D4Packing.Reduction.Mixed', f'end D4Packing.Reduction.Stub{X}')
    out += [body]
print('\n'.join(out))
