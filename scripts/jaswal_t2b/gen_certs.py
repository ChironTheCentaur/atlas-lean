#!/usr/bin/env python3
"""Emit T2b/Certs/<MOD>.lean (MarkedCertF from triple rows) and T2b/Closed/<MOD>.lean (ChordCertF).

usage: gen_certs.py <atlas-root> <MOD> [certs|closed|both]
The ChordSide arguments (class map, lo, hi, 0, hbar) are cut from Side2824.lean, never retyped.
The triple types come from the Data module's `ts := [` list (like driver.py)."""
import re, sys, os, hashlib
root, M = sys.argv[1], sys.argv[2]
what = sys.argv[3] if len(sys.argv) > 3 else 'both'
here = os.path.dirname(os.path.abspath(__file__))
rows = [l.split('\t') for l in open(os.path.join(here, 'chord_files.tsv')).read().split('\n') if l.strip()]
row = {r[0]: r for r in rows}[M]
rel, cname = row[1], row[2].strip()
P = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs'
side = open(os.path.join(root, P, 'Side2824.lean')).read()
m = re.search(r'theorem %s :\s*\n\s*ChordSide ' % re.escape(cname), side)
assert m, cname
s = side[m.end():]
def groups(s, k):
    out, i = [], 0
    while len(out) < k:
        while s[i].isspace(): i += 1
        if s[i] == '(':
            d, j = 0, i
            while True:
                d += {'(': 1, ')': -1}.get(s[j], 0); j += 1
                if d == 0: break
            out.append(re.sub(r'\s+', ' ', s[i:j]).replace('( ', '(').replace(' )', ')')); i = j
        else:
            j = i
            while not s[j].isspace(): j += 1
            out.append(s[i:j]); i = j
    return out
cls, lo, hi, z, hbar = groups(s, 5)
assert z == '0', z
cls_bare = cls[1:-1] if cls == '(cls3)' else cls
# sha from the docstring above the theorem
doc = side[:m.start()].rsplit('/--', 1)[1]
sha = re.search(r'sha256 `([0-9a-f]{64})`', doc).group(1)
assert rel in doc, (rel, doc)
if cls_bare == 'cls3':
    k, sysmod, layout, ps = 3, 'Systems3', 'layout_cls3 sys_%s rfl' % M, [(0,0),(0,1),(0,2),(1,2),(2,2)]
else:
    mm = re.fullmatch(r'\(cls2 \(n := (\d+)\) (\d+)\)', cls); assert mm, cls
    n, N = int(mm.group(1)), int(mm.group(2)); mN = n - N
    k, sysmod, ps = 2, 'Systems', [(0,0),(0,1),(1,1)]
    layout = ('layout_cls2_m2 (N := %d) (by omega) sys_%s rfl' % (N, M) if mN == 2 else
              'layout_cls2_full (N := %d) (m := %d) (by omega) (by omega) sys_%s rfl' % (N, mN, M))
fsym = 'f3' if k == 3 else 'f2'
data = open(os.path.join(root, P, 'T2b/Data/%s.lean' % M)).read()
blk = data[data.index('  ts := ['):]; blk = blk[:blk.index(']')]
ts = re.findall(r'\(\((\d) : Fin \d\), \((\d) : Fin \d\), \((\d) : Fin \d\)\)', blk)
assert ts
ts = ['t' + ''.join(t) for t in ts]
mods = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs'
hdr = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

'''
stmt = '''MarkedCertF %s %s
      (chordCap %s %s %s 0)''' % (cls, hbar, cls, lo, hi)
pcases = ' | '.join(['rfl'] * len(ps))
pl = ', '.join('(%d, %d)' % p for p in ps)
pf = '\n'.join('''  · convert P{M}.bound_{a}_{b} sys_{M} hh_{M} hn_{M} using 1 <;>
      norm_num [b_{M}, w_{M}]'''.format(M=M, a=a, b=b) for a, b in ps)
certs = hdr + '''public import {m}.T2d.Assembly
public import {m}.T2b.{sysmod}
public import {m}.T2b.Scalars
public import {m}.T2b.Psd.{M}
public import {m}.T2b.Pairs.P{M}

/-!
# `MarkedCertF` of `{rel}` from its triple-row bounds

`marked_{M}_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.{cname}`, given the triple-row obligation `Triples_{M}`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `{sha}`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `{rel}`. -/
def Triples_{M} : Prop :=
  ∀ t ∈ {M}.tab.md.ts,
    Charts.TripleBound (sys_{M}.h t.1) (sys_{M}.h t.2.1) (sys_{M}.h t.2.2)
      (b_{M} t.1 t.2.1) (b_{M} t.1 t.2.2) (b_{M} t.2.1 t.2.2)
      (w_{M} t.1 t.2.1) (w_{M} t.2.1 t.1) (w_{M} t.1 t.2.2)
      (w_{M} t.2.2 t.1) (w_{M} t.2.1 t.2.2) (w_{M} t.2.2 t.2.1)
      (FileTab.boundOf {M}.tab.ts {M}.upT t)
      (rowT sys_{M} {M}.tab.fd {M}.tab.md t)

private theorem h_pos_{M} (r : Fin {k}) : 0 < sys_{M}.h r := by
  fin_cases r <;> norm_num [sys_{M}, sysOf, {fsym}]

/-- The file's `MarkedCertF` for the system of `Side2824.{cname}`, from its triple rows. -/
theorem marked_{M}_of (hT : Triples_{M}) :
    {stmt} := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    {layout}
  refine ⟨_, _, _, _, {M}.tab.markedData_tab sys_{M} {M}.ubar {M}.cC
    {M}.upP {M}.upT b_{M} w_{M} (fun _ hu => hu) hh_{M}
    hn_{M} (fun r => (h_pos_{M} r).le) (fun r hr => absurd (h_pos_{M} r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.{cname}.cap_le r s ha hb)
    {M}.tab_Q_psd {M}.tab_F_psd hP hTr hWP hWT hside hW scalars_{M} ?_ hT⟩
  intro p hp
  change p ∈ [{pl}] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {pcases}
{pf}

end D4Packing.CasePairs.T2b
'''.format(m=mods, sysmod=sysmod, M=M, rel=rel, cname=cname, sha=sha, k=k, fsym=fsym,
           stmt=stmt, layout=layout, pl=pl, pcases=pcases, pf=pf)
T = [t.upper() for t in ts]
tc = ' | '.join(['rfl'] * len(ts))
closed = hdr + '''public import {m}.T2b.Certs.{M}
{imps}

/-!
# Closed chart of `{rel}`

The {nt} triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.{cname}`.

sha256: `{sha}`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.{M}

/-- All triple-row bounds of `{rel}`. -/
theorem triples_{M} : Triples_{M} := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with {tc}
{tb}

/-- The `MarkedCertF` of `{rel}`, with no hypotheses. -/
theorem marked_{M} :
    {stmt} :=
  marked_{M}_of triples_{M}

/-- The chord certificate of `Side2824.{cname}`. -/
theorem chordCert_{M} :
    ChordCertF {cls} {lo} {hi} 0 :=
  Side2824.{cname}.certF' marked_{M}

end D4Packing.CasePairs.T2b
'''.format(m=mods, M=M, rel=rel, cname=cname, sha=sha, nt=len(ts), stmt=stmt, tc=tc, cls=cls, lo=lo, hi=hi,
           imps='\n'.join('public import %s.T2b.Triples.%s.%s' % (mods, M, t) for t in T),
           tb='\n'.join('  · exact %s.bound' % t for t in T))
for name, txt in (('Certs', certs), ('Closed', closed)):
    if what in (name.lower(), 'both'):
        d = os.path.join(root, P, 'T2b', name); os.makedirs(d, exist_ok=True)
        open(os.path.join(d, M + '.lean'), 'w').write(txt)
        print(name, M, hashlib.sha256(txt.encode()).hexdigest()[:12])
