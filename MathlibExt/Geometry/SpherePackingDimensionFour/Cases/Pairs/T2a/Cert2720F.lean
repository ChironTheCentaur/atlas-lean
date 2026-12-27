/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Assembly of `Cert2720F` from the eight triple-row modules of M. Jaswal, "The sphere packing problem
in dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.Rows000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.Rows001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.Rows011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.Rows111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_ge.Rows000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_ge.Rows001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_ge.Rows011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_ge.Rows111

/-!
# Closed `Cert2720F` (Section E.3)

`triples27_20_le : Triples27_20_le` and `triples27_20_ge : Triples27_20_ge` from the triple-row
bounds `Rows<T>.row` of `pairs/27-20/s27_le_2.35.json` and `pairs/27-20/s27_ge_2.35.json` (each a
`TripleBound` on its cut box, whose sides are the file's `ū`), and `cert2720F : Cert2720F` from
`cert2720F_of`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx

/-- A `TripleBound` restated with equal arguments. -/
theorem tb_of_eq {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {h0' h1' h2' b01' b02' b12' w01' w10' w02' w20' w12' w21' L' : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : Charts.TripleBound h0' h1' h2' b01' b02' b12' w01' w10' w02' w20' w12' w21' L' R)
    (e0 : h0 = h0') (e1 : h1 = h1') (e2 : h2 = h2') (e3 : b01 = b01') (e4 : b02 = b02')
    (e5 : b12 = b12') (e6 : w01 = w01') (e7 : w10 = w10') (e8 : w02 = w02') (e9 : w20 = w20')
    (e10 : w12 = w12') (e11 : w21 = w21') (e12 : L = L') :
    Charts.TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R := by
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; exact H

/-- Triple row `000` of `F27_20_le`: the cut-box bound of `Rows000` in the form of `Triples27_20_le`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row000_le_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 0, 0))
    (H : Charts.TripleBound (T2aCut.L000.hA 0) (T2aCut.L000.hA 1) (T2aCut.L000.hA 2)
      (Triples.F27_20_le.CutTab.bq t 0) (Triples.F27_20_le.CutTab.bq t 1) (Triples.F27_20_le.CutTab.bq t 2)
      (Triples.F27_20_le.CutTab.wq t 0 0) (Triples.F27_20_le.CutTab.wq t 0 1) (Triples.F27_20_le.CutTab.wq t 1 0) (Triples.F27_20_le.CutTab.wq t 1 2) (Triples.F27_20_le.CutTab.wq t 2 1) (Triples.F27_20_le.CutTab.wq t 2 2)
      (Triples.F27_20_le.CutTab.L t) (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md t)) :
    Charts.TripleBound (sys2720_le.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_le.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_le.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_le ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_le.tab.ts F27_20_le.upT ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_le.hh_sys, F27_20_le.ubar, T2aCut.L000.hA, Triples.F27_20_le.CutTab.bq, Triples.F27_20_le.CutTab.bv, Triples.F27_20_le.CutTab.wq,
      Triples.F27_20_le.CutTab.wv, TripleEx.wrow, F27_20_le.bF, F27_20_le.wF, b27_20_le, w27_20_le, Triples.F27_20_le.CutTab.L,
      FileTab.boundOf]

/-- Triple row `001` of `F27_20_le`: the cut-box bound of `Rows001` in the form of `Triples27_20_le`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row001_le_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 0, 1))
    (H : Charts.TripleBound (T2aCut.L001.hA 0) (T2aCut.L001.hA 1) (T2aCut.L001.hA 2)
      (Triples.F27_20_le.CutTab.bq t 0) (Triples.F27_20_le.CutTab.bq t 1) (Triples.F27_20_le.CutTab.bq t 2)
      (Triples.F27_20_le.CutTab.wq t 0 0) (Triples.F27_20_le.CutTab.wq t 0 1) (Triples.F27_20_le.CutTab.wq t 1 0) (Triples.F27_20_le.CutTab.wq t 1 2) (Triples.F27_20_le.CutTab.wq t 2 1) (Triples.F27_20_le.CutTab.wq t 2 2)
      (Triples.F27_20_le.CutTab.L t) (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md t)) :
    Charts.TripleBound (sys2720_le.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_le.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_le.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_le ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_le.tab.ts F27_20_le.upT ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_le.hh_sys, F27_20_le.ubar, T2aCut.L001.hA, Triples.F27_20_le.CutTab.bq, Triples.F27_20_le.CutTab.bv, Triples.F27_20_le.CutTab.wq,
      Triples.F27_20_le.CutTab.wv, TripleEx.wrow, F27_20_le.bF, F27_20_le.wF, b27_20_le, w27_20_le, Triples.F27_20_le.CutTab.L,
      FileTab.boundOf]

/-- Triple row `011` of `F27_20_le`: the cut-box bound of `Rows011` in the form of `Triples27_20_le`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row011_le_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 1, 1))
    (H : Charts.TripleBound (T2aCut.L011.hA 0) (T2aCut.L011.hA 1) (T2aCut.L011.hA 2)
      (Triples.F27_20_le.CutTab.bq t 0) (Triples.F27_20_le.CutTab.bq t 1) (Triples.F27_20_le.CutTab.bq t 2)
      (Triples.F27_20_le.CutTab.wq t 0 0) (Triples.F27_20_le.CutTab.wq t 0 1) (Triples.F27_20_le.CutTab.wq t 1 0) (Triples.F27_20_le.CutTab.wq t 1 2) (Triples.F27_20_le.CutTab.wq t 2 1) (Triples.F27_20_le.CutTab.wq t 2 2)
      (Triples.F27_20_le.CutTab.L t) (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md t)) :
    Charts.TripleBound (sys2720_le.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_le.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_le.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_le ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_le.tab.ts F27_20_le.upT ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_le.hh_sys, F27_20_le.ubar, T2aCut.L011.hA, Triples.F27_20_le.CutTab.bq, Triples.F27_20_le.CutTab.bv, Triples.F27_20_le.CutTab.wq,
      Triples.F27_20_le.CutTab.wv, TripleEx.wrow, F27_20_le.bF, F27_20_le.wF, b27_20_le, w27_20_le, Triples.F27_20_le.CutTab.L,
      FileTab.boundOf]

/-- Triple row `111` of `F27_20_le`: the cut-box bound of `Rows111` in the form of `Triples27_20_le`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row111_le_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (1, 1, 1))
    (H : Charts.TripleBound (T2aCut.L111.hA 0) (T2aCut.L111.hA 1) (T2aCut.L111.hA 2)
      (Triples.F27_20_le.CutTab.bq t 0) (Triples.F27_20_le.CutTab.bq t 1) (Triples.F27_20_le.CutTab.bq t 2)
      (Triples.F27_20_le.CutTab.wq t 0 0) (Triples.F27_20_le.CutTab.wq t 0 1) (Triples.F27_20_le.CutTab.wq t 1 0) (Triples.F27_20_le.CutTab.wq t 1 2) (Triples.F27_20_le.CutTab.wq t 2 1) (Triples.F27_20_le.CutTab.wq t 2 2)
      (Triples.F27_20_le.CutTab.L t) (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md t)) :
    Charts.TripleBound (sys2720_le.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_le.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_le.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_le ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_le.tab.ts F27_20_le.upT ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_le.hh_sys, F27_20_le.ubar, T2aCut.L111.hA, Triples.F27_20_le.CutTab.bq, Triples.F27_20_le.CutTab.bv, Triples.F27_20_le.CutTab.wq,
      Triples.F27_20_le.CutTab.wv, TripleEx.wrow, F27_20_le.bF, F27_20_le.wF, b27_20_le, w27_20_le, Triples.F27_20_le.CutTab.L,
      FileTab.boundOf]

/-- Triple row `000` of `F27_20_ge`: the cut-box bound of `Rows000` in the form of `Triples27_20_ge`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row000_ge_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 0, 0))
    (H : Charts.TripleBound (T2aCut.Lone.hA 0) (T2aCut.Lone.hA 1) (T2aCut.Lone.hA 2)
      (Triples.F27_20_ge.CutTab.bq t 0) (Triples.F27_20_ge.CutTab.bq t 1) (Triples.F27_20_ge.CutTab.bq t 2)
      (Triples.F27_20_ge.CutTab.wq t 0 0) (Triples.F27_20_ge.CutTab.wq t 0 1) (Triples.F27_20_ge.CutTab.wq t 1 0) (Triples.F27_20_ge.CutTab.wq t 1 2) (Triples.F27_20_ge.CutTab.wq t 2 1) (Triples.F27_20_ge.CutTab.wq t 2 2)
      (Triples.F27_20_ge.CutTab.L t) (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md t)) :
    Charts.TripleBound (sys2720_ge.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_ge.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_ge.h ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_ge ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_ge.tab.ts F27_20_ge.upT ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md ((0, 0, 0) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_ge.hh_sys, F27_20_ge.ubar, T2aCut.Lone.hA, Triples.F27_20_ge.CutTab.bq, Triples.F27_20_ge.CutTab.bv, Triples.F27_20_ge.CutTab.wq,
      Triples.F27_20_ge.CutTab.wv, TripleEx.wrow, F27_20_ge.bF, F27_20_ge.wF, b27_20_ge, w27_20_ge, Triples.F27_20_ge.CutTab.L,
      FileTab.boundOf]

/-- Triple row `001` of `F27_20_ge`: the cut-box bound of `Rows001` in the form of `Triples27_20_ge`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row001_ge_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 0, 1))
    (H : Charts.TripleBound (T2aCut.Lone.hA 0) (T2aCut.Lone.hA 1) (T2aCut.Lone.hA 2)
      (Triples.F27_20_ge.CutTab.bq t 0) (Triples.F27_20_ge.CutTab.bq t 1) (Triples.F27_20_ge.CutTab.bq t 2)
      (Triples.F27_20_ge.CutTab.wq t 0 0) (Triples.F27_20_ge.CutTab.wq t 0 1) (Triples.F27_20_ge.CutTab.wq t 1 0) (Triples.F27_20_ge.CutTab.wq t 1 2) (Triples.F27_20_ge.CutTab.wq t 2 1) (Triples.F27_20_ge.CutTab.wq t 2 2)
      (Triples.F27_20_ge.CutTab.L t) (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md t)) :
    Charts.TripleBound (sys2720_ge.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_ge.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_ge.h ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_ge ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_ge.tab.ts F27_20_ge.upT ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_ge.hh_sys, F27_20_ge.ubar, T2aCut.Lone.hA, Triples.F27_20_ge.CutTab.bq, Triples.F27_20_ge.CutTab.bv, Triples.F27_20_ge.CutTab.wq,
      Triples.F27_20_ge.CutTab.wv, TripleEx.wrow, F27_20_ge.bF, F27_20_ge.wF, b27_20_ge, w27_20_ge, Triples.F27_20_ge.CutTab.L,
      FileTab.boundOf]

/-- Triple row `011` of `F27_20_ge`: the cut-box bound of `Rows011` in the form of `Triples27_20_ge`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row011_ge_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (0, 1, 1))
    (H : Charts.TripleBound (T2aCut.Lone.hA 0) (T2aCut.Lone.hA 1) (T2aCut.Lone.hA 2)
      (Triples.F27_20_ge.CutTab.bq t 0) (Triples.F27_20_ge.CutTab.bq t 1) (Triples.F27_20_ge.CutTab.bq t 2)
      (Triples.F27_20_ge.CutTab.wq t 0 0) (Triples.F27_20_ge.CutTab.wq t 0 1) (Triples.F27_20_ge.CutTab.wq t 1 0) (Triples.F27_20_ge.CutTab.wq t 1 2) (Triples.F27_20_ge.CutTab.wq t 2 1) (Triples.F27_20_ge.CutTab.wq t 2 2)
      (Triples.F27_20_ge.CutTab.L t) (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md t)) :
    Charts.TripleBound (sys2720_ge.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_ge.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_ge.h ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_ge ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_ge.tab.ts F27_20_ge.upT ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md ((0, 1, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_ge.hh_sys, F27_20_ge.ubar, T2aCut.Lone.hA, Triples.F27_20_ge.CutTab.bq, Triples.F27_20_ge.CutTab.bv, Triples.F27_20_ge.CutTab.wq,
      Triples.F27_20_ge.CutTab.wv, TripleEx.wrow, F27_20_ge.bF, F27_20_ge.wF, b27_20_ge, w27_20_ge, Triples.F27_20_ge.CutTab.L,
      FileTab.boundOf]

/-- Triple row `111` of `F27_20_ge`: the cut-box bound of `Rows111` in the form of `Triples27_20_ge`
(the cut box's sides are the file's `ū`; `b`, `w`, `L` as in `Side`). -/
theorem row111_ge_of (t : Fin 2 × Fin 2 × Fin 2) (ht : t = (1, 1, 1))
    (H : Charts.TripleBound (T2aCut.Lone.hA 0) (T2aCut.Lone.hA 1) (T2aCut.Lone.hA 2)
      (Triples.F27_20_ge.CutTab.bq t 0) (Triples.F27_20_ge.CutTab.bq t 1) (Triples.F27_20_ge.CutTab.bq t 2)
      (Triples.F27_20_ge.CutTab.wq t 0 0) (Triples.F27_20_ge.CutTab.wq t 0 1) (Triples.F27_20_ge.CutTab.wq t 1 0) (Triples.F27_20_ge.CutTab.wq t 1 2) (Triples.F27_20_ge.CutTab.wq t 2 1) (Triples.F27_20_ge.CutTab.wq t 2 2)
      (Triples.F27_20_ge.CutTab.L t) (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md t)) :
    Charts.TripleBound (sys2720_ge.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (sys2720_ge.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (sys2720_ge.h ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (b27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (b27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (b27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1) (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2)
      (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).1) (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2) (w27_20_ge ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.2 ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2).2.1)
      (FileTab.boundOf F27_20_ge.tab.ts F27_20_ge.upT ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2))
      (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md ((1, 1, 1) : Fin 2 × Fin 2 × Fin 2)) := by
  subst ht
  refine tb_of_eq H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Triples.F27_20_ge.hh_sys, F27_20_ge.ubar, T2aCut.Lone.hA, Triples.F27_20_ge.CutTab.bq, Triples.F27_20_ge.CutTab.bv, Triples.F27_20_ge.CutTab.wq,
      Triples.F27_20_ge.CutTab.wv, TripleEx.wrow, F27_20_ge.bF, F27_20_ge.wF, b27_20_ge, w27_20_ge, Triples.F27_20_ge.CutTab.L,
      FileTab.boundOf]

/-- All four triple-row bounds of `pairs/27-20/s27_le_2.35.json`. -/
theorem triples27_20_le : Triples27_20_le := by
  intro t ht
  have hts : F27_20_le.tab.md.ts = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)] := by decide
  rw [hts] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact row000_le_of _ (by decide)
      (Triples.F27_20_le.Rows000.row sys2720_le Triples.F27_20_le.hh_sys Triples.F27_20_le.hn_sys)
  · exact row001_le_of _ (by decide)
      (Triples.F27_20_le.Rows001.row sys2720_le Triples.F27_20_le.hh_sys Triples.F27_20_le.hn_sys)
  · exact row011_le_of _ (by decide)
      (Triples.F27_20_le.Rows011.row sys2720_le Triples.F27_20_le.hh_sys Triples.F27_20_le.hn_sys)
  · exact row111_le_of _ (by decide)
      (Triples.F27_20_le.Rows111.row sys2720_le Triples.F27_20_le.hh_sys Triples.F27_20_le.hn_sys)

/-- All four triple-row bounds of `pairs/27-20/s27_ge_2.35.json`. -/
theorem triples27_20_ge : Triples27_20_ge := by
  intro t ht
  have hts : F27_20_ge.tab.md.ts = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)] := by decide
  rw [hts] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact row000_ge_of _ (by decide)
      (Triples.F27_20_ge.Rows000.row sys2720_ge Triples.F27_20_ge.hh_sys Triples.F27_20_ge.hn_sys)
  · exact row001_ge_of _ (by decide)
      (Triples.F27_20_ge.Rows001.row sys2720_ge Triples.F27_20_ge.hh_sys Triples.F27_20_ge.hn_sys)
  · exact row011_ge_of _ (by decide)
      (Triples.F27_20_ge.Rows011.row sys2720_ge Triples.F27_20_ge.hh_sys Triples.F27_20_ge.hn_sys)
  · exact row111_ge_of _ (by decide)
      (Triples.F27_20_ge.Rows111.row sys2720_ge Triples.F27_20_ge.hh_sys Triples.F27_20_ge.hn_sys)

/-- **Section E.3 (`Cert2720F`)** closed with no hypotheses. -/
theorem cert2720F : Cert2720F := cert2720F_of triples27_20_le triples27_20_ge

end D4Packing.CasePairs.T2a
