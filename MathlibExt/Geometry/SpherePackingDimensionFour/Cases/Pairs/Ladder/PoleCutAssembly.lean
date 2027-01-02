/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CutAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PoleCut

/-!
# A triple row with a pole vertex from its cut cells (c241 pole slices)

`LCut.rowOK_of_cells` with the table asked to list only the charts that fix the mark of vertex `a`
at `0`, where the triple's mark bound is `0` (`T2d/PoleCut.lean`, `tripleBound_rowT_cutP`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LCut

open D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2d
open D4Packing.CasePairs.T2a

theorem rowOKP_of_cells {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w : Fin 2 → Fin 2 → ℚ} {t : Fin 2 × Fin 2 × Fin 2} {hA : Fin 3 → ℚ}
    {tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)} (a : Fin 3)
    (ha : hA a = 0)
    (hA0 : hA 0 = ubar t.1) (hA1 : hA 1 = ubar t.2.1) (hA2 : hA 2 = ubar t.2.2)
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), F a = some false →
      J.card = Charts.nfree F → ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : RowCells (bT b t) (wT3 w t)
      (rowPiecesC T ubar t (((T.ts.zip upT).lookup t).getD 0 : ℤ) (bT b t) (wT3 w t)) tab) :
    RowOK T ubar upT b w t := fun S hS => by
  have h := tripleBound_rowT_cutP T ubar S hS.1 hS.2 t (((T.ts.zip upT).lookup t).getD 0 : ℤ) hA
    (bT b t) (wT3 w t) a (by rw [ha]; simp) tab hcomp hcov hfit H
  rw [hA0, hA1, hA2, ← hS.1, ← hS.1, ← hS.1, Rat.cast_intCast] at h
  exact h

end D4Packing.CasePairs.Ladder.LCut
