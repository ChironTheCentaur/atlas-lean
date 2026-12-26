/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.BaseAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleCut

/-!
# The triple rows of a base-form ladder file from its cut cells

The cut files `N21/m5..m7` and `N22/m3, m4` have mark bounds with `ū_a + ū_b + ū_d > 1`, so their
triple rows are proved cell by cell on the marks cut by `a + b + d ≤ 1`.

* `CellOK`: what one cell module proves (`cell`), for a triple `t`, a set `J` of tight sides and a
  cell of the mark domain;
* `RowCells`: `CellOK` for every cell of the table of a triple type;
* `triples_of_rowCells`: the four rows of cells give the file's named input `LBase.Triples`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LCut

open D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2d
open D4Packing.CasePairs.T2a

/-- The pieces of a cell sum to a nonnegative number at every point of the unit cube at which the
Gram determinant of the cell's cosines is nonnegative. -/
def CellOK (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (pieces : Finset (Fin 4) → Cell → List QE)
    (J : Finset (Fin 4)) (cl : Cell) : Prop :=
  ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) → 0 ≤ ((pieces J cl).map (QE.ev z)).sum

/-- Every cell of a table of cut charts. -/
def RowCells (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (pieces : Finset (Fin 4) → Cell → List QE)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)) : Prop :=
  ∀ q ∈ tab, ∀ cl ∈ q.2.2, CellOK b w pieces q.2.1 cl

/-- The sides' constants of the triple `t`. -/
def bT (b : Fin 2 → Fin 2 → ℚ) (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → ℚ :=
  ![b t.1 t.2.1, b t.1 t.2.2, b t.2.1 t.2.2]

/-- The sides' slopes of the triple `t`. -/
def wT3 (w : Fin 2 → Fin 2 → ℚ) (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 → Fin 3 → ℚ :=
  wrow (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2) (w t.2.2 t.2.1)

/-- One triple row on its domain, from a complete table of cells that cover their charts. -/
def RowOK (T : FileTab 2) (ubar : Fin 2 → ℚ) (upT : List ℤ) (b w : Fin 2 → Fin 2 → ℚ)
    (t : Fin 2 × Fin 2 × Fin 2) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), LBase.Fits T ubar S →
    Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
      (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
      (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (FileTab.boundOf T.ts upT t) (rowT S T.fd T.md t)

theorem rowOK_of_cells {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w : Fin 2 → Fin 2 → ℚ} {t : Fin 2 × Fin 2 × Fin 2} {hA : Fin 3 → ℚ}
    {tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)}
    (hA0 : hA 0 = ubar t.1) (hA1 : hA 1 = ubar t.2.1) (hA2 : hA 2 = ubar t.2.2)
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : RowCells (bT b t) (wT3 w t)
      (rowPiecesC T ubar t (((T.ts.zip upT).lookup t).getD 0 : ℤ) (bT b t) (wT3 w t)) tab) :
    RowOK T ubar upT b w t := fun S hS => by
  have h := tripleBound_rowT_cut T ubar S hS.1 hS.2 t (((T.ts.zip upT).lookup t).getD 0 : ℤ) hA
    (bT b t) (wT3 w t) tab hcomp hcov hfit H
  rw [hA0, hA1, hA2, ← hS.1, ← hS.1, ← hS.1, Rat.cast_intCast] at h
  exact h

/-- **The named input of a base-form cut file** from its four triple rows. -/
theorem triples_of_rows {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w : Fin 2 → Fin 2 → ℚ} (hts : T.ts = tsFull) (h000 : RowOK T ubar upT b w (0, 0, 0))
    (h001 : RowOK T ubar upT b w (0, 0, 1)) (h011 : RowOK T ubar upT b w (0, 1, 1))
    (h111 : RowOK T ubar upT b w (1, 1, 1)) : LBase.Triples T ubar upT b w := fun S hS t ht => by
  have ht' : t ∈ tsFull := hts ▸ ht
  simp only [tsFull, List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  exacts [h000 S hS, h001 S hS, h011 S hS, h111 S hS]

end D4Packing.CasePairs.Ladder.LCut
