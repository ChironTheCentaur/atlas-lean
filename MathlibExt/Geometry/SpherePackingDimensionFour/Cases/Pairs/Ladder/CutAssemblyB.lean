/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CutAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.RootBRows
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.FExRootB

/-!
# The triple rows of `N22/m5` (forms of Lemma 4.4 (b)) from its cut cells

As `Ladder/CutAssembly.lean` for the row `rowTB`. A cell module of this file bounds `rowTB` for one
system with the file's mark bounds and class sizes; `rowTB_congr` carries the bound to every such
system, because the row depends on the system only through these.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LCut

open D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2d
open D4Packing.CasePairs.T2a D4Packing.CasePairs.RootB.FExRootB

theorem G3R_congr {ι ι' : Type} [Fintype ι] [Fintype ι'] {c : ℕ} (rb : RootBData (Fin c))
    (S : System (Fin c) ι) (S' : System (Fin c) ι') (hh : ∀ r, S.h r = S'.h r) (r s t : Fin c)
    (X Y Z b d : ℝ) : rb.G3R S r s t X Y Z b d = rb.G3R S' r s t X Y Z b d := by
  simp only [RootBData.G3R, hh]

/-- **The row `rowTB` depends on the system only through its mark bounds and class sizes.** -/
theorem rowTB_congr {ι ι' : Type} [Fintype ι] [Fintype ι'] {c : ℕ} (T : FileTab c)
    (rb : RootBData (Fin c)) (hsym : FBSym rb) (ubar : Fin c → ℚ) (S : System (Fin c) ι)
    (S' : System (Fin c) ι') (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hh' : ∀ r, S'.h r = ubar r) (hn' : ∀ r, ncl S'.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (X Y Z A B D : QE) (z : Fin 3 → ℝ) :
    rowTB S ⟨T.fd, rb⟩ T.md t (X.ev z) (Y.ev z) (Z.ev z) (A.ev z) (B.ev z) (D.ev z) =
      rowTB S' ⟨T.fd, rb⟩ T.md t (X.ev z) (Y.ev z) (Z.ev z) (A.ev z) (B.ev z) (D.ev z) := by
  have h1 := sum_pieces T ubar S z hh hn t 0 X Y Z A B D
  have h2 := sum_pieces T ubar S' z hh' hn' t 0 X Y Z A B D
  have hc := (cm_eq T S hn t).symm.trans (cm_eq T S' hn' t)
  have hG := G3R_congr rb S S' (fun r => (hh r).trans (hh' r).symm)
  rw [rowTB_eq, rowTB_eq, mainT_G3R rb hsym, mainT_G3R rb hsym, hc]
  simp only [hG]
  linarith

/-- The row `rowTB` of the system `S` is at most `L` on a cell, wherever the Gram determinant of the
cell's cosines is nonnegative. -/
def CellOKB {ι : Type} [Fintype ι] (S : System (Fin 2) ι) (T : FileTab 2) (rb : RootBData (Fin 2))
    (t : Fin 2 × Fin 2 × Fin 2) (L : ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (J : Finset (Fin 4)) (cl : Cell) : Prop :=
  ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
      rowTB S ⟨T.fd, rb⟩ T.md t ((chartXC b w J cl 0).ev z) ((chartXC b w J cl 1).ev z)
        ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ L

/-- Every cell of a table of cut charts. -/
def RowCellsB {ι : Type} [Fintype ι] (S : System (Fin 2) ι) (T : FileTab 2)
    (rb : RootBData (Fin 2)) (t : Fin 2 × Fin 2 × Fin 2) (L : ℚ) (b : Fin 3 → ℚ)
    (w : Fin 3 → Fin 3 → ℚ)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)) : Prop :=
  ∀ q ∈ tab, ∀ cl ∈ q.2.2, CellOKB S T rb t L b w q.2.1 cl

/-- One triple row with the forms (b) on its domain. -/
def RowOKB (T : FileTab 2) (rb : RootBData (Fin 2)) (ubar : Fin 2 → ℚ) (upT : List ℤ)
    (b w : Fin 2 → Fin 2 → ℚ) (t : Fin 2 × Fin 2 × Fin 2) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), LBase.Fits T ubar S →
    Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
      (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
      (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (FileTab.boundOf T.ts upT t)
      (rowTB S ⟨T.fd, rb⟩ T.md t)

theorem rowOKB_of_cells {ι' : Type} [Fintype ι'] {S' : System (Fin 2) ι'} {T : FileTab 2}
    {rb : RootBData (Fin 2)} {ubar : Fin 2 → ℚ} {upT : List ℤ} {b w : Fin 2 → Fin 2 → ℚ}
    {t : Fin 2 × Fin 2 × Fin 2} {hA : Fin 3 → ℚ}
    {tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)}
    (hsym : FBSym rb) (hS' : LBase.Fits T ubar S')
    (hA0 : hA 0 = ubar t.1) (hA1 : hA 1 = ubar t.2.1) (hA2 : hA 2 = ubar t.2.2)
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : RowCellsB S' T rb t (((T.ts.zip upT).lookup t).getD 0 : ℤ) (bT b t) (wT3 w t) tab) :
    RowOKB T rb ubar upT b w t := fun S hS => by
  have h := tripleBound_rowTB_cut T rb S t (((T.ts.zip upT).lookup t).getD 0 : ℤ) hA (bT b t)
    (wT3 w t) tab hcomp hcov hfit fun q hq cl hc z hz hg => by
      rw [rowTB_congr T rb hsym ubar S S' hS.1 hS.2 hS'.1 hS'.2]
      exact H q hq cl hc z hz hg
  rw [hA0, hA1, hA2, ← hS.1, ← hS.1, ← hS.1, Rat.cast_intCast] at h
  exact h

/-- **The named input of a cut file with forms (b)** from its four triple rows. -/
theorem triplesB_of_rows {T : FileTab 2} {rb : RootBData (Fin 2)} {ubar : Fin 2 → ℚ}
    {upT : List ℤ} {b w : Fin 2 → Fin 2 → ℚ} (hts : T.ts = tsFull)
    (h000 : RowOKB T rb ubar upT b w (0, 0, 0)) (h001 : RowOKB T rb ubar upT b w (0, 0, 1))
    (h011 : RowOKB T rb ubar upT b w (0, 1, 1)) (h111 : RowOKB T rb ubar upT b w (1, 1, 1)) :
    LRootB.TriplesB T rb ubar upT b w := fun S hS t ht => by
  have ht' : t ∈ tsFull := hts ▸ ht
  simp only [tsFull, List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  exacts [h000 S hS, h001 S hS, h011 S hS, h111 S hS]

end D4Packing.CasePairs.Ladder.LCut
