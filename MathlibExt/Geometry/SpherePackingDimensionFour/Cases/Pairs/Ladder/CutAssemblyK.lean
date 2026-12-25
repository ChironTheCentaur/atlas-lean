/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CutAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.TripleK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilCut

/-!
# The triple rows of a ladder file with cosine ceilings from its cut cells

As `Ladder/CutAssembly.lean` for `N23/m3` and `N23/m4`, whose rows hold only where every cosine is at
most its ceiling. A cell may use the ceilings (`CellOKK`); a cell proved without them fits by
`CellOK.toK`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LCut

open D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2d
open D4Packing.CasePairs.T2a

/-- As `CellOK`, at the points where every cosine is at most its ceiling `κ`. -/
def CellOKK (κ : Fin 3 → ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (pieces : Finset (Fin 4) → Cell → List QE) (J : Finset (Fin 4)) (cl : Cell) : Prop :=
  ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
    0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
      (∀ e, (chartXC b w J cl e).ev z ≤ (κ e : ℝ)) → 0 ≤ ((pieces J cl).map (QE.ev z)).sum

/-- A cell proved without the ceilings. -/
theorem CellOK.toK {κ b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ}
    {pieces : Finset (Fin 4) → Cell → List QE} {J : Finset (Fin 4)} {cl : Cell}
    (h : CellOK b w pieces J cl) : CellOKK κ b w pieces J cl := fun z hz hg _ => h z hz hg

/-- Every cell of a table of cut charts. -/
def RowCellsK (κ : Fin 3 → ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (pieces : Finset (Fin 4) → Cell → List QE)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)) : Prop :=
  ∀ q ∈ tab, ∀ cl ∈ q.2.2, CellOKK κ b w pieces q.2.1 cl

/-- One triple row on its domain under the ceilings. -/
def RowOKK (T : FileTab 2) (ubar : Fin 2 → ℚ) (upT : List ℤ) (b w κ : Fin 2 → Fin 2 → ℚ)
    (t : Fin 2 × Fin 2 × Fin 2) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), LBase.Fits T ubar S →
    TripleK.TripleBoundK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
      (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
      (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (κ t.1 t.2.1 : ℝ) (κ t.1 t.2.2 : ℝ)
      (κ t.2.1 t.2.2 : ℝ) (FileTab.boundOf T.ts upT t) (rowT S T.fd T.md t)

theorem rowOKK_of_cells {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w κ : Fin 2 → Fin 2 → ℚ} {t : Fin 2 × Fin 2 × Fin 2} {hA : Fin 3 → ℚ}
    {tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell)}
    (hA0 : hA 0 = ubar t.1) (hA1 : hA 1 = ubar t.2.1) (hA2 : hA 2 = ubar t.2.2)
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : RowCellsK (bT κ t) (bT b t) (wT3 w t)
      (rowPiecesC T ubar t (((T.ts.zip upT).lookup t).getD 0 : ℤ) (bT b t) (wT3 w t)) tab) :
    RowOKK T ubar upT b w κ t := fun S hS => by
  have h := CeilCut.tripleBoundK_rowT_cut T ubar S hS.1 hS.2 t
    (((T.ts.zip upT).lookup t).getD 0 : ℤ) hA (bT b t) (wT3 w t) (bT κ t) tab hcomp hcov hfit H
  rw [hA0, hA1, hA2, ← hS.1, ← hS.1, ← hS.1, Rat.cast_intCast] at h
  exact h

/-- **The named input of a cut file with ceilings** from its four triple rows. -/
theorem triplesK_of_rows {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w κ : Fin 2 → Fin 2 → ℚ} (hts : T.ts = tsFull)
    (h000 : RowOKK T ubar upT b w κ (0, 0, 0)) (h001 : RowOKK T ubar upT b w κ (0, 0, 1))
    (h011 : RowOKK T ubar upT b w κ (0, 1, 1)) (h111 : RowOKK T ubar upT b w κ (1, 1, 1)) :
    TripleK.TriplesK T ubar upT b w κ := fun S hh hn t ht => by
  have ht' : t ∈ tsFull := hts ▸ ht
  simp only [tsFull, List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  exacts [h000 S ⟨hh, hn⟩, h001 S ⟨hh, hn⟩, h011 S ⟨hh, hn⟩, h111 S ⟨hh, hn⟩]

end D4Packing.CasePairs.Ladder.LCut
