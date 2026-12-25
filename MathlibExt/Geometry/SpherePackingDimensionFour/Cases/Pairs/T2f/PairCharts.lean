/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentPieces
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.KappaCharts

/-!
# c2624 slices: pair pieces from the `u v` pair charts (BB7-T2f G4c)

The pair rows of a c2624 slice are bilinear in the marks (mean mode, mark moments, product
transfers `κ u v`), so G3a's `PairPiece` of a pair piece is closed by the corner and cap-face
charts `PairChartsUV` of `MarkedBound/Bridge/ChartsUV.lean`, once the piece's marks lie in a box
`[lo₁, h₁] × [lo₂, h₂]` (`pairPiece_of_chartsUV`). The box may start above `0`: the floors
`ℓ ≤ u` of a branch of `markBranches` are box faces, and the charts are those of the row
shifted to the box's corner (`shiftP`), which is again bilinear.

The piece's other rows (the mark sum, the bend rows of `capParts`) are only used to make the
piece smaller, so a bound on the whole box bounds the piece.

`movP_mdK`, `pairRow_bilP`: a slice pair row (`G2M` of a `FormDataM` plus the moved terms of
`mdK`, whose flows carry `κ a b`) is bilinear in the marks, which is what `pairPiece_of_chartsUV`
asks of it.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.PairCh

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.Marked
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2f.Kappa

variable {c : ℕ}

/-- The flows of a `FileTab` are affine in the marks. -/
theorem md_flow_affP (T : FileTab c) (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) :
    AffP (T.md.flow t p) :=
  ⟨fun y => QPoly.ev (T.flowOf t p).1 y, fun y => QPoly.ev (T.flowOf t p).2.1 y,
    fun y => QPoly.ev (T.flowOf t p).2.2 y, fun y a b => by simp only [FileTab.md]; ring⟩

/-- The moved terms with the product transfers: those of the file plus `(Σ_t κ_{t,p}) a b`. -/
theorem movP_mdK (T : FileTab c) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (p : Fin c × Fin c) (y a b : ℝ) :
    (mdK T κ).movP p y a b = T.md.movP p y a b
      + (T.ts.map fun t => ind (cntS t p ≠ 0) * (κ t p : ℝ)).sum * a * b := by
  have e : ∀ L : List (Fin c × Fin c × Fin c),
      (L.map fun t => ind (cntS t p ≠ 0) * (T.md.flow t p y a b + (κ t p : ℝ) * a * b)).sum =
        (L.map fun t => ind (cntS t p ≠ 0) * T.md.flow t p y a b).sum
          + (L.map fun t => ind (cntS t p ≠ 0) * (κ t p : ℝ)).sum * a * b := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp only [MoveData.movP, mdK]
  rw [e]
  simp only [FileTab.md]
  ring

theorem movP_mdK_bilP (T : FileTab c) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (p : Fin c × Fin c) : BilP ((mdK T κ).movP p) := by
  obtain ⟨A, B1, B2, h⟩ := movP_affP T.md (md_flow_affP T) p
  exact ⟨A, B1, B2, fun _ => (T.ts.map fun t => ind (cntS t p ≠ 0) * (κ t p : ℝ)).sum,
    fun y a b => by rw [movP_mdK, h]⟩

/-- **A slice pair row is bilinear in the marks.** -/
theorem pairRow_bilP {ι : Type} [Fintype ι] (S : System (Fin c) ι) (D : FormDataM (Fin c))
    (T : FileTab c) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (p : Fin c × Fin c) :
    BilP (fun y a b => mainP S (D.G2M S) p.1 p.2 y a b + (mdK T κ).movP p y a b) :=
  BilP.add (mainP_bilP S _ (D.G2M_bilP S) p.1 p.2) (movP_mdK_bilP T κ p)

/-- The row `R` read from the corner `(lo₁, lo₂)` of a box. -/
def shiftP (lo1 lo2 : ℝ) (R : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun y a b =>
  R y (lo1 + a) (lo2 + b)

/-- A shifted bilinear row is bilinear. -/
theorem shiftP_eq (lo1 lo2 : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (A B1 B2 W : ℝ → ℝ)
    (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b + W y * a * b) (y a b : ℝ) :
    shiftP lo1 lo2 R y a b = (A y + B1 y * lo1 + B2 y * lo2 + W y * lo1 * lo2)
      + (B1 y + W y * lo2) * a + (B2 y + W y * lo1) * b + W y * a * b := by
  unfold shiftP; rw [hR]; ring

theorem bilP_shiftP (lo1 lo2 : ℝ) {R : ℝ → ℝ → ℝ → ℝ} (hR : BilP R) : BilP (shiftP lo1 lo2 R) := by
  obtain ⟨A, B1, B2, W, h⟩ := hR
  exact ⟨_, _, _, W, shiftP_eq lo1 lo2 R A B1 B2 W h⟩

/-- The value of an affine cap on two marks. -/
theorem cap_val2 (cap : Cap 2) (u : Fin 2 → ℝ) :
    cap.val u = cap.1 + cap.2 0 * u 0 + cap.2 1 * u 1 := by
  simp only [Cap.val, Fin.sum_univ_two]; ring

/-- **A pair piece from the `u v` charts of the row shifted to the piece's box.** If every mark
pair meeting the piece's rows lies in `[lo₁, h₁] × [lo₂, h₂]`, the row is bilinear, and the shifted
row meets `PairChartsUV` on `[0, h₁ − lo₁] × [0, h₂ − lo₂]` with the shifted cap, the row is at most
`L` on the piece. -/
theorem pairPiece_of_chartsUV (rows : List (Row 2)) (cap : Cap 2) (L : ℝ) (R : ℝ → ℝ → ℝ → ℝ)
    (lo1 h1 lo2 h2 : ℝ)
    (hbox : ∀ u : Fin 2 → ℝ, (∀ ρ ∈ rows, ρ.ok u) →
      lo1 ≤ u 0 ∧ u 0 ≤ h1 ∧ lo2 ≤ u 1 ∧ u 1 ≤ h2)
    (hR : BilP R)
    (hC : PairChartsUV (h1 - lo1) (h2 - lo2) (cap.1 + cap.2 0 * lo1 + cap.2 1 * lo2) (cap.2 0)
      (cap.2 1) L (shiftP lo1 lo2 R)) :
    PairPiece rows cap L R := by
  intro y u hu hy0 hy1
  obtain ⟨h0a, h1a, h0b, h1b⟩ := hbox u hu
  obtain ⟨A, B1, B2, W, hS⟩ := bilP_shiftP lo1 lo2 hR
  have key := pair_le_uv (h1 - lo1) (h2 - lo2) _ (cap.2 0) (cap.2 1) L (shiftP lo1 lo2 R) A B1 B2 W
    hS hC y (u 0 - lo1) (u 1 - lo2) (by linarith) (by linarith) (by linarith) (by linarith) hy0
    (by rw [cap_val2] at hy1; linarith)
  simpa [shiftP] using key

/-- The box case (`lo₁ = lo₂ = 0`): the charts of the row itself. -/
theorem pairPiece_of_chartsUV_box (rows : List (Row 2)) (cap : Cap 2) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ) (h1 h2 : ℝ)
    (hbox : ∀ u : Fin 2 → ℝ, (∀ ρ ∈ rows, ρ.ok u) → 0 ≤ u 0 ∧ u 0 ≤ h1 ∧ 0 ≤ u 1 ∧ u 1 ≤ h2)
    (hR : BilP R) (hC : PairChartsUV h1 h2 cap.1 (cap.2 0) (cap.2 1) L R) :
    PairPiece rows cap L R := by
  refine pairPiece_of_chartsUV rows cap L R 0 h1 0 h2 hbox hR ?_
  have e : shiftP 0 0 R = R := by funext y a b; simp [shiftP]
  simpa [e] using hC

end D4Packing.CasePairs.T2f.PairCh
