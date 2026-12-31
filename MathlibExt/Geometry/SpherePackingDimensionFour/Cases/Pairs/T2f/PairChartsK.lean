/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.PairCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV2Cap

/-!
# Pair pieces from the `u v` charts with a ceiling (BB7-T2f G4c)

The kernel's charts (`UVK.UVRow.pairChartsUVK_of`, `…_of_round`) give `PairChartsUVK`: the cosine
also at most a ceiling `κ`. When `κ` is above the cap at the four corners of the box (as the
generator sets it for a row without a ceiling), the ceiling never binds and the charts are
`PairChartsUV`, so `pairPiece_of_chartsUV` applies.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.PairCh

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.Marked

/-- **A ceiling above the cap at the corners does not bind.** -/
theorem pairChartsUV_of_K {h1 h2 c0 w1 w2 κ L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (hC : PairChartsUVK h1 h2 c0 w1 w2 κ L R) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (h00 : c0 ≤ κ)
    (h10 : c0 + w1 * h1 ≤ κ) (h01 : c0 + w2 * h2 ≤ κ) (h11 : c0 + w1 * h1 + w2 * h2 ≤ κ) :
    PairChartsUV h1 h2 c0 w1 w2 L R := by
  have cap : ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → c0 + w1 * a + w2 * b ≤ κ := by
    intro a b ha0 ha1 hb0 hb1
    have := cap_le_of_corners h1 h2 c0 w1 w2 κ 0 0 h00 (by linarith) (by linarith)
      (by linarith) a b ha0 ha1 hb0 hb1
    linarith
  obtain ⟨hV, hF⟩ := hC
  refine ⟨fun a b ha hb y hy0 hy1 => hV a b ha hb y hy0 hy1 ?_,
    fun a b ha0 ha1 hb0 hb1 hy => hF a b ha0 ha1 hb0 hb1 hy (cap a b ha0 ha1 hb0 hb1)⟩
  have ha' : 0 ≤ a ∧ a ≤ h1 := by rcases ha with rfl | rfl <;> constructor <;> linarith
  have hb' : 0 ≤ b ∧ b ≤ h2 := by rcases hb with rfl | rfl <;> constructor <;> linarith
  exact hy1.trans (cap a b ha'.1 ha'.2 hb'.1 hb'.2)

/-- **A pair piece from the charts with a ceiling**, on a box (the box case of
`pairPiece_of_chartsUV`). -/
theorem pairPiece_of_chartsUVK_box (rows : List (Row 2)) (cap : Cap 2) (L κ : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ) (h1 h2 : ℝ)
    (hbox : ∀ u : Fin 2 → ℝ, (∀ ρ ∈ rows, ρ.ok u) → 0 ≤ u 0 ∧ u 0 ≤ h1 ∧ 0 ≤ u 1 ∧ u 1 ≤ h2)
    (hR : BilP R) (hC : PairChartsUVK h1 h2 cap.1 (cap.2 0) (cap.2 1) κ L R) (hh1 : 0 ≤ h1)
    (hh2 : 0 ≤ h2) (h00 : cap.1 ≤ κ) (h10 : cap.1 + cap.2 0 * h1 ≤ κ)
    (h01 : cap.1 + cap.2 1 * h2 ≤ κ) (h11 : cap.1 + cap.2 0 * h1 + cap.2 1 * h2 ≤ κ) :
    PairPiece rows cap L R :=
  pairPiece_of_chartsUV_box rows cap L R h1 h2 hbox hR
    (pairChartsUV_of_K hC hh1 hh2 h00 h10 h01 h11)

end D4Packing.CasePairs.T2f.PairCh
