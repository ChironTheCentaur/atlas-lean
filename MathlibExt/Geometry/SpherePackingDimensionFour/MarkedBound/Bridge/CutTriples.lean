/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CutCharts

@[expose] public section

set_option autoImplicit false

/-!
# The marked-certificate bridge: triple charts on the cut box

The marks of three distinct points satisfy `a + b + d ≤ 1`, and `TripleBound` keeps that
condition. When `h₀ + h₁ + h₂ > 1` part of the mark box is outside the domain, and a row may exceed
its bound there. As `pair_le_cut` does for pairs, the chart reduction is redone with a fourth,
fixed "cosine" `x₃ = 1` whose cap is `2 − a − b − d`: `le_of_charts` over `Fin 4`.

* `TripleChartsCut`: the chart conditions (charts `(F, J)` with `J ⊆ {01, 02, 12, cut}`; on a
  chart with the cut in `J` the marks add up to `1`).
* `tripleBound_of_cut`: `TripleBound` from them.
-/

namespace D4Packing.MarkedBridge.Charts

open Finset

/-- The caps' constants with the cut side `2`. -/
def b4 (b01 b02 b12 : ℝ) : Fin 4 → ℝ := ![b01, b02, b12, 2]

/-- The caps' slopes of `triW` with the cut side `−a − b − d`. -/
def triW4 (w01 w10 w02 w20 w12 w21 : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![w01, w10, 0], ![w02, 0, w20], ![0, w12, w21], ![-1, -1, -1]]

/-- The Gram determinant of the first three cosines. -/
def gram4 (x : Fin 4 → ℝ) : ℝ := gram ![x 0, x 1, x 2]

/-- The chart conditions of a triple row on the cut box. -/
def TripleChartsCut (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ F (J : Finset (Fin 4)), J.card = nfree F →
    ∀ p ∈ chart ![h0, h1, h2] (b4 b01 b02 b12) (triW4 w01 w10 w02 w20 w12 w21) F J,
      p.1 3 = 1 → 0 ≤ gram4 p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L

/-- **The triple charts on the cut box.** A triple row affine in its marks is at most `L` on its
domain (`TripleBound`) once `TripleChartsCut` holds. -/
theorem tripleBound_of_cut {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (hC : TripleChartsCut h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) :
    TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R := by
  intro X Y Z a b d ha0 ha1 hb0 hb1 hd0 hd1 hs hX0 hX1 hY0 hY1 hZ0 hZ1 hg
  have key := le_of_charts (σ := Fin 4) ![h0, h1, h2] (b4 b01 b02 b12)
    (triW4 w01 w10 w02 w20 w12 w21)
    (fun x u => R (x 0) (x 1) (x 2) (u 0) (u 1) (u 2)) (fun x => A (x 0) (x 1) (x 2))
    (fun x => ![B0 (x 0) (x 1) (x 2), B1 (x 0) (x 1) (x 2), B2 (x 0) (x 1) (x 2)])
    (fun x u => by simp [hR, Fin.sum_univ_three, add_assoc]) L
    (fun x => x 3 = 1 ∧ 0 ≤ gram4 x) (fun F J hJ p hp hgp => hC F J hJ p hp hgp.1 hgp.2)
    ![X, Y, Z, 1] ⟨rfl, by simpa [gram4, gram] using hg⟩ ![a, b, d]
    ⟨fun i => by fin_cases i <;> simp [*], fun e => by
      fin_cases e <;> simp [cap, triW4, b4, Fin.sum_univ_three, *] <;> linarith⟩
  simpa using key

end D4Packing.MarkedBridge.Charts
