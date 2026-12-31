/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CutChartCompare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CutChartCompare3D`
-/

open MathlibExt.Analysis.Scattering.CutChartCompare3D
open MeasureTheory Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Statement fidelity: (i) `H¹` for box `j`'s chart, verbatim. -/
example {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {s : Set E3} (hso : IsOpen s)
    (hsc : s ⊆ cutSet xj δ) {v : E3 → ℂ} (hv : Differentiable ℝ v) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ z in s, ENNReal.ofReal (h1Dens α (v ∘ psiJ xj) z) ≤
      ENNReal.ofReal ((1 + 20 * δ) ^ 2 * (1 + δ) ^ 2) *
        ∫⁻ y in psiJ xj '' s, ENNReal.ofReal (h1Dens α v y) :=
  lintegral_h1Dens_psiJ_le hδ hso hsc hv hα

/-- Statement fidelity: (ii) for an ARBITRARY kernel, verbatim. -/
example {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {s : Set E3} (hso : IsOpen s)
    (hsc : s ⊆ cutSet xj δ) (K : E3 → E3 → ℂ) {h : E3 → ℂ} (hh : ∀ y, y ∉ psiJ xj '' s → h y = 0)
    (x : E3) :
    ∫ y, K x y * h y = ∫ z' in s, K x (psiJ xj z') * |gJd xj (z' 0)| * h (psiJ xj z') :=
  integral_kernel_psiJ hδ hso hsc K hh x

/-- The chart is the identity to first order at the box centre: `det DΨ_j(0) = −1`. -/
example (xj : ℝ) : (psiD xj 0).det = -1 := by
  rw [det_psiD]; simp [gJd]

/-- The reverse chart change is `Ψ_j` itself. -/
example {xj : ℝ} {Z : E3} (hZ : Z ∈ cutSet xj (1 / 2)) : psiJ xj (psiJ xj Z) = Z :=
  psiJ_psiJ (one_add_ne_zero_of_cut le_rfl hZ)

/-- The derivative bound at a sample point: `x_j t = 1/10 < δ = 1/5`. -/
example : |gJd 1 (1 / 10) + 1| ≤ 10 * (1 / 5) :=
  (gJd_bounds (by norm_num) (by norm_num)).1

/-- The arithmetic step is sharp in shape: it cannot be improved to factor `1` for `ε > 0`
(`a = (1, 0, 0)`, `b = (1 + ε, ε, ε)` attains `Σ b² = 1 + 2ε + 3ε² > 1`). -/
example : ∑ k, (![1 + 1 / 10, 1 / 10, 1 / 10] : Fin 3 → ℝ) k ^ 2 ≤
    (1 + 2 * (1 / 10)) ^ 2 * ∑ k, (![1, 0, 0] : Fin 3 → ℝ) k ^ 2 :=
  sum_sq_le_of_le _ _ (by norm_num) (fun k => by fin_cases k <;> simp)
    (fun k => by fin_cases k <;> norm_num) (fun k => by
      fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num)
