/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSplit3D

open MeasureTheory
open scoped ENNReal ContDiff FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-2a (`‖Δφ‖²_{X^{-1/2}}` through `∂ⱼ∂̄_e φ`, Lemma lpchia). -/

example (F : HabFrame) (j : Fin 3) : dbarC F j = (F.e1 j : ℂ) + Complex.I * (F.e2 j : ℂ) := rfl

example (F : HabFrame) (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    dbarE F φ x = ∑ j, dbarC F j * pd j φ x := rfl

example (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    lapE φ x = ∑ j, pd j (pd j φ) x := rfl

example (F : HabFrame) {φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∑ j, ‖𝓕 (pd j (dbarE F φ)) ξ‖ ^ 2 = (‖freq ξ‖ * ellE F (freq ξ)) ^ 2 * ‖𝓕 φ ξ‖ ^ 2 :=
  sum_norm_fourier_pd_dbarE_sq F hφ hc ξ

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    habXHat τ F (-(1 / 2)) (𝓕 (lapE φ)) ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2) +
        16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∑ l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2 :=
  habXHat_lapE_le hτ F hφ hc
