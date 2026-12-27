/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBox3D

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-1b (box form of `‖Δf‖²_{X^{-1/2}_ζ}`, Lemma lpchia). -/

example (F : HabFrame) (q : ℕ × ℕ) : boxSet F q =
    {ξ | |inner ℝ F.e1 (freq ξ)| ≤ (2 : ℝ) ^ q.1 ∧ |inner ℝ F.e2 (freq ξ)| ≤ (2 : ℝ) ^ q.2} := rfl

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : AEMeasurable g) (hG : ∀ ξ, ‖G ξ‖ = ‖freq ξ‖ ^ 2 * ‖g ξ‖) :
    habXHat τ F (-(1 / 2)) G ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖g ξ‖ₑ ^ 2) +
        16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet F q, ENNReal.ofReal ((‖freq ξ‖ * ellE F (freq ξ)) ^ 2) * ‖g ξ‖ₑ ^ 2 :=
  habXHat_neg_half_le_box hτ F hg hG
