/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaA3Term3D

open MeasureTheory
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-3b (box sum of a product in the CGO frame, Lemma lpchia). -/

example (U : Rot) : habV U (ev 0) = (rotHabFrame U).e1 := habV_ev0 U
example (U : Rot) : habV U (ev 1) = (rotHabFrame U).e2 := habV_ev1 U
example {t : ℝ} (ht : |t| ≤ 1) : 1 ≤ ‖𝓕 kB t‖ := one_le_norm_fourier_kB ht

example {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (U : Rot) (H A G : EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) →
      Integrable H → Measurable H → Measurable A → Integrable G → Continuous G →
      Integrable (𝓕 G) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet (rotHabFrame U) q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
        (C * mixLinf 2 (A ∘ habV U) * wMassF (habV U) σ' G) ^ 2 :=
  boxSum_habV_le hσ0 hσσ' hσ1
