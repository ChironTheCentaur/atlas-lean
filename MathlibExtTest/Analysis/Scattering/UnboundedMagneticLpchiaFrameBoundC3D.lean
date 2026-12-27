/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D (pd)
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-5b (Lemma lpchia in one frame, conjugate transport form). -/

example (F : HabFrame) : (habFrameC F).e1 = F.e1 ∧ (habFrameC F).e2 = -F.e2 := ⟨rfl, rfl⟩

example {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (U : Rot) {χ u g : R3 → ℂ}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ x, dbarEc (rotHabFrame U) u x = -Complex.I * g x * u x) →
      ∀ {M0 : ℝ}, (∀ x, ‖χ x * u x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarEc (rotHabFrame U) (fun x => χ x * u x)
        (rotU U y)) (hgt b) ≤ M) →
      habXHat τ (rotHabFrame U) (-(1 / 2)) (𝓕 (lapE fun x => χ x * u x)) ≤
        84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * u x) ξ‖ₑ ^ 2) +
          192 * (∑ l, ∫⁻ ξ, ‖𝓕 (pd l fun y => dbarEc (rotHabFrame U) χ y * u y) ξ‖ₑ ^ 2) +
          48 * ∑ l, (C * (ENNReal.ofReal M0 ^ 2 + M) * habNs (habV U) σ (pd l g) +
            (C * mixLinf 2 (pd l (fun x => χ x * u x) ∘ habV U) * wMassF (habV U) σ' g) ^ 2) :=
  lpchia_frame_le_c hσ0 hσσ' hσ1
