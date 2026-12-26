/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D

/-!
# MS3d-P4: the `L^∞ L²_{Ue}` norm (slices of a compactly supported function)

Haberman's `‖A‖_{L^∞L²_{Ue}}` is the sup over planes parallel to `span(Ue₁, Ue₂)` of the `L²`
norm on the plane. For continuous `f` vanishing off a ball and `σ > 1/3`:

* `lintegral_plane_sq_rpow_le`: `(∫_ℂ |f(x − P w)|² dw)³ ≤ C · (∫|f|³ + slobD σ f)²` for every
  linear isometry `P : ℂ → ℝ³` and every `x` (so for every frame and every parallel plane);
* `lintegral_plane_sq_rpow_le_slobNorm`: the same with `C · slobNorm σ f ^ 6`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

theorem lintegral_plane_sq_rpow_le {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * Qf σ f ^ (2 : ℝ) := by
  obtain ⟨Cs, hCs, hs⟩ := lintegral_plane_rpow_three_le hσ
  set V := (volume : Measure ℂ) (closedBall 0 (2 * ρ))
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨Cs ^ (2 : ℝ) * V, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCs) hV, fun f hf hfρ P x => ?_⟩
  by_cases hex : ∃ w0 : ℂ, ‖x - P w0‖ ≤ ρ
  · obtain ⟨w0, hw0⟩ := hex
    set B := closedBall w0 (2 * ρ)
    have hB : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) =
        B.indicator 1 w * ‖f (x - P w)‖ₑ ^ (2 : ℝ) := fun w => by
      by_cases hw : w ∈ B
      · simp [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, zero_mul]
        have hfar : ρ < ‖x - P w‖ := by
          by_contra hle; push Not at hle
          apply hw
          rw [mem_closedBall, dist_eq_norm, ← P.norm_map, map_sub]
          have : P w - P w0 = (x - P w0) - (x - P w) := by abel
          rw [this]; linarith [norm_sub_le (x - P w0) (x - P w)]
        rw [hfρ _ hfar]; simp
    have hm1 : AEMeasurable (B.indicator (1 : ℂ → ℝ≥0∞)) volume :=
      (measurable_one.indicator measurableSet_closedBall).aemeasurable
    have hm2 : AEMeasurable (fun w : ℂ => ‖f (x - P w)‖ₑ ^ (2 : ℝ)) volume :=
      ((hf.comp (continuous_const.sub P.continuous)).measurable.eNorm.pow_const _).aemeasurable
    have hH := lintegral_mul_rpow_three_le volume hm1 hm2
    simp_rw [← hB] at hH
    have hpow : ∀ w : ℂ, (‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = ‖f (x - P w)‖ₑ ^ (3 : ℝ) :=
      fun w => by rw [← ENNReal.rpow_mul]; norm_num
    have hind : ∫⁻ w, B.indicator (1 : ℂ → ℝ≥0∞) w ^ (3 : ℝ) = V := by
      have : ∀ w, B.indicator (1 : ℂ → ℝ≥0∞) w ^ (3 : ℝ) = B.indicator 1 w := fun w => by
        by_cases hw : w ∈ B <;> simp [hw]
      simp_rw [this]
      rw [lintegral_indicator_one measurableSet_closedBall]
      exact Measure.addHaar_closedBall_center volume w0 (2 * ρ)
    simp_rw [hpow] at hH
    rw [hind] at hH
    refine hH.trans ?_
    rw [mul_comm (Cs ^ (2 : ℝ)) V, mul_assoc, mul_comm V]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (hs f hf P x) (by norm_num)
  · push Not at hex
    have h0 : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
      rw [hfρ _ (hex w)]; simp
    simp [h0]

theorem Qf_le_two_slobNorm (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    Qf σ f ≤ 2 * slobNorm σ f ^ (3 : ℝ) := add_le_two_slobNorm σ hf

/-- **`L^∞L²_{Ue}` bound in MS0's norm.** -/
theorem lintegral_plane_sq_rpow_le_slobNorm {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Continuous f → (∀ z, ρ < ‖z‖ → f z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] R3) (x : R3),
        (∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) ≤ C * slobNorm σ f ^ (6 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_sq_rpow_le hσ ρ
  refine ⟨C * 4, ENNReal.mul_ne_top hC (by norm_num), fun f hf hfρ P x => ?_⟩
  refine (hb f hf hfρ P x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc Qf σ f ^ (2 : ℝ) ≤ (2 * slobNorm σ f ^ (3 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (Qf_le_two_slobNorm σ hf.aestronglyMeasurable) (by norm_num)
    _ = 4 * slobNorm σ f ^ (6 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
