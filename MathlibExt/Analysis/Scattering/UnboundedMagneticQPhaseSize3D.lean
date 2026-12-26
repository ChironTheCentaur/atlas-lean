/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# The size of the frame phase on the unit ball, in `L^{3/2}`

Row q3 of Haberman's Theorem A. The phase remainder `w = e^{-iΦ} - 1` of the q step is bounded
in `L^{3/2}(B)` by `‖Φ‖_{L^{3/2}(B)}` and `‖∂Φ‖_{L^{3/2}(B)}` (`UnboundedMagneticQPhaseBall3D`).
This file bounds those two:

* `eLpNorm_threeHalves_le_of_bound`: `‖f‖_{3/2} ≤ (∫|f|)^{2/3} · S^{1/3}` when `|f| ≤ S`;
* `lintegral_cauchyPhase_rot_le`: `∫_B |Φ_U[g]| ≤ (2π)⁻¹ ‖g‖₁ ∫_{|w| ≤ 2+2ρ} |w|⁻¹`;
* `eLpNorm_cauchyPhase_rot_le`: the two combined, on every frame;
* `eLpNorm_threeHalves_le_L2`: `‖f‖_{L^{3/2}(B)} ≤ (∫_{B̄₁} |f|²)^{1/2} · |B|^{1/6}`, which turns the
  frame average `UnboundedMagneticQPhaseAvg3D.lintegral_pd_frameSum_le` into an `L^{3/2}` bound.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D

open MeasureTheory Filter Metric Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D

/-- **`L¹`–`L^∞` interpolation into `L^{3/2}`**: `‖f‖_{3/2} ≤ (∫|f|)^{2/3} · S^{1/3}`. -/
theorem eLpNorm_threeHalves_le_of_bound {μ : Measure R3} {f : R3 → ℂ} {S : ℝ}
    (hf : AEStronglyMeasurable f μ) (hS : ∀ x, ‖f x‖ ≤ S) :
    eLpNorm f (3 / 2) μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) ^ (2 / 3 : ℝ) * ENNReal.ofReal S ^ (1 / 3 : ℝ) := by
  have h32 : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (ENNReal.div_ne_top (by simp) (by simp))
    hf, h32]
  have hpt : ∀ x, ‖f x‖ₑ ^ (3 / 2 : ℝ) ≤ ‖f x‖ₑ * ENNReal.ofReal S ^ (1 / 2 : ℝ) := fun x => by
    have e : ‖f x‖ₑ ^ (3 / 2 : ℝ) = ‖f x‖ₑ * ‖f x‖ₑ ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    rw [e]
    gcongr
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hS x)
  have hI : ∫⁻ x, ‖f x‖ₑ ^ (3 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ∂μ) * ENNReal.ofReal S ^ (1 / 2 : ℝ) := by
    rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)]
    exact lintegral_mono hpt
  calc (∫⁻ x, ‖f x‖ₑ ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ))
      ≤ ((∫⁻ x, ‖f x‖ₑ ∂μ) * ENNReal.ofReal S ^ (1 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) :=
        ENNReal.rpow_le_rpow hI (by norm_num)
    _ = (∫⁻ x, ‖f x‖ₑ ∂μ) ^ (2 / 3 : ℝ) * ENNReal.ofReal S ^ (1 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- The frame phase of a continuous `g` with bounded support is continuous in `x`. -/
theorem continuous_cauchyPhase_frame (U : Rot) {g : R3 → ℂ} (hg : Continuous g) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) : Continuous (cauchyPhase (rotFrameZ U) g) :=
  (continuous_cauchyPhase_rot hg hρ).comp (Continuous.prodMk_right U)

/-- **`L¹` of the frame phase on the ball** (Young in the plane of the frame). -/
theorem lintegral_cauchyPhase_rot_le (U : Rot) {g : R3 → ℂ} (hg : Continuous g) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) :
    ∫⁻ x, ‖cauchyPhase (rotFrameZ U) g x‖ₑ ∂μB ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖g z‖) *
        ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * ρ), ‖w‖⁻¹)) := by
  obtain ⟨M, hM⟩ := bounded_of_radius hg hρ
  have hc := continuous_cauchyPhase_frame U hg hρ
  have hint : IntegrableOn (cauchyPhase (rotFrameZ U) g) (closedBall (0 : R3) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  calc ∫⁻ x, ‖cauchyPhase (rotFrameZ U) g x‖ₑ ∂μB
      ≤ ∫⁻ x in closedBall (0 : R3) 1, ‖cauchyPhase (rotFrameZ U) g x‖ₑ :=
        lintegral_mono_set ball_subset_closedBall
    _ = ENNReal.ofReal (∫ x in closedBall (0 : R3) 1, ‖cauchyPhase (rotFrameZ U) g x‖) :=
        (ofReal_integral_norm_eq_lintegral_eNorm hint).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (integral_norm_cauchyPhase_le (isUnitCR_rotFrameZ U) hg hρ hM 1)

/-- **The frame phase in `L^{3/2}(B)`, on every frame**: `‖Φ_U‖ ≤ (C‖g‖₁)^{2/3} S^{1/3}`, where
`S` bounds `|Φ_U|` (`UnboundedMagneticPhaseGs3D.norm_cauchyPhase_gs_le`). -/
theorem eLpNorm_cauchyPhase_rot_le (U : Rot) {g : R3 → ℂ} (hg : Continuous g) {ρ S : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (hS : ∀ x, ‖cauchyPhase (rotFrameZ U) g x‖ ≤ S) :
    eLpNorm (cauchyPhase (rotFrameZ U) g) (3 / 2) μB ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖g z‖) *
        ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * ρ), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
        ENNReal.ofReal S ^ (1 / 3 : ℝ) :=
  (eLpNorm_threeHalves_le_of_bound
    (continuous_cauchyPhase_frame U hg hρ).aestronglyMeasurable hS).trans (by
    gcongr; exact lintegral_cauchyPhase_rot_le U hg hρ)

/-- **`L^{3/2}(B)` from `L²(B̄₁)`** (Hölder on the unit ball). -/
theorem eLpNorm_threeHalves_le_L2 {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (closedBall (0 : R3) 1))) :
    eLpNorm f (3 / 2) μB ≤
      (∫⁻ x in closedBall (0 : R3) 1, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * μB univ ^ (1 / 6 : ℝ) := by
  have h32 : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μB) (p := 3 / 2) (q := 2)
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
    (hf.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl))
  rw [h32, show ((2 : ℝ≥0∞)).toReal = 2 from rfl,
    show (1 / (3 / 2 : ℝ) - 1 / 2 : ℝ) = 1 / 6 by norm_num] at h
  refine h.trans ?_
  gcongr
  have hm : eLpNorm f 2 μB ≤ eLpNorm f 2 (volume.restrict (closedBall (0 : R3) 1)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)
  refine hm.trans (le_of_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    show ((2 : ℝ≥0∞)).toReal = 2 from rfl]
  simp only [ENNReal.rpow_two, one_div]

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D
