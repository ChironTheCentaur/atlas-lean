/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sup bound for a planar Cauchy transform by an `L³` slice norm (MS3a)

First piece (MS3a) of Lemma U1(ii) in the stability proof for the 3D magnetic Calderón problem
with unbounded magnetic potentials (Haberman's class, `A` real and small in `W^{s,3}`): the phase
`φ = ∂̄⁻¹(χ Ue·A)` is bounded uniformly in the frame by a slice `L³` norm, with no `L^∞` bound on
`A`.

For a linear isometry `P : ℂ →ₗᵢ[ℝ] E` (the plane of the frame) and `g` vanishing off the ball of
radius `ρ`,

  `‖∫ w, w⁻¹ · g(x - P w)‖ₑ ≤ C_ρ · (∫⁻ w, ‖g(x - P w)‖ₑ³)^{1/3}`  (`enorm_integral_inv_mul_le`),

with `C_ρ < ∞` depending only on `ρ`. Proof: `|w|⁻¹ ≤ 1_{|w| ≤ 1}|w|⁻¹ + 1_{S_x}` on the support
`S_x = {w : ‖x - P w‖ ≤ ρ}` of the integrand (a set of diameter `≤ 2ρ`), then Hölder with exponents
`(3/2, 3)`; `|w|^{-3/2}` is integrable on the unit disc because `3/2 < 2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The support of `w ↦ g(x - P w)` (for `g` vanishing off `closedBall 0 ρ`). -/
def sliceSupp (P : ℂ →ₗᵢ[ℝ] E) (ρ : ℝ) (x : E) : Set ℂ := {w | ‖x - P w‖ ≤ ρ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurableSet_sliceSupp (P : ℂ →ₗᵢ[ℝ] E) (ρ : ℝ) (x : E) :
    MeasurableSet (sliceSupp P ρ x) :=
  measurableSet_le (continuous_const.sub P.continuous).norm.measurable measurable_const

omit [MeasurableSpace E] [BorelSpace E] in
/-- The slice support has diameter `≤ 2ρ`, so its measure is at most that of a disc of radius
`2ρ`. -/
theorem volume_sliceSupp_le (P : ℂ →ₗᵢ[ℝ] E) (ρ : ℝ) (x : E) :
    volume (sliceSupp P ρ x) ≤ volume (closedBall (0 : ℂ) (2 * ρ)) := by
  rcases (sliceSupp P ρ x).eq_empty_or_nonempty with h | ⟨w₁, hw₁⟩
  · rw [h, measure_empty]; exact zero_le
  · have hsub : sliceSupp P ρ x ⊆ closedBall w₁ (2 * ρ) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm, ← P.norm_map, map_sub]
      have h1 : ‖x - P w‖ ≤ ρ := hw
      have h2 : ‖x - P w₁‖ ≤ ρ := hw₁
      calc ‖P w - P w₁‖ = ‖(x - P w₁) - (x - P w)‖ := by congr 1; abel
        _ ≤ ‖x - P w₁‖ + ‖x - P w‖ := norm_sub_le _ _
        _ ≤ 2 * ρ := by linarith
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.addHaar_closedBall_center]

/-- `|w|^{-3/2}` has finite integral on the unit disc of `ℂ`. -/
theorem lintegral_inv_rpow_closedBall_lt_top :
    ∫⁻ w in closedBall (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ)) < ∞ := by
  have h := MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℂ)) (F := ℝ)
    (f := fun w : ℂ => ‖w‖⁻¹ ^ (3 / 2 : ℝ)) (C := 1) (α := 3 / 2) (r := 2)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul,
        Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)])
    (by fun_prop)
  have h' : IntegrableOn (fun w : ℂ => ‖w‖⁻¹ ^ (3 / 2 : ℝ)) (closedBall 0 1) volume :=
    h.mono_set (closedBall_subset_ball (by norm_num))
  have := h'.hasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq ?_) this
  refine lintegral_congr fun w => ?_
  rw [Real.eNorm_eq_ofReal (by positivity)]

/-- The constant of `enorm_integral_inv_mul_le`. -/
def phaseL3Const (ρ : ℝ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) *
    ((∫⁻ w in closedBall (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) +
      volume (closedBall (0 : ℂ) (2 * ρ)))) ^ (1 / (3 / 2 : ℝ))

theorem phaseL3Const_ne_top (ρ : ℝ) : phaseL3Const ρ ≠ ∞ := by
  unfold phaseL3Const
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨lintegral_inv_rpow_closedBall_lt_top.ne,
      (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := 2 * ρ)).ne⟩))

/-- **Sup bound by the `L³` slice norm (MS3a).** For a linear isometry `P : ℂ → E` and `g`
vanishing off `closedBall 0 ρ`:
`‖∫ w, w⁻¹ g(x - P w)‖ₑ ≤ C_ρ (∫⁻ w, ‖g(x - P w)‖ₑ³)^{1/3}`, `C_ρ = phaseL3Const ρ < ∞`. -/
theorem enorm_integral_inv_mul_le (P : ℂ →ₗᵢ[ℝ] E) {ρ : ℝ} {g : E → ℂ} (hg : Measurable g)
    (hgρ : ∀ z, ρ < ‖z‖ → g z = 0) (x : E) :
    ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤
      phaseL3Const ρ * (∫⁻ w : ℂ, ‖g (x - P w)‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
  set S := sliceSupp P ρ x
  set k : ℂ → ℝ≥0∞ := fun w =>
    (closedBall (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal ‖w‖⁻¹) w + S.indicator 1 w
  set h : ℂ → ℝ≥0∞ := fun w => ‖g (x - P w)‖ₑ
  have hPm : Measurable fun w : ℂ => x - P w := by
    have : Continuous fun w : ℂ => x - P w := continuous_const.sub P.continuous
    exact this.measurable
  have hhm : Measurable h := (hg.comp hPm).eNorm
  have hkm : Measurable k := by
    refine Measurable.add ?_ ((measurable_one).indicator (measurableSet_sliceSupp P ρ x))
    exact (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_closedBall
  -- pointwise: `|w⁻¹ g(x - P w)| ≤ k w * h w`
  have hpt : ∀ w, ‖w⁻¹ * g (x - P w)‖ₑ ≤ k w * h w := by
    intro w
    rw [eNorm_mul]
    by_cases hS : w ∈ S
    · have hk1 : ‖w⁻¹‖ₑ ≤ k w := by
        by_cases hw : ‖w‖ ≤ 1
        · have hw' : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw
          simp only [k, indicator_of_mem hw']
          refine le_add_right (le_of_eq ?_)
          rw [← ofReal_norm, norm_inv]
        · have hlt : 1 < ‖w‖ := lt_of_not_ge hw
          simp only [k, indicator_of_mem hS, Pi.one_apply]
          refine le_add_left ?_
          rw [← ofReal_norm, norm_inv, ENNReal.ofReal_le_one]
          exact inv_le_one_of_one_le₀ hlt.le
      exact mul_le_mul' hk1 le_rfl
    · have hz : g (x - P w) = 0 := hgρ _ (lt_of_not_ge hS)
      simp [h, hz]
  have hconj : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hkm.aemeasurable hhm.aemeasurable
  -- the `k`-factor is bounded independently of `x`
  have hk : ∫⁻ w, k w ^ (3 / 2 : ℝ) ≤
      (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) *
        ((∫⁻ w in closedBall (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) +
          volume (closedBall (0 : ℂ) (2 * ρ))) := by
    have e1 : ∀ w : ℂ, (closedBall (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal ‖w‖⁻¹) w ^
        (3 / 2 : ℝ) = (closedBall (0 : ℂ) 1).indicator
          (fun w => ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) w := by
      intro w
      by_cases hw : w ∈ closedBall (0 : ℂ) 1
      · simp only [indicator_of_mem hw]
        rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (norm_nonneg _)) (by norm_num)]
      · simp only [indicator_of_notMem hw]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    have e2 : ∀ w : ℂ, S.indicator (1 : ℂ → ℝ≥0∞) w ^ (3 / 2 : ℝ) = S.indicator 1 w := by
      intro w
      by_cases hw : w ∈ S
      · simp [indicator_of_mem hw]
      · simp only [indicator_of_notMem hw]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    have hne : (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top
    calc ∫⁻ w, k w ^ (3 / 2 : ℝ)
        ≤ ∫⁻ w, (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) *
            ((closedBall (0 : ℂ) 1).indicator
                (fun w => ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) w + S.indicator 1 w) :=
          lintegral_mono fun w => by
            rw [← e1, ← e2]
            exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) *
            ((∫⁻ w, (closedBall (0 : ℂ) 1).indicator
                (fun w => ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) w) +
              ∫⁻ w, S.indicator 1 w) := by
          rw [lintegral_const_mul' _ _ hne,
            lintegral_add_right _ ((measurable_one).indicator (measurableSet_sliceSupp P ρ x))]
      _ = (2 : ℝ≥0∞) ^ ((3 / 2 : ℝ) - 1) *
            ((∫⁻ w in closedBall (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ ^ (3 / 2 : ℝ))) + volume S) := by
          rw [lintegral_indicator measurableSet_closedBall,
            lintegral_indicator_one (measurableSet_sliceSupp P ρ x)]
      _ ≤ _ := by
          exact mul_le_mul' le_rfl (add_le_add le_rfl (volume_sliceSupp_le P ρ x))
  calc ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ
      ≤ ∫⁻ w, ‖w⁻¹ * g (x - P w)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ w, (k * h) w := lintegral_mono fun w => hpt w
    _ ≤ (∫⁻ w, k w ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) * (∫⁻ w, h w ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
        hH
    _ ≤ phaseL3Const ρ * (∫⁻ w : ℂ, ‖g (x - P w)‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
        refine mul_le_mul' ?_ le_rfl
        exact ENNReal.rpow_le_rpow hk (by norm_num)

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
