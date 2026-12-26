/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-!
# The cut-off Cauchy kernel and its Fourier symbol (Haberman's Lemma h1, symbol part)

`kapC w = χ(w)/w`, with `χ` a smooth bump equal to `1` on `|w| ≤ 2` and `0` for `|w| ≥ 3`.
Its planar Fourier transform `κ̂ = 𝓕 kapC` satisfies

* `norm_fourier_kapC_le`: `|κ̂(η)| ≤ K₀ := ∫ |kapC|` (trivially);
* `exists_norm_mul_fourier_kapC_le`: `|η| |κ̂(η)| ≤ K₁` for every `η` (Cauchy–Pompeiu
  `integral_dbar_div` applied to `χ(w) e^{-2πi⟪w,η⟫}`: the `∂̄` of the phase gives `-2πiη`, the
  `∂̄` of `χ` lives on `2 ≤ |w| ≤ 3`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-- The bump: `1` on `|w| ≤ 2`, `0` on `|w| ≥ 3`. -/
def chiB : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩

/-- `χ` as a complex function. -/
def chiC (w : ℂ) : ℂ := ((chiB w : ℝ) : ℂ)

/-- The cut-off Cauchy kernel `χ(w)/w`. -/
def kapC (w : ℂ) : ℂ := chiC w * w⁻¹

theorem chiC_eq_zero {w : ℂ} (hw : 3 ≤ ‖w‖) : chiC w = 0 := by
  have : chiB w = 0 := chiB.zero_of_le_dist (by simpa [chiB] using hw)
  simp [chiC, this]

theorem norm_chiC_le (w : ℂ) : ‖chiC w‖ ≤ 1 := by
  simp only [chiC, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (chiB.nonneg)]; exact chiB.le_one

theorem chiC_zero : chiC 0 = 1 := by
  simp [chiC, chiB.one_of_mem_closedBall (by simp [chiB] : (0 : ℂ) ∈ Metric.closedBall 0 chiB.rIn)]

open scoped ContDiff in
theorem contDiff_chiC : ContDiff ℝ ∞ chiC :=
  ofRealCLM.contDiff.comp chiB.contDiff

theorem hasCompactSupport_chiC : HasCompactSupport chiC :=
  chiB.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

/-- `w⁻¹ k(w)` is integrable when `k` is bounded by `M` and vanishes off `closedBall 0 r`. -/
theorem integrable_inv_mul {k : ℂ → ℂ} (hk : Measurable k) {r M : ℝ}
    (hkr : ∀ w, r < ‖w‖ → k w = 0) (hM : ∀ w, ‖k w‖ ≤ M) :
    Integrable (fun w : ℂ => w⁻¹ * k w) volume := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (integrable_bound M r).mono' (measurable_inv.mul hk).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : ‖w‖ ≤ r
  · rw [indicator_of_mem (by simpa using hw), norm_mul, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM w) (inv_nonneg.2 (norm_nonneg _))
  · rw [hkr w (lt_of_not_ge hw), mul_zero, norm_zero]
    exact mul_nonneg hM0 (indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _)

theorem integrable_kapC : Integrable kapC volume := by
  have := integrable_inv_mul (k := chiC) (contDiff_chiC.continuous.measurable) (r := 3) (M := 1)
    (fun w hw => chiC_eq_zero hw.le) norm_chiC_le
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp [kapC, mul_comm]

/-- `K₀ = ∫ |kapC|`. -/
def kapK0 : ℝ := ∫ w, ‖kapC w‖

theorem norm_fourier_kapC_le (η : ℂ) : ‖𝓕 kapC η‖ ≤ kapK0 :=
  norm_fourier_le_integral_norm kapC η

/-- The phase `e^{-2πi⟪w,η⟫}`. -/
def ePh (η w : ℂ) : ℂ := Complex.exp (↑(-2 * π * inner ℝ w η) * Complex.I)

theorem norm_ePh (η w : ℂ) : ‖ePh η w‖ = 1 := by
  rw [ePh, Complex.norm_exp_ofReal_mul_I]

theorem ePh_zero (η : ℂ) : ePh η 0 = 1 := by simp [ePh]

/-- The linear part `w ↦ ⟪η, w⟫` as a complex-valued `ℝ`-linear map. -/
def lin (η : ℂ) : ℂ →L[ℝ] ℂ := ofRealCLM.comp (innerSL ℝ η)

theorem ePh_eq (η : ℂ) :
    ePh η = fun w => Complex.exp ((-2 * π * Complex.I) * lin η w) := by
  funext w; simp only [ePh, lin, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ofRealCLM_apply, real_inner_comm w η]; push_cast; ring_nf

theorem contDiff_ePh (η : ℂ) : ContDiff ℝ 1 (ePh η) := by
  rw [ePh_eq]; exact Complex.contDiff_exp.comp (contDiff_const.mul (lin η).contDiff)

theorem hasFDerivAt_ePh (η w : ℂ) :
    HasFDerivAt (ePh η) (ePh η w • ((-2 * π * Complex.I) • lin η)) w := by
  have hg : HasFDerivAt (fun w : ℂ => (-2 * π * Complex.I) * lin η w)
      ((-2 * π * Complex.I) • lin η) w := (lin η).hasFDerivAt.const_mul _
  have he : ePh η = fun w => Complex.exp ((-2 * π * Complex.I) * lin η w) := by
    funext w; simp only [ePh, lin, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ofRealCLM_apply, real_inner_comm w η]; push_cast; ring_nf
  rw [he]
  exact hg.cexp

theorem lin_sum (η : ℂ) : lin η 1 + Complex.I * lin η Complex.I = η := by
  apply Complex.ext <;> simp [lin, Complex.inner]

/-- The `∂̄`-type combination `Dχ(1) + i Dχ(i)`. -/
def dChi (w : ℂ) : ℂ := fderiv ℝ chiC w 1 + Complex.I * fderiv ℝ chiC w Complex.I

theorem dbar_sum_eq (η w : ℂ) :
    fderiv ℝ (fun w => chiC w * ePh η w) w 1 +
        Complex.I * fderiv ℝ (fun w => chiC w * ePh η w) w Complex.I =
      ePh η w * dChi w + (-2 * π * Complex.I) * η * (chiC w * ePh η w) := by
  have hc : HasFDerivAt chiC (fderiv ℝ chiC w) w :=
    (contDiff_chiC.differentiable (by simp) w).hasFDerivAt
  have hm : HasFDerivAt (fun w => chiC w * ePh η w)
      (chiC w • (ePh η w • ((-2 * π * Complex.I) • lin η)) + ePh η w • fderiv ℝ chiC w) w :=
    hc.mul (hasFDerivAt_ePh η w)
  rw [hm.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [dChi]
  linear_combination ((-2 * π * Complex.I) * chiC w * ePh η w) * lin_sum η


theorem continuous_ePh (η : ℂ) : Continuous (ePh η) := by
  unfold ePh; fun_prop

theorem continuous_dChi : Continuous dChi := by
  have h := contDiff_chiC.continuous_fderiv (by simp)
  unfold dChi
  exact (h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))

theorem dChi_eq_zero {w : ℂ} (hw : 3 < ‖w‖) : dChi w = 0 := by
  have hns : w ∉ tsupport chiC := by
    intro hmem
    have : tsupport chiC ⊆ Metric.closedBall 0 3 := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      by_contra hc
      exact hx (chiC_eq_zero (lt_of_not_ge (by simpa using hc)).le)
    exact absurd (by simpa using this hmem) (not_le.2 hw)
  have : fderiv ℝ chiC w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hns (tsupport_fderiv_subset ℝ h))
  simp [dChi, this]

theorem exists_dChi_bound : ∃ M, ∀ w, ‖dChi w‖ ≤ M := by
  have hc : HasCompactSupport dChi := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 3) fun w hw => dChi_eq_zero ?_
    simpa using hw
  exact continuous_dChi.bounded_above_of_compact_support hc

/-- `K₁ = (2π + ∫ |w⁻¹ ∂̄χ|) / (2π)`. -/
def kapK1 : ℝ := (2 * π + ∫ w, ‖w⁻¹ * dChi w‖) / (2 * π)

/-- **`|η| |κ̂(η)| ≤ K₁`** for every `η ∈ ℂ`. -/
theorem norm_mul_fourier_kapC_le (η : ℂ) : ‖η‖ * ‖𝓕 kapC η‖ ≤ kapK1 := by
  obtain ⟨M, hM⟩ := exists_dChi_bound
  set h : ℂ → ℂ := fun w => chiC w * ePh η w with hh
  have hhs : ContDiff ℝ 1 h := (contDiff_chiC.of_le (by simp)).mul
    (contDiff_ePh η)
  have hhc : HasCompactSupport h := hasCompactSupport_chiC.mul_right
  have hCP := integral_dbar_div hhs hhc
  have h0 : h 0 = 1 := by simp [h, chiC_zero, ePh_zero]
  have hI1 : Integrable (fun w : ℂ => w⁻¹ * (ePh η w * dChi w)) volume :=
    integrable_inv_mul ((continuous_ePh η).mul continuous_dChi).measurable (r := 3) (M := M)
      (fun w hw => by simp [dChi_eq_zero hw]) fun w => by rw [norm_mul, norm_ePh, one_mul]; exact hM w
  have hI2 : Integrable (fun w : ℂ => w⁻¹ * (chiC w * ePh η w)) volume :=
    integrable_inv_mul (contDiff_chiC.continuous.mul (continuous_ePh η)).measurable (r := 3) (M := 1)
      (fun w hw => by simp [chiC_eq_zero hw.le])
      fun w => by rw [norm_mul, norm_ePh, mul_one]; exact norm_chiC_le w
  have hF : 𝓕 kapC η = ∫ w, w⁻¹ * (chiC w * ePh η w) := by
    rw [fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, kapC, ePh]; ring
  have hsplit : ∫ w : ℂ, w⁻¹ * (fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) =
      (∫ w : ℂ, w⁻¹ * (ePh η w * dChi w)) + (-2 * π * Complex.I) * η * 𝓕 kapC η := by
    rw [hF, ← integral_const_mul, ← integral_add hI1 (hI2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [h]; rw [dbar_sum_eq]; ring
  rw [hsplit, h0, mul_one] at hCP
  have hkey : (-2 * π * Complex.I) * η * 𝓕 kapC η =
      -(2 * π) - ∫ w : ℂ, w⁻¹ * (ePh η w * dChi w) := by
    rw [← hCP]; ring
  have hn : ‖(-2 * π * Complex.I) * η * 𝓕 kapC η‖ = 2 * π * (‖η‖ * ‖𝓕 kapC η‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_neg]
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]; ring
  have hbd : ‖∫ w : ℂ, w⁻¹ * (ePh η w * dChi w)‖ ≤ ∫ w, ‖w⁻¹ * dChi w‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun w => ?_)))
    simp only [norm_mul, norm_ePh, one_mul]
  have hpi : 0 < 2 * π := by positivity
  rw [kapK1, le_div_iff₀ hpi, mul_comm, ← hn, hkey]
  calc ‖-(2 * π : ℂ) - ∫ w : ℂ, w⁻¹ * (ePh η w * dChi w)‖
      ≤ ‖(2 * π : ℂ)‖ + ‖∫ w : ℂ, w⁻¹ * (ePh η w * dChi w)‖ := by
        rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
    _ ≤ 2 * π + ∫ w, ‖w⁻¹ * dChi w‖ := by
        gcongr
        · simp [Complex.norm_real, abs_of_pos Real.pi_pos]

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
