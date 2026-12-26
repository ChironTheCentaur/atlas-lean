/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Avg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

/-!
# Haberman's Lemma h1 for the Cauchy phase (q step of Theorem A, rung Q6d)

For `g ∈ C_c^∞(ℝ³)` supported in the closed unit ball and Haberman's frames `ζ₀ = U(e₁ + i e₂)`,

`∫_{O(3)} ∫_{|x| ≤ 1} |∂ⱼ Φ_U g(x)|² dx dρ(U) ≤ ∫ h1Bound(|ξ|) |𝓕 g(ξ)|² dξ`   (`lemma_h1`),

with `Φ_U g = cauchyPhase (rotFrameZ U) g` (`ζ₀·∇Φ = g`) and
`h1Bound r = (6/π) K₁² (1 + log (1 + r² K₀²/K₁²))`. On one frame no bound of this kind holds (the
transverse derivative has symbol `≈ |ξ|` when `ξ` is normal to the plane of the frame); the frame
average costs only `log |ξ|`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem norm_planeMap {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) (w : ℂ) : ‖planeMap ζ0 w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq (planeMap ζ0 w),
    planeMap_apply]
  simp only [inner_add_left (𝕜 := ℝ), inner_add_right (𝕜 := ℝ), real_inner_smul_left,
    real_inner_smul_right,
    inner_reVec_reVec hζ, inner_imVec_imVec hζ, inner_imVec_reVec hζ, inner_reVec_imVec hζ]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- On the unit ball, the Cauchy phase of `g` supported in the unit ball is `(2π)⁻¹ Φ_κ g`. -/
theorem cauchyPhase_eq_phiK {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hgs : ∀ y, 1 < ‖y‖ → g y = 0) {x : R3} (hx : ‖x‖ ≤ 1) :
    cauchyPhase ζ0 g x = (2 * π)⁻¹ * phiK ζ0 g x := by
  rw [cauchyPhase_eq, phiK]
  beta_reduce
  congr 1
  refine integral_congr_ae (μ := volume) (Filter.Eventually.of_forall fun (w : ℂ) => ?_)
  by_cases hy : ‖x - planeMap ζ0 w‖ ≤ 1
  · have hw : ‖w‖ ≤ 2 := by
      rw [← norm_planeMap hζ w]
      calc ‖planeMap ζ0 w‖ = ‖x - (x - planeMap ζ0 w)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - planeMap ζ0 w‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hc : chiC w = 1 := by
      simp [chiC, chiB.one_of_mem_closedBall (by simpa [chiB] using hw :
        w ∈ Metric.closedBall (0 : ℂ) chiB.rIn)]
    simp only [kapC, hc, one_mul]
  · simp [hgs _ (lt_of_not_ge hy)]

open scoped ContDiff in
/-- `|𝓕(∂ⱼ f)(ξ)| ≤ 2π |ξ| |𝓕 f(ξ)|` for `f ∈ C_c^∞`. -/
theorem norm_fourier_pd_le {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (j : Fin 3) (ξ : R3) : ‖𝓕 (pd j f) ξ‖ ≤ 2 * π * ‖ξ‖ * ‖𝓕 f ξ‖ := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdi : Integrable (fderiv ℝ f) :=
    (hf.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hfc.fderiv (𝕜 := ℝ))
  have h1 : 𝓕 (pd j f) ξ = 𝓕 (fderiv ℝ f) ξ (EuclideanSpace.single j 1) :=
    (fourier_continuousLinearMap_apply hdi).symm
  rw [h1, fourier_fderiv hfi hd hdi, VectorFourier.fourierSMulRight_apply]
  have hi : |inner ℝ ξ (EuclideanSpace.single j (1 : ℝ))| ≤ ‖ξ‖ := by
    simpa using abs_real_inner_le_norm ξ (EuclideanSpace.single j (1 : ℝ))
  have hc : ‖(-(2 * (π : ℂ) * Complex.I))‖ = 2 * π := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  have hv : ((-innerSL ℝ) ξ) (EuclideanSpace.single j (1 : ℝ)) =
      -inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) := rfl
  rw [norm_smul, hc, norm_smul, hv, norm_neg, Real.norm_eq_abs]
  have h0 := norm_nonneg (𝓕 f ξ)
  have hp := Real.pi_pos
  calc 2 * π * (|inner ℝ ξ (EuclideanSpace.single j (1 : ℝ))| * ‖𝓕 f ξ‖)
      ≤ 2 * π * (‖ξ‖ * ‖𝓕 f ξ‖) := by gcongr
    _ = 2 * π * ‖ξ‖ * ‖𝓕 f ξ‖ := by ring

theorem pd_eq_zero_of_vanish {g : R3 → ℂ} (hgs : ∀ y, 1 < ‖y‖ → g y = 0) (j : Fin 3)
    {y : R3} (hy : 1 < ‖y‖) : pd j g y = 0 := by
  have hts : tsupport g ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hc
    exact hz (hgs z (by simpa using hc))
  have hns : y ∉ tsupport g := fun h => absurd (by simpa using hts h) (not_le.2 hy)
  have : fderiv ℝ g y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hns (tsupport_fderiv_subset ℝ h))
  simp [pd, this]

open scoped ContDiff in
/-- **Haberman's Lemma h1 for the Cauchy phase** (frame-averaged; PAPER_STEP Step 6, rung Q6d):
for `g ∈ C_c^∞(ℝ³)` vanishing off the unit ball and every `j`,
`∫_{O(3)} ∫_{|x| ≤ 1} |∂ⱼ Φ_U g|² dx dρ(U) ≤ ∫ h1Bound(|ξ|) |𝓕 g(ξ)|² dξ`. -/
theorem lemma_h1 {g : R3 → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : ∀ y, 1 < ‖y‖ → g y = 0) (j : Fin 3) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
        ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 := by
  have hpc : Continuous (pd j g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpcs : HasCompactSupport (pd j g) :=
    (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1))
      (by simp)
  have hpi : Integrable (pd j g) := hpc.integrable_of_hasCompactSupport hpcs
  obtain ⟨M, hM⟩ := hpc.bounded_above_of_compact_support hpcs
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  set c : ℝ≥0∞ := ENNReal.ofReal (((2 * π)⁻¹) ^ 2) with hc
  have hpt : ∀ U : Rot, (∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ≤
        c * ∫⁻ x, ‖phiK (rotFrameZ U) (pd j g) x‖ₑ ^ 2 := by
    intro U
    have hζ := isUnitCR_rotFrameZ U
    rw [pd_cauchyPhase hζ hg hgc j, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun x hx => le_of_eq ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [cauchyPhase_eq_phiK hζ (fun y hy => pd_eq_zero_of_vanish hgs j hy)
      (by simpa using hx), eNorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  calc ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
        ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ∂rotRho
      ≤ ∫⁻ U, c * (∫⁻ x, ‖phiK (rotFrameZ U) (pd j g) x‖ₑ ^ 2) ∂rotRho := lintegral_mono hpt
    _ = c * ∫⁻ U, (∫⁻ x, ‖phiK (rotFrameZ U) (pd j g) x‖ₑ ^ 2) ∂rotRho :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * ∫⁻ ξ, ENNReal.ofReal (4 * π ^ 2 * h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 := by
        gcongr
        exact lintegral_rot_phiK_le hpc hpi hM hgi (norm_fourier_pd_le hg hgc j)
    _ = ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hp : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
