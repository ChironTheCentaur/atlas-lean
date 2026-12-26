/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Split3D
public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCurl3D

/-!
# The frame average of the phase derivative, in physical `L²` norms

Row q3 of Haberman's Theorem A. `UnboundedMagneticQPhaseAvg3D.lintegral_pd_frameSum_le` bounds
`∫_U ∫_{B̄₁} |∂ᵢ Φ_U|²` by `12 ∑ⱼ ∫ h1Bound(|ξ|) |𝓕 G j|²`. Splitting `h1Bound` at `Λ`
(`HabermanLemmaH1.h1Bound_le_split`, exponent `a = 1`) and using Plancherel and
`𝓕 (∂ₖ g) = 2πi ξₖ 𝓕 g`:

`∫_U ∫_{B̄₁} |∂ᵢ Φ_U|² ≤ 12 ∑ⱼ (h1Bound Λ ‖G j‖₂² + h1K/(4π² Λ²) ∑ₖ ‖∂ₖ G j‖₂²)`
(`lintegral_pd_frameSum_le_L2`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvgL23D

open MeasureTheory Filter Metric Set
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1

/-- `∫ |𝓕 g|² = ∫ |g|²` for `g ∈ C_c^∞`. -/
theorem lintegral_fourier_sq_eq {g : R3 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgi
  rw [← eLpNorm_two_pow hFc.aestronglyMeasurable, ← eLpNorm_two_pow hg.aestronglyMeasurable,
    eLpNorm_fourier_two_eq hgi (hg.memLp_of_hasCompactSupport hgc)]

/-- `∫ |ξ|² |𝓕 g|² = (4π²)⁻¹ ∑ₖ ∫ |∂ₖ g|²` for `g ∈ C_c^∞`. -/
theorem lintegral_norm_sq_fourier_sq_eq {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) * ‖𝓕 g ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) * ∑ k, ∫⁻ x, ‖pd k g x‖ₑ ^ 2 := by
  have hpc : ∀ k, Continuous (pd k g) := fun k => UnboundedMagneticQPhaseAvg3D.continuous_pd hg k
  have hpcs : ∀ k, HasCompactSupport (pd k g) := fun k =>
    (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single k 1))
      (by simp)
  have hpi : ∀ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) * ‖𝓕 g ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) * ∑ k, ‖𝓕 (pd k g) ξ‖ₑ ^ 2 := fun ξ => by
    have hn : ‖ξ‖ ^ (2 * (1 : ℝ)) = ∑ k, (ξ k) ^ 2 := by
      rw [mul_one, Real.rpow_two, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
    have hk : ∀ k, ‖𝓕 (pd k g) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (4 * Real.pi ^ 2 * (ξ k) ^ 2) * ‖𝓕 g ξ‖ₑ ^ 2 := fun k => by
      rw [fourier_pd (hg.of_le (by simp)) hgc k ξ, eNorm_mul, mul_pow]
      congr 1
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 1
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
      ring
    simp only [hk, ← Finset.sum_mul, ← mul_assoc]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity), hn, ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [hpi]
  have hFm : ∀ k, Measurable fun ξ => ‖𝓕 (pd k g) ξ‖ₑ ^ 2 := fun k =>
    ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ((hpc k).integrable_of_hasCompactSupport (hpcs k))).eNorm.measurable
      ).pow_const 2
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hFm k),
    lintegral_finsetSum _ fun k _ => hFm k]
  congr 1
  exact Finset.sum_congr rfl fun k _ => lintegral_fourier_sq_eq (hpc k) (hpcs k)

/-- `∫ h1Bound(|ξ|) |𝓕 g|² ≤ h1Bound Λ ∫|g|² + h1K/(4π²Λ²) ∑ₖ ∫|∂ₖ g|²`, for `g ∈ C_c^∞`. -/
theorem lintegral_h1Bound_le_L2 {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (h1Bound Λ) * (∫⁻ x, ‖g x‖ₑ ^ 2) +
        ENNReal.ofReal (h1K / (1 * Λ ^ (2 * (1 : ℝ)))) *
          (ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) * ∑ k, ∫⁻ x, ‖pd k g x‖ₑ ^ 2) := by
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgi
  have hFm : Measurable fun ξ => ‖𝓕 g ξ‖ₑ ^ 2 := hFc.eNorm.measurable.pow_const 2
  have hK := h1K_pos
  have ha : (0 : ℝ) < 1 := one_pos
  have hL0 : 0 ≤ h1Bound Λ := by
    rw [h1Bound_eq]
    have : 0 ≤ Real.log (1 + Λ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2) :=
      Real.log_nonneg (by
        have := kapK1_pos; nlinarith [show 0 ≤ Λ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 by positivity])
    positivity
  have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (h1Bound Λ) * ‖𝓕 g ξ‖ₑ ^ 2 +
        ENNReal.ofReal (h1K / (1 * Λ ^ (2 * (1 : ℝ)))) *
          (ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) * ‖𝓕 g ξ‖ₑ ^ 2) := by
    intro ξ
    have hs := h1Bound_le_split hΛ ha (norm_nonneg ξ)
    have hrw : h1K * ((‖ξ‖ / Λ) ^ (2 * (1 : ℝ)) / 1) =
        h1K / (1 * Λ ^ (2 * (1 : ℝ))) * ‖ξ‖ ^ (2 * (1 : ℝ)) := by
      rw [Real.div_rpow (norm_nonneg ξ) hΛ.le]
      have : 0 < Λ ^ (2 * (1 : ℝ)) := Real.rpow_pos_of_pos hΛ _
      field_simp
    rw [hrw] at hs
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
      ← ENNReal.ofReal_add hL0 (by positivity)]
    gcongr
  have hm2 : Measurable fun ξ : R3 => ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) * ‖𝓕 g ξ‖ₑ ^ 2 :=
    ((measurable_norm.pow_const _).ennreal_ofReal).mul hFm
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm,
    lintegral_const_mul _ hm2, lintegral_fourier_sq_eq hg.continuous hgc,
    lintegral_norm_sq_fourier_sq_eq hg hgc]

/-- **The frame average of the phase derivative in `L²` norms of the `G j`.** -/
theorem lintegral_pd_frameSum_le_L2 {G : Fin 3 → R3 → ℂ} (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hGs : ∀ j z, 1 < ‖z‖ → G j z = 0) (i : Fin 3) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫⁻ U, (∫⁻ x in closedBall (0 : R3) 1, ‖pd i (cauchyPhase (rotFrameZ U)
        (fun y => ∑ j, rotFrameZ U j * G j y)) x‖ₑ ^ 2) ∂rotRho ≤
      12 * ∑ j, (ENNReal.ofReal (h1Bound Λ) * (∫⁻ x, ‖G j x‖ₑ ^ 2) +
        ENNReal.ofReal (h1K / (1 * Λ ^ (2 * (1 : ℝ)))) *
          (ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) * ∑ k, ∫⁻ x, ‖pd k (G j) x‖ₑ ^ 2)) :=
  (lintegral_pd_frameSum_le hG hGs i).trans (by
    gcongr with j
    exact lintegral_h1Bound_le_L2 (hG j) (hasCompactSupport_of_radius (hGs j)) hΛ)

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvgL23D
